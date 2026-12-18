(**
  This file defines the process-local semantics of Core Erlang. This involves
  the formalisation of processes, and how a process reacts to a concurrent
  action. This work is partially based on a related [formalisation in Isabelle](https://dl.acm.org/doi/10.1145/3123569.3123576).
*)
From CoreErlang Require Export StrictEqualities ScopingLemmas.
From CoreErlang.FrameStack Require Export SubstSemantics.
From CoreErlang.FrameStack Require Import SubstSemanticsLemmas.
From CoreErlang.Concurrent Require Export PIDRenaming.
Require Export Stdlib.Sorting.Permutation.
From stdpp Require Export option gmap.

Import ListNotations.
Import Notations.

(** Case-splits on the first `decide (x = y)` of the goal or of a
    hypothesis, and solves the contradictory branches with `congruence`.
    (The name `destruct_decide` is already taken by stdpp.) *)
Ltac destruct_decide_eq :=
  match goal with
  | [ |- context [ decide (?x = ?y) ] ] =>
      destruct (decide (x = y)); try congruence
  | [H : context [ decide (?x = ?y) ] |- _] =>
      destruct (decide (x = y)); try congruence
  end.

(** * Processes *)

(** Mailboxes consist of two parts: the messages that have already been
    checked by the current `receive`, and the unchecked ones, the first of
    which is the current message:
    `([old msg₁, old msg₂, ...], current msg :: [new msg₁, new msg₂, ...])` *)
Definition Mailbox : Set := list Val * list Val.

(** The empty mailbox *)
Definition emptyBox : Mailbox := ([], []).

(** The `trap_exit` flag of processes *)
Definition ProcessFlag : Set := bool.

(** Live processes: a frame stack, the redex under evaluation, the mailbox,
    the linked processes and the `trap_exit` flag. *)
Definition LiveProcess : Set := FrameStack * Redex * Mailbox * gset PID * ProcessFlag.

(** Equality of values is decidable (as an stdpp instance). *)
#[global] Instance Val_eq_decision : EqDecision Val.
Proof.
  pose proof Val_eq_dec.
  unfold EqDecision, Decision. apply H.
Defined.

#[global] Hint Resolve Val_eq_decision : core.

(** Dead processes: the exit reasons still to be sent to the linked
    processes. *)
Definition DeadProcess : Set := gmap PID Val.

(** Processes are either alive or dead. *)
Definition Process : Set := LiveProcess + DeadProcess.

(** Signals that processes can send to each other: messages, exit signals
    (the boolean flag is true if the signal is sent because of a link), and
    link and unlink requests. *)
Inductive Signal : Set :=
| SMessage (e : Val)
| SExit (r : Val) (b : bool)
| SLink
| SUnlink.

(** Equality of signals is decidable. *)
Theorem Signal_eq_dec (s s' : Signal) : {s = s'} + {s <> s'}.
Proof. decide equality; try apply Val_eq_dec; try apply Nat.eq_dec. decide equality. Qed.

(** The actions of processes: sending and receiving (arrival of) signals,
    querying the own PID, spawning a new process, and silent steps. *)
Inductive Action : Set :=
| ASend (sender receiver : PID) (t : Signal)
| AArrive (sender receiver : PID) (t : Signal)
| ASelf (ι : PID)
| ASpawn (ι : PID) (t1 t2 : Val) (link : bool)
| τ (** tau denotes strongly confluent actions of the semantics (these are silent steps and a few other reductions) *)
| ε (** epsilon is used for process-local silent operations (e.g., mailbox manipulation), which are NOT confluent *)
.

(** Equality of actions is decidable. *)
#[global] Instance Action_dec : EqDecision Action.
Proof.
  unfold EqDecision. intros. unfold Decision.
  decide equality; subst; auto.
  all: try apply Nat.eq_dec.
  all: try apply Val_eq_dec.
  all: decide equality.
  all: try apply Val_eq_dec.
  all: decide equality.
Defined.

(** * Mailbox operations *)

(** Removes the current message, and moves the already checked messages back
    to the unchecked part (used when a `receive` clause matched). *)
Definition removeMessage (m : Mailbox) : option Mailbox :=
  match m with
  | (m1, msg :: m2) => Some ([], m1 ++ m2)
  | _ => None
  end.

(** The current message, if there is one. *)
(* in Core Erlang, this function returns a flag and a message, if there is
   a current message *)
Definition peekMessage (m : Mailbox) : option Val :=
  match m with
  | (m1, msg :: m2) => Some msg
  | _ => None
  end.

(** Moves the current message to the already checked part (used when no
    `receive` clause matched the current message). *)
(* TODO: Check C implementation, how this exactly works *)
Definition recvNext (m : Mailbox) : option Mailbox :=
  match m with
  | (m1, msg :: m2) => Some (m1 ++ [msg], m2)
  | (m1, [])        => None
  end.

(** Appends a newly arrived message to the end of the mailbox. *)
Definition mailboxPush (m : Mailbox) (msg : Val) : Mailbox :=
  (m.1, m.2 ++ [msg]).

Arguments mailboxPush m msg /.

(** * `receive` as derived syntax *)

(** Renames the clauses of a case expression in the same way as [renameNonVal]
    does for [ECase]: the guards and bodies are renamed under the variables
    bound by the patterns. *)
Definition rename_clauses (ρ : Renaming) (l : list (list Pat * Exp * Exp))
  : list (list Pat * Exp * Exp) :=
  map (fun '(p, x, y) => (map (renamePat ρ) p,
                          rename (uprenn (PatListVars p) ρ) x,
                          rename (uprenn (PatListVars p) ρ) y)) l.

(** Since OTP 24.0, receive-s are syntactic sugars
   https://www.erlang.org/eeps/eep-0052

  `EReceive l t e` is `receive l after t -> e end`, where the clauses `l`, the
  timeout `t` and the after-body `e` are all written in the scope of the
  receive itself. The expansion binds 3 variables around the clauses and the
  timeout (the `ELetRec` and the `ELet`), and 4 around the after-body (+ the
  `ELet` of the timeout); these are not visible to the arguments, because the
  arguments are shifted over them.
*)
Definition EReceive l t e :=
  ELetRec [(0,
     °ELet 2 (EPrimOp "recv_peek_message" [])
       (ECase (˝VVar 0) [
         ([PLit (Atom "true")], ˝ttrue, °ECase (˝VVar 1) (
           map (fun '(pl, g, e) => (pl, g, °ESeq (EPrimOp "remove_message" []) e))
               (rename_clauses (Nat.add 3) l) ++
           [([PVar], ˝ttrue, °ESeq (EPrimOp "recv_next" [])
                                 (EApp (˝VFunId (3, 0)) [])
           )]));
         ([PLit (Atom "false")], ˝ttrue,
           °ELet 1 (EPrimOp "recv_wait_timeout" [rename (Nat.add 3) t])
              (ECase (˝VVar 0)
                [([PLit (Atom "true")], ˝ttrue, rename (Nat.add 4) e); (* TODO: timeout *)
                 ([PLit (Atom "false")], ˝ttrue, °EApp (˝VFunId (3, 0)) [])
                ]
              )
         )
       ])
    )]
    (EApp (˝VFunId (0, 0)) []).

(** The expansion of `receive` is well-scoped if its components are.

  If a `receive` is evaluated:
  1) try the first message against the clauses
    a) if it matches one, evaluate its guard
    b) if the guard is true, go to step 2)
    c) if the guard is false, or the message did not match, save the message
       into a separate cell, then evaluate ˝receive˝ with step 1), second message
  2) remove the current message from the mailbox, re-build the mailbox with
     the first part retrieved from the separate cell, and the second is the
     current mailbox
*)
Lemma EReceive_scope :
  forall l time r Γ,
  Forall (fun '(pl, g, e) =>
    Forall (PatScoped Γ) pl /\
    EXP PatListVars pl + Γ ⊢ g /\ EXP PatListVars pl + Γ ⊢ e) l ->
  EXP Γ ⊢ time ->
  EXP Γ ⊢ r ->
  EXP Γ ⊢ EReceive l time r.
Proof.
  intros l time r Γ Hl Ht Hr.
  pose proof ren_preserves_scope as [Hexp [_ [_ Hpat]]].
  assert (forall n, RENSCOPE Γ ⊢ Nat.add n ∷ n + Γ) as Hshift.
  { intros n x Hx. lia. }
  assert (EXP 3 + Γ ⊢ rename (Nat.add 3) time) as Ht'.
  { apply (proj1 (Hexp time Γ) Ht), (Hshift 3). }
  assert (EXP 4 + Γ ⊢ rename (Nat.add 4) r) as Hr'.
  { apply (proj1 (Hexp r Γ) Hr), (Hshift 4). }
  unfold EReceive.
  apply scoped_letrec_Forall; [|scope_solver].
  constructor; [|constructor]. cbn [length Nat.add].
  do 2 constructor; [scope_solver|]. cbn [Nat.add].
  apply scoped_case_Forall; [scope_solver|].
  repeat apply Forall_cons_2; [| |constructor]; (split; [scope_solver|split; [scope_solver|]]).
  * (* there is a message *)
    apply scoped_case_Forall; [scope_solver|].
    apply Forall_app. split.
    - unfold rename_clauses. rewrite !Forall_map.
      eapply Forall_impl; [exact Hl|].
      intros [[pl g] e] (Hp & Hg & He). cbn. rewrite PatListVars_rename.
      split; [|split].
      + rewrite Forall_map. eapply Forall_impl; [exact Hp|].
        intros p Hp'. apply (proj1 (Hpat p Γ) Hp'), (Hshift 3).
      + apply (proj1 (Hexp g _) Hg). apply uprenn_scope, (Hshift 3).
      + do 2 constructor; [scope_solver|].
        apply (proj1 (Hexp e _) He). apply uprenn_scope, (Hshift 3).
    - constructor; [|constructor]. split; [|split]; scope_solver.
  * (* there is no message *)
    cbn. scope_solver.
Qed.

(** * Process-local semantics *)

(** Converts a boolean to the corresponding atom. *)
Definition lit_from_bool (b : bool) : Val :=
match b with
| true => VLit "true"%string
| false => VLit "false"%string
end.

(** Converts the atoms `true` and `false` to booleans. *)
Definition bool_from_lit (e : Val) : option bool :=
match e with
| VLit (Atom x) =>
  if String.eqb x "true"%string
  then Some true
  else if String.eqb x "false"%string
       then Some false
       else None
| _ => None
end.

(** The exit reason sent to the linked processes of a process terminated by
    the uncaught exception `(class, reason, details)`. As in Erlang, the
    reasons of errors are paired with the stack trace, and the reasons of
    throws are also wrapped in `{nocatch, reason}`; the details of
    exceptions approximate the stack trace (see `Exception` in
    `Syntax.v`). *)
Definition make_exit_signal (exc : Exception) : Val :=
match exc with
| (Error, reason, details) => VTuple [reason; details]
| (Throw, reason, details) =>
    VTuple [VTuple [VLit "nocatch"%string; reason]; details]
| (Exit, reason, _) => reason
end.

Reserved Notation "p -⌈ a ⌉-> p'" (at level 50).
(*
  Fredlund: https://www.diva-portal.org/smash/get/diva2:8988/FULLTEXT01.pdf
  - it is similar, kill rules on page 66 are quite similar to our exit rules, and both differ from doc.
*)
(** `p -⌈ a ⌉-> p'`: the process `p` can take a step to `p'` with the action
    `a`. *)
Inductive processLocalStep : Process -> Action -> Process -> Prop :=
(********** LOCAL STEPS **********)
| p_local fs e fs' e' mb links flag :
  ⟨fs, e⟩ --> ⟨fs', e'⟩
->
  inl (fs, e, mb, links, flag) -⌈ τ ⌉-> inl (fs', e', mb, links, flag)

(********** SIGNAL ARRIVAL **********)
(* message arrival *)
| p_arrive mb fs e v flag links source dest :
  inl (fs, e, mb, links, flag) -⌈ AArrive source dest (SMessage v) ⌉-> inl (fs, e, mailboxPush mb v, links, flag)

(* exiting actions should come here *)
(* dropping exit signals *)
| p_exit_drop fs e mb links flag dest source reason b :
  (
    reason = normal /\ dest <> source /\ flag = false \/
    (source ∉ links) /\ b = true /\ dest <> source
                                           (*    ^------------ TODO: this check is missing from doc? *)
  ) ->
  inl (fs, e, mb, links, flag) -⌈ AArrive source dest (SExit reason b) ⌉->
  inl (fs, e, mb, links, flag)
(* terminating process *)
| p_exit_terminate fs e mb links flag dest source reason reason' b :
  (reason = kill /\ b = false /\ reason' = killed) \/
  (flag = false /\ reason <> normal /\ reason' = reason /\ (b = true -> source ∈ links) /\ 
  (b = false -> reason <> kill))
                  (*    ^------------ TODO: this check is missing from doc. *)
 \/
  (flag = false /\ reason = normal /\ source = dest /\ reason' = reason) ->
  (*    ^------------ TODO: this check is missing from doc. *)
  inl (fs, e, mb, links, flag) -⌈ AArrive source dest (SExit reason b) ⌉->
  inr (gset_to_gmap reason' links)
(* convert exit signal to message *)
| p_exit_convert fs e mb links dest source reason b:
  (b = false /\ reason <> kill) \/
  (b = true /\ source ∈ links)
 ->
  inl (fs, e, mb, links, true) -⌈ AArrive source dest (SExit reason b) ⌉->
  inl (fs, e, mailboxPush mb (VTuple [EXIT; VPid source; reason]), links, true)
(* link received *)
| p_link_arrived fs e mb links source dest flag:
  inl (fs, e, mb, links, flag) -⌈AArrive source dest SLink⌉->
  inl (fs, e, mb, {[source]} ∪ links, flag)

(* unlink received *)
| p_unlink_arrived fs e mb links source dest flag :
  inl (fs, e, mb, links, flag) -⌈AArrive source dest SUnlink⌉->
  inl (fs, e, mb, links ∖ {[source]}, flag)

(********** SIGNAL SENDING **********)
(* message send *)
| p_send ι v mb fs flag links source :
  inl (FParams (ICall erlang send) [VPid ι] [] :: fs, RValSeq [v], mb, links, flag)
  -⌈ ASend source ι (SMessage v) ⌉-> inl (fs, RValSeq [v], mb, links, flag)
(* exit, 2 parameters *)
| p_exit fs v mb flag ι selfι links :
  inl (FParams (ICall erlang exit) [VPid ι] [] :: fs, RValSeq [v], mb, links, flag) -⌈ ASend selfι ι (SExit v false) ⌉->
  inl (fs, RValSeq [ttrue], mb, links, flag)
(* link *)
| p_link fs ι mb flag links selfι :
  inl (FParams (ICall erlang link) [] [] :: fs, RValSeq [VPid ι], mb, links, flag)
  -⌈ASend selfι ι SLink⌉->
  inl (fs, RValSeq [ttrue], mb, {[ι]} ∪ links, flag)
(* unlink *)
| p_unlink fs ι mb flag links selfι :
  inl (FParams (ICall erlang unlink) [] [] :: fs, RValSeq [VPid ι], mb, links, flag) 
  -⌈ASend selfι ι SUnlink⌉->
  inl (fs, RValSeq [ttrue], mb, links ∖ {[ι]}, flag)
(* DEAD PROCESSES *)
| p_dead ι selfι links reason:
  links !! ι = Some reason ->
  inr links -⌈ASend selfι ι (SExit reason true)⌉-> inr (delete ι links)

(********** SELF **********)
(* self *)
| p_self ι fs mb flag links :
  inl (FParams (ICall erlang self) [] [] :: fs, RBox, mb, links, flag) -⌈ ASelf ι ⌉-> inl (fs, RValSeq [VPid ι], mb, links, flag)

(********** SPAWN **********)
(* spawn *)
| p_spawn ι fs mb ext id vars e l flag links :
  Some vars = len l ->
  inl (FParams (ICall erlang spawn) [VClos ext id vars e] [] :: fs, RValSeq [l], mb, links, flag)
    -⌈ASpawn ι (VClos ext id vars e) l false⌉-> inl (fs, RValSeq [VPid ι], mb, links, flag)

(* spawn_link *)
| p_spawn_link ι fs mb ext id vars e l flag links :
  Some vars = len l ->
  inl (FParams (ICall erlang spawn_link) [VClos ext id vars e] [] :: fs, RValSeq [l], mb, links, flag)
    -⌈ASpawn ι (VClos ext id vars e) l true⌉-> inl (fs, RValSeq [VPid ι], mb, {[ι]} ∪ links, flag)

(********** RECEIVE **********)
(* nonempty peeks are confluent, while empty peeks are not *)
| p_recv_peek_message_ok fs mb msg links flag :
  peekMessage mb = Some msg ->
  inl (FParams (IPrimOp "recv_peek_message") [] [] :: fs, RBox, mb, links, flag) -⌈τ⌉->
    inl (fs, RValSeq [ttrue;msg], mb, links, flag)

(* This action is not confluent with message arrival: *)
| p_recv_peek_message_no_message fs mb links flag :
  peekMessage mb = None ->
  inl (FParams (IPrimOp "recv_peek_message") [] [] :: fs, RBox, mb, links, flag) -⌈ε⌉->
    inl (fs, RValSeq [ffalse;ErrorVal], mb, links, flag) (* TODO: errorVal is probably not used here, but I could not find the behaviour *)

| p_recv_next fs mb links flag mb':
  recvNext mb = Some mb' ->
  inl (FParams (IPrimOp "recv_next") [] [] :: fs, RBox, mb, links, flag) -⌈ τ ⌉->
    inl (fs, RValSeq [ok], mb', links, flag) (* TODO: in Core Erlang, this result cannot be observed *)

(* This rule only works for nonempty mailboxes, thus it is confluent *)
| p_remove_message fs mb mb' links flag:
  removeMessage mb = Some mb' ->
  inl (FParams (IPrimOp "remove_message") [] [] :: fs, RBox, mb, links, flag) -⌈ τ ⌉->
    inl (fs, RValSeq [ok], mb', links, flag) (* TODO: in Core Erlang, this result cannot be observed *)

| p_recv_wait_timeout_new_message fs oldmb msg newmb links flag:
  (* There is a new message *)
  inl (FParams (IPrimOp "recv_wait_timeout") [] [] :: fs, RValSeq [infinity], (oldmb, msg :: newmb), links, flag) -⌈τ⌉->
  inl (fs, RValSeq [ffalse], (oldmb, msg :: newmb), links, flag)

(* This rule is also confluent *)
| p_recv_wait_timeout_0 fs scanned remaining links flag:
  (* 0 timeout is reached *)
  inl (FParams (IPrimOp "recv_wait_timeout") [] [] :: fs, RValSeq [VLit 0%Z], (scanned, remaining), links, flag) -⌈τ⌉->
  inl (fs, RValSeq [ttrue], ([], scanned ++ remaining), links, flag)

(* This rule is also confluent *)
(* NOTE: time is not modelled, thus finite, non-zero timeouts are not
   supported: they raise `timeout_value` too, while in Erlang, they are valid
   (e.g., `receive ... after 1000 -> ...`). *)
| p_recv_wait_timeout_invalid fs scanned remaining links flag v:
  v <> VLit 0%Z -> v <> infinity ->
  inl (FParams (IPrimOp "recv_wait_timeout") [] [] :: fs, RValSeq [v], (scanned, remaining), links, flag) -⌈τ⌉->
  inl (fs, RExc (timeout_value v), ([], scanned ++ remaining), links, flag)

(********** PROCESS FLAG **********)
(* Replace process flags *)
| p_set_flag fs mb flag y v links :
  Some y = bool_from_lit v ->
  inl (FParams (ICall erlang process_flag) [VLit "trap_exit"%string] [] :: fs, RValSeq [v], mb, links, flag) 
   -⌈ ε ⌉-> inl (fs, RValSeq [lit_from_bool flag], mb, links, y)

(* process flag exception *)
| p_set_flag_exc fs mb flag v links :
  None = bool_from_lit v ->
  inl (FParams (ICall erlang process_flag) [VLit "trap_exit"%string] [] :: fs, RValSeq [v], mb, links, flag) 
   -⌈ τ ⌉-> inl (fs, RExc (badarg v), mb, links, flag)

(********** TERMINATION **********)
(* termination *)
| p_terminate v mb links flag:
  (* NOTE: "singletonness" is checked in compile time in Core Erlang *)
  inl ([], RValSeq [v], mb, links, flag) -⌈ε⌉->
   inr (gset_to_gmap normal links)

(* exit with one parameter <- this is sequential, it's in FrameStack/Auxiliaries.v *)

(********** EXCEPTIONS **********)
(* creation *)
| p_terminate_exc exc mb links flag:
  (* NOTE: if the final result is an exception, its exit reason is sent
     to the linked processes *)
  inl ([], RExc exc, mb, links, flag) -⌈ε⌉->
   inr (gset_to_gmap (make_exit_signal exc) links)

where "p -⌈ a ⌉-> p'" := (processLocalStep p a p').

(** A peculiar exit: a `kill` exit signal sent through a link by a process
    which is not linked is dropped. *)
Local Example kill_from_unlinked_dropped :
  inl ([], RExp (˝VNil), emptyBox, ∅, false) -⌈AArrive 0 1 (SExit kill true)⌉->
  inl ([], RExp (˝VNil), emptyBox, ∅, false).
Proof.
  apply p_exit_drop.
  set_solver.
Qed.

(** `p -⌈ as ⌉->* p'`: the process `p` can take a sequence of steps with the
    actions `as` to `p'`. *)
Notation "x -⌈ xs ⌉->* y" := (LabelStar processLocalStep x xs y) (at level 50).

(** * PID renaming in processes and actions *)

(** This is needed to ensure that a process is not spawned with a wrong PID
    in the equivalence. *)
Definition spawnPIDOf (a : Action) : option PID :=
  match a with
  | ASpawn ι _ _ _ => Some ι
  | _ => None
  end.

(** This is needed for barbed bisimulations *)
Definition sendPIDOf (a : Action) : option PID :=
  match a with
  | ASend _ ι _ => Some ι
  | _ => None
  end.

(** The PIDs selected by `f` (e.g., `spawnPIDOf`) from the actions of a
    list of actions paired with the PIDs of the acting processes. *)
(* TODO: do this with Applicative/Monad *)
Definition PIDsOf (f : Action -> option PID) (l : list (Action * PID)) : list PID :=
  flat_map (fun a =>
    match f a.1 with
    | Some ι => [ι]
    | None => []
    end) l.

(** Renaming a single PID *)
Definition renamePIDPID (p p' : PID) := fun s => if s =? p
                                                 then p'
                                                 else s.

(** PID renaming in signals *)
Definition renamePIDSignal (p p' : PID) (s : Signal) : Signal :=
match s with
 | SMessage e => SMessage (renamePIDVal p p' e)
 | SExit r b => SExit (renamePIDVal p p' r) b
 | SLink => s
 | SUnlink => s
end.

(** The PIDs used in signals *)
Definition usedPIDsSignal (s : Signal) : gset PID :=
match s with
 | SMessage e => usedPIDsVal e
 | SExit r b => usedPIDsVal r
 | SLink => ∅
 | SUnlink => ∅
end.

(** Notation for PID renaming in signals *)
Notation "e .ₛ[ x ↦ y ]" := (renamePIDSignal x y e) (at level 1).

(** Renaming a PID that does not occur in a signal leaves the signal
    unchanged. *)
Corollary isNotUsed_renamePID_sig :
  forall s from to, from ∉ (usedPIDsSignal s) -> renamePIDSignal from to s = s.
Proof.
  intros. destruct s; try reflexivity; simpl.
  * now rewrite isNotUsed_renamePID_val.
  * now rewrite isNotUsed_renamePID_val.
Qed.

(** Renaming the PID `from` to `to` and then back restores a signal in which `to`
    does not occur. *)
Corollary double_renamePID_sig :
  forall s from to, to ∉ (usedPIDsSignal s) -> renamePIDSignal to from (renamePIDSignal from to s) = s.
Proof.
  intros. destruct s; try reflexivity; simpl.
  * now rewrite double_renamePID_val.
  * now rewrite double_renamePID_val.
Qed.

(** Processes are compared by Leibniz equality (as an stdpp instance). *)
#[global] Instance Process_equiv : Equiv Process := eq.

(** The equivalence of processes is Leibniz equality. *)
#[global] Instance Process_leibniz : LeibnizEquiv Process.
Proof.
  intros x y H. exact H.
Defined.

(** PID renaming in mailboxes *)
Definition renamePIDMb (p p' : PID) (mb : Mailbox) : Mailbox :=
  (map (renamePIDVal p p') mb.1, map (renamePIDVal p p') mb.2).

(** Swaps the PIDs `p` and `p'`; it is used to rename the keys of dead
    processes, since PID renaming has to be injective there. *)
Definition renamePIDPID_sym (p p' : PID) := fun s => if s =? p
                                                     then p'
                                                     else if s =? p'
                                                      (* This part is needed
                                                         for Inj eq eq *)
                                                          then p
                                                          else s.

(** Swapping PIDs is injective. *)
#[global] Instance renamePIDPID_sym_Inj p p' : Inj eq eq (renamePIDPID_sym p p').
Proof.
  unfold Inj. intros. unfold renamePIDPID_sym in H.
  repeat case_match; eqb_to_eq; subst; auto; try congruence.
Defined.

#[global] Hint Resolve renamePIDPID_sym_Inj : core.
#[global] Hint Resolve prod_map_inj : core.
#[global] Hint Resolve id_inj : core.

(** PID renaming in processes: in live processes, the PID is renamed in all
    components; in dead processes, the keys (linked PIDs) are swapped, and
    the PID is renamed in the exit reasons. *)
Definition renamePIDProc (p p' : PID) (pr : Process) : Process :=
match pr with
| inl (fs, r, mb, links, flag) =>
  inl (renamePIDStack p p' fs, renamePIDRed p p' r,
       renamePIDMb p p' mb,
       set_map (renamePIDPID p p') links, flag)
| inr dpr => inr (kmap (renamePIDPID_sym p p') (fmap (renamePIDVal p p') dpr))
end.

(** The PIDs used in processes: in dead processes, both the linked PIDs and
    the PIDs of the exit reasons count. *)
Definition usedPIDsProc (p : Process) : gset PID :=
match p with
| inl (fs, r, mb, links, flag) =>
    usedPIDsStack fs ∪
    usedPIDsRed r ∪
    links ∪
    flat_union usedPIDsVal mb.1 ∪
    flat_union usedPIDsVal mb.2
| inr links => (* should links be considered? - Definitely *)
    (* map_fold (fun k x acc => {[k]} ∪ usedPIDsVal x ∪ acc) ∅ links <- simple, but no support with theorems *)
    @union_set _ _ _ gsetPID_elem_of _ (map_to_set (fun k x => {[k]} ∪ usedPIDsVal x) links)
end.

(** Case-splits on the PID equalities of `renamePIDPID` (`_sym`) in the goal
    or in a hypothesis. *)
Ltac renamePIDPID_case_match :=
  unfold renamePIDPID; repeat case_match; eqb_to_eq; subst; try lia.
Ltac renamePIDPID_case_match_hyp H :=
  unfold renamePIDPID in H; repeat case_match; eqb_to_eq; subst; try lia.
Ltac renamePIDPID_sym_case_match :=
  unfold renamePIDPID_sym; repeat case_match; eqb_to_eq; subst; try lia.
Ltac renamePIDPID_sym_case_match_hyp H :=
  unfold renamePIDPID_sym in H; repeat case_match; eqb_to_eq; subst; try lia.

(** Swapping `from` and `to` agrees with renaming the PID `from` to `to` on PIDs
    different from `to`. *)
Lemma renamePIDPID_sym_neq :
  forall from to ι,
  ι <> to ->
  renamePIDPID_sym from to ι = renamePIDPID from to ι.
Proof.
  unfold renamePIDPID_sym, renamePIDPID. intros.
  case_match; auto. case_match; auto.
  eqb_to_eq; congruence.
Qed.

(** Swapping the same two PIDs twice does nothing. *)
Lemma renamePIDPID_sym_invol : forall p p' ι,
  renamePIDPID_sym p p' (renamePIDPID_sym p p' ι) = ι.
Proof. intros. renamePIDPID_sym_case_match. Qed.

(** Looking up `ι` in a renamed dead process is the same as looking up the swapped
    `ι` in the original one, and renaming the result. *)
Lemma lookup_renamePIDDead : forall p p' (d : DeadProcess) ι,
  (kmap (renamePIDPID_sym p p') (renamePIDVal p p' <$> d) : DeadProcess) !! ι =
  renamePIDVal p p' <$> (d !! renamePIDPID_sym p p' ι).
Proof.
  intros. rewrite <- (renamePIDPID_sym_invol p p' ι) at 1.
  setoid_rewrite lookup_kmap; auto. by setoid_rewrite lookup_fmap.
Qed.

(** The PIDs used by a dead process are its linked PIDs, and the PIDs used by the
    exit reasons. *)
Lemma elem_of_usedPIDsDeadProc : forall (d : DeadProcess) ι,
  ι ∈ usedPIDsProc (inr d) <->
  exists k v, d !! k = Some v /\ (ι = k \/ ι ∈ usedPIDsVal v).
Proof.
  intros d ι. cbn. unfold union_set. rewrite elem_of_union_list. split.
  * intros (S & HS & Hι). apply elem_of_elements, elem_of_map_to_set in HS as (k & v & Hk & <-).
    exists k, v. split; [exact Hk|]. set_solver.
  * intros (k & v & Hk & Hι). exists ({[k]} ∪ usedPIDsVal v). split; [|set_solver].
    apply elem_of_elements, elem_of_map_to_set. eauto.
Qed.

(** Renaming the elements of a set of PIDs one by one is `renamePIDSet`. *)
Lemma set_map_renamePIDPID : forall p p' (S : gset PID),
  set_map (renamePIDPID p p') S = renamePIDSet p p' S.
Proof.
  intros. apply set_eq. intros x. rewrite elem_of_map. unfold renamePIDSet, renamePIDPID.
  split.
  * intros (y & -> & Hy). case_match; eqb_to_eq; subst; destruct decide; set_solver.
  * intros Hx. destruct (decide (p ∈ S)).
    - apply elem_of_union in Hx as [Hx|Hx].
      + exists p. rewrite Nat.eqb_refl. set_solver.
      + exists x. case_match; eqb_to_eq; set_solver.
    - exists x. case_match; eqb_to_eq; set_solver.
Qed.

(** `renamePIDSet` for singletons. *)
Lemma renamePIDSet_singleton : forall p p' ι,
  renamePIDSet p p' {[ι]} = {[renamePIDPID p p' ι]}.
Proof. intros. rewrite <- set_map_renamePIDPID. apply set_map_singleton_L. Qed.

(** Renaming the keys of the dead process that sends `v` to all `links` is the same
    as renaming the links first, if the new PID is not linked. *)
Lemma kmap_gset_to_gmap : forall p p' v (links : gset PID),
  p' ∉ links ->
  (kmap (renamePIDPID_sym p p') (gset_to_gmap v links) : DeadProcess) =
  gset_to_gmap v (set_map (renamePIDPID p p') links).
Proof.
  intros p p' v links Hp'. apply map_eq. intros ι. apply option_eq. intros w.
  setoid_rewrite lookup_kmap_Some; auto. setoid_rewrite lookup_gset_to_gmap_Some.
  rewrite elem_of_map. split.
  * intros (k & -> & Hk & <-). split; [|reflexivity]. exists k.
    split; [|assumption]. apply renamePIDPID_sym_neq. set_solver.
  * intros ((k & -> & Hk) & <-). exists k. split; [|by split].
    symmetry. apply renamePIDPID_sym_neq. set_solver.
Qed.

(** Renaming commutes with removing a PID from a set, if the new PID is neither
    in the set nor the removed PID. *)
Lemma set_map_renamePIDPID_difference : forall p p' ι (S : gset PID),
  p' ∉ S -> p' <> ι ->
  set_map (renamePIDPID p p') (S ∖ {[ι]}) =
  (set_map (renamePIDPID p p') S ∖ {[renamePIDPID p p' ι]} : gset PID).
Proof.
  intros p p' ι S HS Hι. apply set_eq. intros x.
  rewrite elem_of_difference, !elem_of_map, elem_of_singleton. split.
  * intros (y & -> & Hy). split; [set_solver|].
    assert (y <> ι) by set_solver. assert (y <> p') by set_solver. renamePIDPID_case_match.
  * intros ((y & -> & Hy) & Hne). exists y. split; [reflexivity|]. set_solver.
Qed.

(** Renaming a PID that does not occur in a process leaves the process
    unchanged; for dead processes, the new PID must not occur either, since
    their keys are swapped. *)
Corollary isNotUsed_renamePID_proc :
  forall p from to, from ∉ (usedPIDsProc p) ->
    to ∉ usedPIDsProc p -> (* needed for dead processes *)
    renamePIDProc from to p = p.
Proof.
  intros [[[[[fs r] [old new]] links] flag]|d] from to Hfrom Hto.
  * cbn in *. rewrite isNotUsed_renamePID_red, isNotUsed_renamePID_stack by set_solver.
    rewrite set_map_renamePIDPID. unfold renamePIDSet. rewrite decide_False by set_solver.
    unfold renamePIDMb. cbn.
    assert (forall l, from ∉ flat_union usedPIDsVal l -> map (renamePIDVal from to) l = l) as Hvals. {
      intros l Hl. pose proof (renamePID_agree_vals 0 0 from to 0 0 0 0 l (renamings_agree_unused _ _ _ Hl)) as HH.
      rewrite !(map_id_ext (renamePIDVal 0 0)) in HH; auto using renamePID_id_val. }
    rewrite !Hvals by set_solver. repeat f_equal. set_solver.
  * cbn. f_equal. apply map_eq. intros ι. rewrite lookup_renamePIDDead.
    rewrite elem_of_usedPIDsDeadProc in Hfrom, Hto.
    assert (d !! from = None) as Hf by (apply eq_None_not_Some; intros [v Hv]; eauto 10).
    assert (d !! to = None) as Ht by (apply eq_None_not_Some; intros [v Hv]; eauto 10).
    renamePIDPID_sym_case_match; rewrite ?Hf, ?Ht; auto.
    destruct (d !! ι) as [v|] eqn:Hv; setoid_rewrite Hv; [|done]. cbn. f_equal.
    apply isNotUsed_renamePID_val. eauto 10.
Qed.

(** Renaming the PID `from` to `to` and then back restores a process in which `to`
    does not occur. *)
Corollary double_renamePID_proc :
  forall p from to, to ∉ (usedPIDsProc p) -> renamePIDProc to from (renamePIDProc from to p) = p.
Proof.
  intros [[[[[fs r] [old new]] links] flag]|d] from to Hto.
  * cbn in *. rewrite double_renamePID_red, double_renamePID_stack by set_solver.
    rewrite !set_map_renamePIDPID.
    unfold renamePIDMb. cbn.
    assert (forall l, to ∉ flat_union usedPIDsVal l -> map (renamePIDVal to from) (map (renamePIDVal from to) l) = l) as Hvals. {
      intros l Hl. pose proof (renamePID_agree_vals to from from to 0 0 0 0 l (renamings_agree_double _ _ _ Hl)) as HH.
      rewrite !(map_id_ext (renamePIDVal 0 0)) in HH; auto using renamePID_id_val. }
    rewrite !Hvals by set_solver. repeat f_equal.
    assert (to ∉ links) by set_solver. clear -H. unfold renamePIDSet.
    destruct (decide (to = from)); subst; repeat destruct decide; try set_solver.
    all: apply set_eq; intros x; destruct (decide (x = from)); set_solver.
  * cbn. f_equal. apply map_eq. intros ι. rewrite !lookup_renamePIDDead.
    rewrite elem_of_usedPIDsDeadProc in Hto.
    replace (renamePIDPID_sym from to (renamePIDPID_sym to from ι)) with ι by renamePIDPID_sym_case_match.
    destruct (d !! ι) as [v|] eqn:Hv; setoid_rewrite Hv; [|done]. cbn. f_equal.
    apply double_renamePID_val. eauto 10.
Qed.

(** Notation for PID renaming in processes *)
Notation "e .ₚ⟦ x ↦ y ⟧" := (renamePIDProc x y e) (at level 1).

(** PID renaming in actions *)
Definition renamePIDAct (from to : PID) (a : Action) : Action :=
  match a with
  | ASend sender receiver t =>
    ASend (renamePIDPID from to sender) (renamePIDPID from to receiver) (renamePIDSignal from to t)
  | AArrive sender receiver t =>
    AArrive (renamePIDPID from to sender) (renamePIDPID from to receiver) (renamePIDSignal from to t)
  | ASelf ι => ASelf (renamePIDPID from to ι)
  | ASpawn ι t1 t2 lin =>
    ASpawn (renamePIDPID from to ι) (renamePIDVal from to t1) (renamePIDVal from to t2) lin
  | x => x
  end.

(** Notation for PID renaming in actions *)
Notation "e .ₐ⟦ x ↦ y ⟧" := (renamePIDAct x y e) (at level 1).

(** PID renaming commutes with pushing a message into a mailbox. *)
Lemma mailboxPush_renamePID :
  forall mb v from to, 
         renamePIDMb from to (mailboxPush mb v) =
         mailboxPush (renamePIDMb from to mb) (renamePIDVal from to v).
Proof.
  intros.
  unfold renamePIDMb, mailboxPush; simpl.
  destruct mb; simpl.
  rewrite map_app. now simpl.
Qed.

(** The PIDs used in actions *)
Definition usedPIDsAct (a : Action) : gset PID :=
match a with
 | ASend sender receiver t => {[sender]} ∪ {[receiver]} ∪ usedPIDsSignal t
 | AArrive sender receiver t => {[sender]} ∪ {[receiver]} ∪ usedPIDsSignal t
 | ASelf ι => {[ι]}
 | ASpawn ι t1 t2 _ => {[ι]} ∪ usedPIDsVal t1 ∪ usedPIDsVal t2
 | _ => ∅
end.

(** PID renaming does not change the length of a Core Erlang list. *)
Lemma len_renamePID :
  forall l from to, len l.⟦from ↦ to⟧ᵥ = len l.
Proof.
  valinduction; intros; simpl; try reflexivity.
  * now break_match_goal.
  * now rewrite IHl2.
  * constructor.
  * constructor; auto.
  * constructor.
  * constructor; auto.
Qed.

(** The current message of a renamed mailbox is the renamed current
    message. *)
Lemma peekMessage_renamePID :
  forall mb from to,
    peekMessage (renamePIDMb from to mb) = fmap (renamePIDVal from to) (peekMessage mb).
Proof.
  destruct mb. intros. simpl.
  now destruct l0.
Qed.

(** PID renaming commutes with `recvNext`. *)
Lemma recvNext_renamePID :
  forall mb from to,
    recvNext (renamePIDMb from to mb) = fmap (renamePIDMb from to) (recvNext mb).
Proof.
  destruct mb. intros. simpl. destruct l0; try reflexivity.
  cbn. unfold renamePIDMb. simpl. f_equal.
  simpl. by rewrite map_app.
Qed.

(** PID renaming commutes with `removeMessage`. *)
Lemma removeMessage_renamePID :
  forall mb from to,
    removeMessage (renamePIDMb from to mb) = fmap (renamePIDMb from to) (removeMessage mb).
Proof.
  destruct mb. intros. simpl. destruct l0; try reflexivity.
  simpl. f_equal. unfold renamePIDMb. simpl.
  f_equal. now rewrite map_app.
Qed.

(** Renaming the PID `a` to `b` maps `a` to `b`. *)
Lemma renamePIDPID_1 :
  forall a b, renamePIDPID a b a = b.
Proof.
  unfold renamePIDPID. intros. by rewrite Nat.eqb_refl.
Qed.

(** Swapping `a` and `b` maps `a` to `b`. *)
Lemma renamePIDPID_sym_1 :
  forall a b, renamePIDPID_sym a b a = b.
Proof.
  unfold renamePIDPID_sym. intros. by rewrite Nat.eqb_refl.
Qed.

(** Swapping `p` and `p'` maps `p'` to `p`. *)
Lemma renamePIDPID_sym_r : forall p p', renamePIDPID_sym p p' p' = p.
Proof. intros. renamePIDPID_sym_case_match. Qed.

(** Swapping `p` and `p'` does not change the other PIDs. *)
Lemma renamePIDPID_sym_other : forall p p' ι,
  ι <> p -> ι <> p' -> renamePIDPID_sym p p' ι = ι.
Proof. intros. renamePIDPID_sym_case_match. Qed.

(** Swapping a PID with itself does not change anything. *)
Lemma renamePIDPID_sym_id : forall p ι, renamePIDPID_sym p p ι = ι.
Proof. intros. renamePIDPID_sym_case_match. Qed.

(** Swapping is symmetric in the two PIDs. *)
Lemma renamePIDPID_sym_comm : forall p p' ι,
  renamePIDPID_sym p p' ι = renamePIDPID_sym p' p ι.
Proof. intros. renamePIDPID_sym_case_match. Qed.

(** Independent swaps commute. *)
Lemma renamePIDPID_sym_swap : forall from1 from2 to1 to2 ι,
  from1 <> from2 -> from1 <> to2 -> from2 <> to1 -> to1 <> to2 ->
  renamePIDPID_sym from1 to1 (renamePIDPID_sym from2 to2 ι) =
  renamePIDPID_sym from2 to2 (renamePIDPID_sym from1 to1 ι).
Proof. intros. renamePIDPID_sym_case_match. Qed.

(** PID renaming commutes with computing the exit reason of an exception. *)
Lemma renamePID_make_exit_signal :
  forall c r d from to,
    (make_exit_signal (c, r, d)).⟦from ↦ to⟧ᵥ =
    make_exit_signal (c, r.⟦from ↦ to⟧ᵥ, d.⟦from ↦ to⟧ᵥ).
Proof.
  destruct c; reflexivity.
Qed.

(** Only literals are renamed to literals. *)
Lemma renamePIDVal_VLit : forall from to v l,
  v.⟦from ↦ to⟧ᵥ = VLit l <-> v = VLit l.
Proof.
  intros. split; [|by intros ->].
  destruct v; simpl; try discriminate; auto. by case_match.
Qed.

(** Renaming is injective on PIDs different from the new PID. *)
Lemma renamePIDPID_neq : forall from to a b,
  to <> a -> to <> b -> a <> b -> renamePIDPID from to a <> renamePIDPID from to b.
Proof. intros. renamePIDPID_case_match. Qed.

(** Renaming does not change the boolean value of literals. *)
Lemma bool_from_lit_rename : forall from to v,
  bool_from_lit v.⟦from ↦ to⟧ᵥ = bool_from_lit v.
Proof. destruct v; simpl; auto. by case_match. Qed.

Opaque mailboxPush.
(** The process-local steps are preserved by renaming to a fresh PID (i.e.,
    one which is used neither by the process, nor by the action). *)
Theorem renamePID_is_preserved_local :
  forall p p' a, p -⌈a⌉-> p' ->
    forall from to,
      to ∉ (usedPIDsAct a) ->
      to ∉ (usedPIDsProc p) ->
      renamePIDProc from to p -⌈renamePIDAct from to a⌉->
      renamePIDProc from to p'.
Proof.
  intros p p' a Hstep from to Ha Hp.
  (* `kill`, `normal` and `infinity` are renamed only to themselves *)
  pose proof (renamePIDVal_VLit from to) as Hlit.
  assert (forall ι, (if from =? ι then VPid to else VPid ι) = VPid (renamePIDPID from to ι)) as HPid. {
    intros. unfold renamePIDPID. rewrite Nat.eqb_sym. by case_match. }
  inv Hstep; simpl in Ha, Hp; simpl;
    rewrite ?HPid, ?set_map_union_L, ?set_map_singleton_L, ?mailboxPush_renamePID.
  all: try by constructor.
  * (* p_local *)
    constructor. by apply renamePID_is_preserved.
  * (* p_exit_drop *)
    constructor.
    assert (dest <> source -> renamePIDPID from to dest <> renamePIDPID from to source) as Hneq. {
      apply renamePIDPID_neq; set_solver. }
    destruct H as [(-> & Hds & ->)|(Hs & -> & Hds)]; [left|right]; repeat split; auto.
    rewrite elem_of_map. intros (x & Hx & Hl). assert (x <> source) by set_solver.
    by apply (renamePIDPID_neq from to source x) in Hx; [|set_solver..].
  * (* p_exit_terminate *)
    rewrite fmap_gset_to_gmap, kmap_gset_to_gmap by set_solver. constructor.
    rewrite !Hlit.
    destruct H as [(-> & -> & ->)|[(-> & Hn & -> & Hl & Hk)|(-> & -> & -> & ->)]].
    - by left.
    - right. left. repeat split; auto. intros Hb. apply elem_of_map. eauto.
    - right. right. by repeat split.
  * (* p_exit_convert *)
    simpl. rewrite HPid. constructor. rewrite Hlit, elem_of_map. naive_solver.
  * (* p_unlink_arrived *)
    rewrite set_map_renamePIDPID_difference by set_solver. constructor.
  * (* p_unlink *)
    rewrite set_map_renamePIDPID_difference by set_solver. constructor.
  * (* p_dead *)
    setoid_rewrite fmap_delete. setoid_rewrite kmap_delete; auto.
    rewrite renamePIDPID_sym_neq by set_solver. constructor.
    rewrite lookup_renamePIDDead, <- renamePIDPID_sym_neq, renamePIDPID_sym_invol by set_solver.
    by setoid_rewrite H.
  * (* p_spawn *)
    constructor. by rewrite len_renamePID.
  * (* p_spawn_link *)
    constructor. by rewrite len_renamePID.
  * (* p_recv_peek_message_ok *)
    apply p_recv_peek_message_ok. by rewrite peekMessage_renamePID, H.
  * (* p_recv_peek_message_no_message *)
    constructor. by rewrite peekMessage_renamePID, H.
  * (* p_recv_next *)
    constructor. by rewrite recvNext_renamePID, H.
  * (* p_remove_message *)
    constructor. by rewrite removeMessage_renamePID, H.
  * (* p_recv_wait_timeout_0 *)
    unfold renamePIDMb. simpl. rewrite map_app. constructor.
  * (* p_recv_wait_timeout_invalid *)
    unfold renamePIDMb. simpl. rewrite map_app. constructor; by rewrite Hlit.
  * (* p_set_flag *)
    rewrite <- (bool_from_lit_rename from to) in H. destruct flag; by constructor.
  * (* p_set_flag_exc *)
    rewrite <- (bool_from_lit_rename from to) in H. by constructor.
  * (* p_terminate *)
    rewrite fmap_gset_to_gmap, kmap_gset_to_gmap by set_solver. constructor.
  * (* p_terminate_exc *)
    destruct exc as [[c reas] det].
    rewrite fmap_gset_to_gmap, kmap_gset_to_gmap, renamePID_make_exit_signal by set_solver. constructor.
Qed.
Transparent mailboxPush.

(** Renaming a PID to itself leaves a process unchanged. *)
Corollary renamePID_id_proc :
  forall pr p, renamePIDProc p p pr = pr.
Proof.
  intros [[[[[fs r] [old new]] links] flag]|d] p.
  * cbn. rewrite renamePID_id_stack, renamePID_id_red. unfold renamePIDMb. cbn.
    rewrite !map_id_ext by (intros; apply renamePID_id_val).
    rewrite set_map_renamePIDPID. repeat f_equal. unfold renamePIDSet.
    destruct decide; [|set_solver]. apply set_eq. intros x. destruct (decide (x = p)); set_solver.
  * cbn. f_equal. apply map_eq. intros ι. rewrite lookup_renamePIDDead.
    replace (renamePIDPID_sym p p ι) with ι by renamePIDPID_sym_case_match.
    destruct (d !! ι) as [v|] eqn:Hv; setoid_rewrite Hv; [|done]. cbn. by rewrite renamePID_id_val.
Qed.

(** Renaming a PID to itself leaves a signal unchanged. *)
Corollary renamePID_id_sig :
  forall s p, renamePIDSignal p p s = s.
Proof.
  destruct s; intros; simpl; try reflexivity.
  all: by rewrite renamePID_id_val.
Qed.

(** Renaming a PID to itself leaves an action unchanged. *)
Corollary renamePID_id_act :
  forall a p, renamePIDAct p p a = a.
Proof.
  destruct a; intros; simpl; try reflexivity.
  4: do 2 rewrite renamePID_id_val. 1-2: rewrite renamePID_id_sig.
  all: by renamePIDPID_case_match.
Qed.

(** Renaming a PID that does not occur in an action leaves the action
    unchanged. *)
Corollary isNotUsed_renamePID_act :
  forall a from to, from ∉ (usedPIDsAct a) -> renamePIDAct from to a = a.
Proof.
  destruct a; intros; simpl in *; try reflexivity.
  all: rewrite ?isNotUsed_renamePID_sig, ?isNotUsed_renamePID_val by set_solver.
  all: f_equal; renamePIDPID_case_match; set_solver.
Qed.

(** Renaming the PID `from` to `to` and then back restores an action in which `to`
    does not occur. *)
Corollary double_renamePID_act :
  forall a from to, to ∉ (usedPIDsAct a) -> renamePIDAct to from (renamePIDAct from to a) = a.
Proof.
  destruct a; intros; simpl in *; try reflexivity.
  all: rewrite ?double_renamePID_sig, ?double_renamePID_val by set_solver.
  all: f_equal; renamePIDPID_case_match; set_solver.
Qed.

(** Two independent PID renamings (`from1 ≠ from2`, `from1 ≠ to2`,
    `from2 ≠ to1`) can be applied to a signal in either order. *)
Corollary renamePID_swap_sig :
  forall s from1 from2 to1 to2, from1 ≠ from2 -> from1 ≠ to2 -> from2 ≠ to1 ->
               renamePIDSignal from1 to1 (renamePIDSignal from2 to2 s) =
               renamePIDSignal from2 to2 (renamePIDSignal from1 to1 s).
Proof.
  destruct s; intros; try reflexivity; simpl.
  * by rewrite renamePID_swap_val.
  * by rewrite renamePID_swap_val.
Qed.

(** Two independent PID renamings (`from1 ≠ from2`, `from1 ≠ to2`,
    `from2 ≠ to1`) can be applied to an action in either order. *)
Corollary renamePID_swap_act :
  forall a from1 from2 to1 to2, from1 ≠ from2 -> from1 ≠ to2 -> from2 ≠ to1 ->
               renamePIDAct from1 to1 (renamePIDAct from2 to2 a) =
               renamePIDAct from2 to2 (renamePIDAct from1 to1 a).
Proof.
  destruct a; intros; simpl; try reflexivity.
  all: rewrite 1?renamePID_swap_sig, ?(renamePID_swap_val t1), ?(renamePID_swap_val t2) by assumption.
  all: f_equal; renamePIDPID_case_match.
Qed.

(** Two independent PID renamings with different new PIDs can be applied to a
    process in either order (the extra condition `to1 ≠ to2` is needed
    because the keys of dead processes are swapped). *)
Corollary renamePID_swap_proc :
  forall p from1 from2 to1 to2, from1 ≠ from2 -> from1 ≠ to2 -> from2 ≠ to1 -> to1 ≠ to2 ->
               renamePIDProc from1 to1 (renamePIDProc from2 to2 p) =
               renamePIDProc from2 to2 (renamePIDProc from1 to1 p).
Proof.
  intros [[[[[fs r] [old new]] links] flag]|d] from1 from2 to1 to2 H1 H2 H3 H4.
  * cbn. rewrite renamePID_swap_red, renamePID_swap_stack by assumption.
    unfold renamePIDMb. cbn.
    rewrite !(renamePID_agree_vals from1 to1 from2 to2 from2 to2 from1 to1) by (intros; by apply renamings_agree_swap).
    do 3 f_equal. apply set_eq. intros x.
    rewrite !elem_of_map. setoid_rewrite elem_of_map.
    split; intros (y & -> & z & -> & Hz).
    all: eexists; split; [|exists z; split; [reflexivity|exact Hz]]; renamePIDPID_case_match.
  * cbn. f_equal. apply map_eq. intros ι. rewrite !lookup_renamePIDDead.
    replace (renamePIDPID_sym from1 to1 (renamePIDPID_sym from2 to2 ι)) with
            (renamePIDPID_sym from2 to2 (renamePIDPID_sym from1 to1 ι)) by renamePIDPID_sym_case_match.
    destruct (d !! _) as [v|]; [|done]. cbn. f_equal. by apply renamePID_swap_val.
Qed.

(** Renaming the PID `p` to `p'` in a signal removes `p` from its used PIDs, and
    adds `p'` if `p` was used. *)
Corollary usedPIDsSig_rename :
  (forall s p p',
    usedPIDsSignal (renamePIDSignal p p' s) = if decide (p ∈ usedPIDsSignal s)
                                        then {[p']} ∪ usedPIDsSignal s ∖ {[p]}
                                        else usedPIDsSignal s ∖ {[p]}).
Proof.
  destruct s; intros; simpl.
  3-4: set_solver.
  1-2: rewrite usedPIDsVal_rename; set_solver.
Qed.

(** Renaming the PID `p` to `p'` in an action removes `p` from its used PIDs, and
    adds `p'` if `p` was used. *)
Corollary usedPIDsAct_rename :
  (forall a p p',
    usedPIDsAct (renamePIDAct p p' a) = if decide (p ∈ usedPIDsAct a)
                                        then {[p']} ∪ usedPIDsAct a ∖ {[p]}
                                        else usedPIDsAct a ∖ {[p]}).
Proof.
  intros a p p'. change (usedPIDsAct (renamePIDAct p p' a) = renamePIDSet p p' (usedPIDsAct a)).
  destruct a; simpl.
  all: rewrite ?renamePIDSet_union, ?renamePIDSet_singleton, ?renamePIDSet_empty, ?usedPIDsSig_rename, ?usedPIDsVal_rename.
  all: try reflexivity. all: set_solver.
Qed.

(** Renaming the PID `p` to `p'` in a live process removes `p` from its used PIDs,
    and adds `p'` if `p` was used. *)
Corollary usedPIDsLiveProc_rename :
  forall pr p p',
    usedPIDsProc (renamePIDProc p p' (inl pr)) = if decide (p ∈ usedPIDsProc (inl pr))
                                        then {[p']} ∪ usedPIDsProc (inl pr) ∖ {[p]}
                                        else usedPIDsProc (inl pr) ∖ {[p]}.
Proof.
  intros [[[[fs r] [old new]] links] flag] p p'. simpl.
  rewrite set_map_renamePIDPID, usedPIDsStack_rename, usedPIDsRed_rename, !usedPIDsVals_rename.
  symmetry. apply (eq_trans (renamePIDSet_union _ _ _ _)). by rewrite !renamePIDSet_union.
Qed.

(** The used PIDs of a renamed dead process, described with the original process. *)
Lemma elem_of_usedPIDsDeadProc_rename : forall (d : DeadProcess) ι p p',
  ι ∈ usedPIDsProc (renamePIDProc p p' (inr d)) <->
  exists k v, d !! k = Some v /\ (ι = renamePIDPID_sym p p' k \/ ι ∈ renamePIDSet p p' (usedPIDsVal v)).
Proof.
  intros. cbn [renamePIDProc]. rewrite elem_of_usedPIDsDeadProc. split.
  * intros (k & v & Hk & Hι). setoid_rewrite lookup_kmap_Some in Hk; auto. destruct Hk as (k' & -> & Hk).
    setoid_rewrite lookup_fmap_Some in Hk. destruct Hk as (w & <- & Hk).
    rewrite usedPIDsVal_rename in Hι. eauto.
  * intros (k & v & Hk & Hι). exists (renamePIDPID_sym p p' k), (renamePIDVal p p' v).
    rewrite usedPIDsVal_rename. split; [|exact Hι].
    setoid_rewrite lookup_kmap; auto. setoid_rewrite lookup_fmap. by setoid_rewrite Hk.
Qed.

(** PID renaming does not change whether a PID different from the old and the
    new PID occurs in a dead process. *)
Theorem usedPIDsDeadProc_rename_neq :
  forall d ι p p',
  ι <> p -> ι <> p' ->
  ι ∈ usedPIDsProc (inr d) <->
  ι ∈ usedPIDsProc (inr d) .ₚ⟦ p ↦ p' ⟧.
Proof.
  intros d ι p p' Hp Hp'. rewrite elem_of_usedPIDsDeadProc, elem_of_usedPIDsDeadProc_rename.
  unfold renamePIDSet.
  split; intros (k & v & Hk & [Hι|Hι]); exists k, v; (split; [exact Hk|]).
  * left. subst. renamePIDPID_sym_case_match.
  * right. destruct decide; set_solver.
  * left. renamePIDPID_sym_case_match_hyp Hι.
  * right. destruct decide; set_solver.
Qed.

(** If the renamed PID occurs in a renamed dead process, then the new PID
    occurs in the original process. *)
Theorem usedPIDsDeadProc_rename_old :
  forall d p p',
  p ∈ usedPIDsProc (inr d) .ₚ⟦ p ↦ p' ⟧ ->
  p' ∈ usedPIDsProc (inr d).
Proof.
  intros d p p'. rewrite elem_of_usedPIDsDeadProc, elem_of_usedPIDsDeadProc_rename.
  intros (k & v & Hk & [Hι|Hι]); exists k, v; (split; [exact Hk|]).
  * left. renamePIDPID_sym_case_match_hyp Hι.
  * right. unfold renamePIDSet in Hι. destruct decide; set_solver.
Qed.

(** If the old PID occurs in a dead process, then the new PID occurs in the
    renamed process. *)
Theorem usedPIDsDeadProc_rename_new :
  forall d p p',
  p ∈ usedPIDsProc (inr d) ->
  p' ∈ usedPIDsProc (inr d) .ₚ⟦ p ↦ p' ⟧ .
Proof.
  intros d p p'. rewrite elem_of_usedPIDsDeadProc, elem_of_usedPIDsDeadProc_rename.
  intros (k & v & Hk & [Hι|Hι]); exists k, v; (split; [exact Hk|]).
  * left. subst. by rewrite renamePIDPID_sym_1.
  * right. unfold renamePIDSet. rewrite decide_True; set_solver.
Qed.

(** Renaming the PID `p` to a fresh `p'` in a dead process removes `p` from its used
    PIDs, and adds `p'` if `p` was used. *)
Theorem usedPIDsDeadProc_rename :
  forall pr p p',
    p' ∉ usedPIDsProc (inr pr) -> (* Renaming is symmetric for dead processes, thus
                                     this side condition is needed. E.g.,
                                     inr [(p', 'ok')] *)
    usedPIDsProc (renamePIDProc p p' (inr pr)) = if decide (p ∈ usedPIDsProc (inr pr))
                                        then {[p']} ∪ usedPIDsProc (inr pr) ∖ {[p]}
                                        else usedPIDsProc (inr pr) ∖ {[p]}.
Proof.
  intros pr p p' Hp'. destruct decide as [Hp|Hp].
  * apply set_eq. intros ι.
    destruct (decide (ι = p')) as [->|Hne]; [|destruct (decide (ι = p)) as [->|Hne']].
    - pose proof (usedPIDsDeadProc_rename_new pr p p' Hp). set_solver.
    - pose proof (usedPIDsDeadProc_rename_old pr p p'). set_solver.
    - rewrite <- usedPIDsDeadProc_rename_neq by assumption. set_solver.
  * rewrite isNotUsed_renamePID_proc by assumption. set_solver.
Qed.

(** * Strict equality of signals *)

(** Strict boolean equality of signals, based on `Val_eqb_strict`. *)
Definition Signal_eqb_strict (sig1 sig2 : Signal) : bool :=
  match sig1, sig2 with
  | SMessage v1, SMessage v2 => Val_eqb_strict v1 v2
  | SExit v1 b1, SExit v2 b2 => Val_eqb_strict v1 v2 && Bool.eqb b1 b2
  | SLink, SLink => true
  | SUnlink, SUnlink => true
  | _, _ => false
  end.

(** `Signal_eqb_strict` is reflexive. *)
Lemma Signal_eqb_strict_refl: forall sig, Signal_eqb_strict sig sig = true.
Proof.
  intros. destruct sig; simpl; auto.
  * apply eqb_strict_refl_val.
  * rewrite eqb_strict_refl_val. simpl. apply eqb_reflx.
Qed.

(** `Signal_eqb_strict` decides the equality of signals. *)
Lemma Signal_eqb_strict_eq: forall sig1 sig2, Signal_eqb_strict sig1 sig2 = true <-> sig1 = sig2.
Proof.
  intros. split; [|intros ->; apply Signal_eqb_strict_refl].
  destruct sig1, sig2; simpl; try done; intros H.
  * by apply eqb_strict_eq_val in H as ->.
  * apply andb_true_iff in H as [->%eqb_strict_eq_val ->%eqb_prop]. reflexivity.
Qed.

(** * Properties of the process-local semantics *)

(** Values converted to booleans by `bool_from_lit` are closed. *)
Theorem bool_from_lit_val :
  forall y e, Some y = bool_from_lit e -> VALCLOSED e.
Proof.
  destruct e; intros; inversion H.
  now constructor.
Qed.

(** The process-local semantics is deterministic for a given action. *)
Lemma process_local_determinism :
  forall p p' a, p -⌈a⌉-> p' -> forall p'', p -⌈a⌉-> p'' -> p' = p''.
Proof.
  intros p p' a Hs1 p'' Hs2.
  inv Hs1; inv Hs2; try reflexivity; try congruence.
  (* the side conditions of signal arrival exclude each other *)
  all: try (rename select (_ \/ _) into Hc1; rename select (_ \/ _) into Hc2; naive_solver).
  (* sequential steps *)
  { rename select (⟨_, _⟩ --> ⟨_, _⟩) into Hs. eapply step_determinism in Hs; [|exact H].
    by destruct Hs as [-> ->]. }
  (* no sequential step applies to the concurrent redexes *)
  all: rename select (⟨_, _⟩ --> ⟨_, _⟩) into Hs; inv Hs; simpl in *; by try invSome.
Qed.

(** Only live processes can take `τ` steps. *)
Theorem internal_is_alive :
  forall p p', p -⌈τ⌉-> p' -> exists pa, p = inl pa.
Proof.
  intros. inversion H; subst; try (do 2 eexists; split; reflexivity).
Qed.

(** * Equality of signals up to `Val_eqb` *)

(** Boolean equality of signals based on `Val_eqb` (which considers all PIDs
    equal, see `Equalities.v`); used to compare the barbs of nodes in the
    bisimulations. *)
Definition Signal_eqb (s1 s2 : Signal) : bool :=
match s1,  s2 with
 | SMessage m, SMessage m' => m =ᵥ m'
 | SExit r b, SExit r' b' => Bool.eqb b b' && (r =ᵥ r')
 | SLink, SLink => true
 | SUnlink, SUnlink => true
 | _, _ => false
end.

Notation "s1 ==ₛ s2" := (Signal_eqb s1 s2) (at level 69, no associativity).

(** The propositional version of `Signal_eqb` *)
Definition Signal_eq (s1 s2 : Signal) : Prop := s1 ==ₛ s2 = true.

Arguments Signal_eq s1 s2 /.

Notation "s1 =ₛ s2" := (Signal_eq s1 s2) (at level 69, no associativity).

(** `Signal_eq` unfolds to `Signal_eqb` with `simpl` (because of its
    `Arguments` declaration). *)
Local Example Signal_eq_unfold : forall s1 s2, s1 ==ₛ s2 = true -> s1 =ₛ s2.
Proof.
  intros. simpl. assumption.
Qed.

(** `=ₛ` is reflexive. *)
Corollary Signal_eq_refl :
  forall s, s =ₛ s.
Proof.
  destruct s; cbn; try reflexivity.
  * cbn. unfold "=ₛ". simpl. apply Val_eqb_refl.
  * cbn. unfold "=ₛ". simpl. rewrite Val_eqb_refl.
    now destruct b.
Qed.

(** `=ₛ` is symmetric. *)
Corollary Signal_eq_sym :
  forall s s', s =ₛ s' -> s' =ₛ s.
Proof.
  destruct s eqn:ES1, s' eqn:ES2; unfold "=ₛ"; cbn; intro H; try reflexivity; try now inv H.
  * now rewrite Val_eqb_sym.
  * cbn. rewrite Val_eqb_sym.
    destruct b, b0; auto.
Qed.

(** `=ₛ` is transitive. *)
Corollary Signal_eq_trans :
  forall s s' s'', s =ₛ s' -> s' =ₛ s'' -> s =ₛ s''.
Proof.
  destruct s, s', s''; simpl; try done.
  * apply Val_eqb_trans.
  * intros [->%eqb_prop H1]%andb_true_iff [->%eqb_prop H2]%andb_true_iff.
    rewrite eqb_reflx. by eapply Val_eqb_trans.
Qed.

(** The pointwise extension of `=ₛ` to optional signal lists (used to compare
    the barbs of nodes) is reflexive. *)
Corollary Signal_list_eq_refl :
  forall l, option_list_biforall Signal_eq l l.
Proof.
  intros. apply option_biforall_refl. intros. apply Signal_eq_refl.
Qed.

(** The pointwise extension of `=ₛ` to optional signal lists is symmetric. *)
Corollary Signal_list_eq_sym :
  forall l l', option_list_biforall Signal_eq l l' ->
    option_list_biforall Signal_eq l' l.
Proof.
  intros. apply option_biforall_sym; auto using Signal_eq_sym.
Qed.

(** The pointwise extension of `=ₛ` to optional signal lists is transitive. *)
Corollary Signal_list_eq_trans :
  forall l l' l'', option_list_biforall Signal_eq l l' ->
    option_list_biforall Signal_eq l' l'' ->
    option_list_biforall Signal_eq l l''.
Proof.
  intros. eapply option_biforall_trans; eauto using Signal_eq_trans.
Qed.

(** A signal is `=ₛ`-equal to its PID-renamed version. *)
Lemma Signal_eq_renamePID :
  forall s from to,
    s =ₛ renamePIDSignal from to s.
Proof.
  destruct s; intros; try reflexivity.
  all: unfold Signal_eq; simpl; rewrite renamePID_Val_eqb.
  2: rewrite eqb_reflx.
  all: reflexivity.
Qed.
