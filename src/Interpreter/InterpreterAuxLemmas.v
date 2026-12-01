From CoreErlang.Concurrent  Require Export NodeSemanticsLemmas.
From CoreErlang.Interpreter Require Export InterpreterAux.

(** This file contains equivalence lemmas about the wrapper functions and
    swapped functions found in `InterpreterAux.v`: each `_Interp` variant is
    equal to the original function of the semantics. For more information
    about why these were swapped in the interpreter, see the comments in
    `InterpreterAux.v`. The lemmas are used in `Equivalences.v`.
*)

(** * Simulated built-in functions *)

(** `eval_logical_Interp` is equal to `eval_logical`. *)
Lemma eval_logical_equiv: forall (mname fname : string) (params : list Val),
  eval_logical mname fname params = eval_logical_Interp mname fname params.
Proof.
  intros. unfold eval_logical_Interp.
  unfold eval_logical.
  destruct (convert_string_to_code (mname, fname)) eqn:Hcstc; try reflexivity.
  all: try destruct params; try reflexivity; try destruct params; try reflexivity; try destruct params; 
       try reflexivity; repeat setoid_rewrite Val_eqb_strict_lit_eqb; reflexivity.
Qed.

(** `eval_check_Interp` is equal to `eval_check`. *)
Lemma eval_check_equiv: forall (mname fname : string) (params : list Val),
  eval_check mname fname params = eval_check_Interp mname fname params.
Proof.
  intros. unfold eval_check_Interp.
  unfold eval_check.
  destruct (convert_string_to_code (mname, fname)) eqn:Hcstc; try reflexivity.
  destruct params; try reflexivity; destruct params; try reflexivity;
  repeat setoid_rewrite Val_eqb_strict_lit_eqb; reflexivity.
Qed.

(** `eval_funinfo_Interp` is equal to `eval_funinfo`. *)
Lemma eval_funinfo_equiv: forall (params : list Val),
  eval_funinfo params = eval_funinfo_Interp params.
Proof.
  intros. unfold eval_funinfo_Interp.
  destruct params; try reflexivity.
  destruct v; try destruct params; try destruct params; try reflexivity.
  setoid_rewrite Val_eqb_strict_lit_eqb. reflexivity.
Qed.

(** `eval_Interp` is equal to `eval`. *)
Lemma eval_equiv: forall (mname : string) (fname : string) (params : list Val),
  eval mname fname params = eval_Interp mname fname params.
Proof.
  intros. unfold eval_Interp.
  rewrite <- eval_logical_equiv.
  rewrite <- eval_funinfo_equiv.
  rewrite <- eval_check_equiv.
  reflexivity.
Qed.

(** `create_result_Interp` is equal to `create_result`. *)
Lemma create_result_equiv: forall (ident : FrameIdent) (vl : list Val),
  create_result ident vl = create_result_Interp ident vl.
Proof.
  intros. unfold create_result_Interp.
  destruct ident; try reflexivity.
  destruct m; try reflexivity. destruct l; try reflexivity. destruct f; try reflexivity.
  destruct l; try reflexivity. rewrite <- eval_equiv. reflexivity.
Qed.

(** * Used PIDs *)

(** `flat_union_Interp` is equal to `flat_union`, if the united functions are
    equal on the elements of the list. *)
Lemma flat_union_Interp_equiv {A} (f g : A -> gset PID) (l : list A) :
  Forall (fun x => f x = g x) l -> flat_union f l = flat_union_Interp g l.
Proof.
  induction 1; simpl; [reflexivity|].
  unfold pids_union. by rewrite H, IHForall.
Qed.

(** The `_Interp` variants of `usedPIDsExp`, `usedPIDsNVal`, `usedPIDsVal` and
    `usedPIDsPat` are equal to the originals. The list motives are stated
    in the form expected by `flat_union_Interp_equiv`. *)
Theorem usedPIDs_equiv :
     (forall e, usedPIDsExp e = usedPIDsExp_Interp e)
  /\ (forall e, usedPIDsNVal e = usedPIDsNVal_Interp e)
  /\ (forall v, usedPIDsVal v = usedPIDsVal_Interp v)
  /\ (forall p, usedPIDsPat p = usedPIDsPat_Interp p).
Proof.
  apply Exp_ind with
    (Q  := Forall (fun e => usedPIDsExp e = usedPIDsExp_Interp e))
    (QV := Forall (fun v => usedPIDsVal v = usedPIDsVal_Interp v))
    (R  := Forall (fun x => usedPIDsExp x.1 ∪ usedPIDsExp x.2 =
                            pids_union (usedPIDsExp_Interp x.1) (usedPIDsExp_Interp x.2)))
    (RV := Forall (fun x => usedPIDsVal x.1 ∪ usedPIDsVal x.2 =
                            pids_union (usedPIDsVal_Interp x.1) (usedPIDsVal_Interp x.2)))
    (VV := Forall (fun x => usedPIDsExp x.2 = usedPIDsExp_Interp x.2))
    (W  := Forall (fun x =>
             flat_union usedPIDsPat x.1.1 ∪ usedPIDsExp x.1.2 ∪ usedPIDsExp x.2 =
             pids_union (pids_union (flat_union_Interp usedPIDsPat_Interp x.1.1)
                                    (usedPIDsExp_Interp x.1.2))
                        (usedPIDsExp_Interp x.2)))
    (Z  := Forall (fun x => usedPIDsExp x.2 = usedPIDsExp_Interp x.2))
    (PQ := Forall (fun p => usedPIDsPat p = usedPIDsPat_Interp p))
    (PR := Forall (fun x => usedPIDsPat x.1 ∪ usedPIDsPat x.2 =
                            pids_union (usedPIDsPat_Interp x.1) (usedPIDsPat_Interp x.2)))
    (PT := Forall (fun x => usedPIDsPat (seg_val x) ∪ usedPIDsVal (seg_size x) =
                            pids_union (usedPIDsPat_Interp (seg_val x))
                                       (usedPIDsVal_Interp (seg_size x))));
  intros; simpl.
  (* the cons cases of the list motives *)
  all: try (constructor; [|assumption]; simpl; unfold pids_union).
  (* the flat unions are handled by `flat_union_Interp_equiv` *)
  all: try (erewrite flat_union_Interp_equiv by eassumption).
  all: unfold pids_union, pids_empty, pids_singleton.
  all: try (apply flat_union_Interp_equiv; assumption).
  all: try (f_equal; [assumption|apply flat_union_Interp_equiv; assumption]).
  all: try set_solver.
Qed.

(** `usedPIDsExp_Interp` is equal to `usedPIDsExp`. *)
Corollary usedPIDsExp_equiv : forall (e : Exp), usedPIDsExp e = usedPIDsExp_Interp e.
Proof.
  apply usedPIDs_equiv.
Qed.

(** `usedPIDsPat_Interp` is equal to `usedPIDsPat`. *)
Corollary usedPIDsPat_equiv : forall (p : Pat), usedPIDsPat p = usedPIDsPat_Interp p.
Proof.
  apply usedPIDs_equiv.
Qed.

(** `usedPIDsVal_Interp` is equal to `usedPIDsVal`. *)
Corollary usedPIDsVal_equiv : forall (v : Val), usedPIDsVal v = usedPIDsVal_Interp v.
Proof.
  apply usedPIDs_equiv.
Qed.

(** `usedPIDsRed_Interp` is equal to `usedPIDsRed`. *)
Lemma usedPIDsRed_equiv : forall (r : Redex), usedPIDsRed r = usedPIDsRed_Interp r.
Proof.
  intros. destruct r; simpl.
  * apply usedPIDsExp_equiv.
  * apply flat_union_Interp_equiv, Forall_true, usedPIDsVal_equiv.
  * unfold pids_union. by rewrite !usedPIDsVal_equiv.
  * reflexivity.
Qed.

(** `usedPIDsFrameId_Interp` is equal to `usedPIDsFrameId`. *)
Lemma usedPIDsFrameId_equiv : forall (i : FrameIdent),
  usedPIDsFrameId i = usedPIDsFrameId_Interp i.
Proof.
  intros. destruct i; simpl; try reflexivity.
  * unfold pids_union. by rewrite !usedPIDsVal_equiv.
  * apply usedPIDsVal_equiv.
Qed.

(** `flat_union_Interp usedPIDsPat_Interp` is equal to
    `flat_union usedPIDsPat`. *)
Lemma usedPIDsPats_equiv : forall (l : list Pat),
  flat_union usedPIDsPat l = flat_union_Interp usedPIDsPat_Interp l.
Proof.
  intros. apply flat_union_Interp_equiv, Forall_true, usedPIDsPat_equiv.
Qed.

(** The PIDs of a clause of a case expression (or frame) are computed the
    same way by the original and the `_Interp` functions. *)
Lemma usedPIDsClause_equiv : forall (x : list Pat * Exp * Exp),
  flat_union usedPIDsPat x.1.1 ∪ usedPIDsExp x.1.2 ∪ usedPIDsExp x.2 =
  pids_union (pids_union (flat_union_Interp usedPIDsPat_Interp x.1.1)
                         (usedPIDsExp_Interp x.1.2))
             (usedPIDsExp_Interp x.2).
Proof.
  intros. unfold pids_union. by rewrite usedPIDsPats_equiv, !usedPIDsExp_equiv.
Qed.

(** `usedPIDsFrame_Interp` is equal to `usedPIDsFrame`. *)
Lemma usedPIDsFrame_equiv : forall (f : Frame), usedPIDsFrame f = usedPIDsFrame_Interp f.
Proof.
  intros. destruct f; simpl; unfold pids_union.
  * apply usedPIDsExp_equiv.
  * apply usedPIDsVal_equiv.
  * rewrite usedPIDsFrameId_equiv,
      (flat_union_Interp_equiv _ usedPIDsVal_Interp),
      (flat_union_Interp_equiv _ usedPIDsExp_Interp).
    1: set_solver.
    all: apply Forall_true; intros; apply usedPIDs_equiv.
  * apply flat_union_Interp_equiv, Forall_true, usedPIDsExp_equiv.
  * rewrite usedPIDsExp_equiv. f_equal.
    apply flat_union_Interp_equiv, Forall_true, usedPIDsExp_equiv.
  * rewrite usedPIDsVal_equiv. f_equal.
    apply flat_union_Interp_equiv, Forall_true, usedPIDsExp_equiv.
  * apply flat_union_Interp_equiv, Forall_true, usedPIDsClause_equiv.
  * rewrite usedPIDsExp_equiv,
      (flat_union_Interp_equiv _ usedPIDsVal_Interp),
      (flat_union_Interp_equiv _ _ _ (Forall_true _ _ usedPIDsClause_equiv)).
    1: set_solver.
    apply Forall_true, usedPIDsVal_equiv.
  * apply usedPIDsExp_equiv.
  * apply usedPIDsExp_equiv.
  * by rewrite !usedPIDsExp_equiv.
  * (* FSeg1 *)
    apply usedPIDsExp_equiv.
  * (* FSeg2 *)
    apply usedPIDsVal_equiv.
Qed.

(** `usedPIDsStack_Interp` is equal to `usedPIDsStack`. *)
Lemma usedPIDsStack_equiv : forall (fs : FrameStack), usedPIDsStack fs = usedPIDsStack_Interp fs.
Proof.
  intros. apply flat_union_Interp_equiv, Forall_true, usedPIDsFrame_equiv.
Qed.

(** `usedPIDsProc_Interp` is equal to `usedPIDsProc`. *)
Lemma usedPIDsProc_equiv : forall (p : Process), usedPIDsProc p = usedPIDsProc_Interp p.
Proof.
  intros. destruct p; simpl.
  * destruct l as [[[[fs r] [mb1 mb2]] links] flag]. simpl. unfold pids_union.
    rewrite usedPIDsStack_equiv, usedPIDsRed_equiv,
      !(flat_union_Interp_equiv _ usedPIDsVal_Interp).
    1: set_solver.
    all: apply Forall_true, usedPIDsVal_equiv.
  * unfold pids_map_set_union, pids_insert. f_equal.
    induction d using map_first_key_ind.
    + unfold map_to_set. setoid_rewrite map_to_list_empty. simpl. reflexivity.
    + unfold map_to_set.
      assert ((map_to_list (<[i:=x]> m) = ((i, x) ::map_to_list m))).
      { apply map_to_list_insert_first_key; assumption. }
      setoid_rewrite H1. clear H1. simpl. f_equal.
      - rewrite usedPIDsVal_equiv. f_equal. set_solver.
      - exact IHd.
Qed.

(** `allPIDsPool_Interp` is equal to `allPIDsPool`. *)
Lemma allPIDsPool_equiv: forall (p : ProcessPool), allPIDsPool p = allPIDsPool_Interp p.
Proof.
  intros. apply flat_union_Interp_equiv, Forall_true. intros [ι proc].
  unfold pids_insert. rewrite usedPIDsProc_equiv. set_solver.
Qed.

(** `usedPIDsSignal_Interp` is equal to `usedPIDsSignal`. *)
Lemma usedPIDsSignal_equiv: forall (s : Signal), usedPIDsSignal s = usedPIDsSignal_Interp s.
Proof.
  intros.
  destruct s; auto; simpl.
  all: apply usedPIDsVal_equiv.
Qed.

(** `allPIDsEther_Interp` is equal to `allPIDsEther`. *)
Lemma allPIDsEther_equiv : forall (eth : Ether), allPIDsEther eth = allPIDsEther_Interp eth.
Proof.
  intros. apply flat_union_Interp_equiv, Forall_true. intros [[ιs ιd] sigs].
  unfold pids_union, pids_insert, pids_singleton.
  rewrite (flat_union_Interp_equiv _ usedPIDsSignal_Interp).
  1: set_solver.
  apply Forall_true, usedPIDsSignal_equiv.
Qed.

(** `usedInPool_Interp` is equal to `usedInPool`. *)
Lemma usedInPool_equiv: forall (pid : PID) (p : ProcessPool), usedInPool pid p = usedInPool_Interp pid p.
Proof.
  intros. unfold usedInPool, usedInPool_Interp, pids_member.
  rewrite allPIDsPool_equiv.
  destruct (gset_elem_of_dec _ _); reflexivity.
Qed.

(** `usedInEther_Interp` is equal to `usedInEther`. *)
Lemma usedInEther_equiv: forall (pid : PID) (eth : Ether), usedInEther pid eth = usedInEther_Interp pid eth.
Proof.
  intros. unfold usedInEther, usedInEther_Interp, pids_member.
  rewrite allPIDsEther_equiv.
  destruct (gset_elem_of_dec _ _); reflexivity.
Qed.

(** * Adding and removing signals *)

(** `etherAdd_Interp` is equal to `etherAdd`. *)
Lemma etherAdd_equiv: forall (source dest : PID) (m : Signal) (n : Ether),
  etherAdd source dest m n = etherAdd_Interp source dest m n.
Proof.
  reflexivity.
Qed.

(** `etherPop_Interp` is equal to `etherPop`. *)
Lemma etherPop_equiv: forall (source dest : PID) (n : Ether),
  etherPop source dest n = etherPop_Interp source dest n.
Proof.
  reflexivity.
Qed.
