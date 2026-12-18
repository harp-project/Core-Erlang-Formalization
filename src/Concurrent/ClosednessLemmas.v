(**
  This file defines the closedness (the absence of free variables) of the
  components of the concurrent semantics: signals, actions, mailboxes,
  processes, process pools, ethers, and nodes. It proves that the
  process-local and the inter-process steps preserve closedness
  (`process_local_step_closed`, `step_node_closed`).
*)

From CoreErlang.Concurrent Require Export NodeSemanticsLemmas.

(** Signals are closed, if the values in them are closed. *)
Definition SIGCLOSED s :=
match s with
 | SMessage e => VALCLOSED e
 | SExit r b => VALCLOSED r
 | SLink => True
 | SUnlink => True
end.

(** PID renaming does not change the closedness of signals. *)
Lemma SIGCLOSED_rename :
  forall s p p', SIGCLOSED s <-> SIGCLOSED (renamePIDSignal p p' s).
Proof.
  intros. destruct s; simpl; auto.
  all: split; intro; try by apply renamePID_preserves_scope.
  1-2: by apply renamePID_implies_scope in H.
Qed.

(** Actions are closed, if the signals and values in them are closed. *)
Definition ACTIONCLOSED (a : Action) :=
  match a with
  | ASend _ _ s => SIGCLOSED s
  | AArrive _ _ s => SIGCLOSED s
  | ASpawn _ vl1 vl2 _ => VALCLOSED vl1 /\ VALCLOSED vl2
  | _ => True
  end.

(** Mailboxes are closed, if all messages in them are closed. *)
Definition MBCLOSED (mb : Mailbox) :=
  match mb with
  | (mb1, mb2) => Forall (fun v1 => VALCLOSED v1) mb1 /\ Forall (fun v2 => VALCLOSED v2) mb2
  end.

(** Live processes are closed, if their frame stack, redex, and mailbox are
    closed. Dead processes are closed, if the exit reasons they send to their
    links are closed. *)
Definition PROCCLOSED (p : Process) :=
  match p with
  | inl (fs, r, mb, links, flag) => FSCLOSED fs /\ REDCLOSED r /\ MBCLOSED mb
  | inr (links) => Forall (fun '(_, v) => VALCLOSED v) (map_to_list links)
  end.

(** Process pools are closed, if all of their processes are closed. *)
Definition POOLCLOSED (pp : ProcessPool) :=
  Forall (fun '(_, pr) => PROCCLOSED pr) (map_to_list pp).

(** Ethers are closed, if all signals in transit are closed. *)
Definition ETHERCLOSED (eth : Ether) :=
  Forall (fun '(_, sl) => Forall (fun s => SIGCLOSED s) sl) (map_to_list eth).

(** Nodes are closed, if their process pool and ether are closed. *)
Definition NODECLOSED (n : Node) :=
  match n with
  | (eth, pp) => POOLCLOSED pp /\ ETHERCLOSED eth
  end.

(** `Forall` over the bindings of a finite map, ignoring the keys, is
    `map_Forall`. *)
Lemma Forall_map_to_list_snd {K A : Type} `{Countable K} (P : A -> Prop) (m : gmap K A) :
  Forall (fun '(_, x) => P x) (map_to_list m) <-> map_Forall (fun _ x => P x) m.
Proof. rewrite map_Forall_to_list. apply Forall_iff. by intros []. Qed.

(** Process pools are closed, if all processes in them are closed. *)
Lemma POOLCLOSED_lookup : forall Π,
  POOLCLOSED Π <-> forall ι p, Π !! ι = Some p -> PROCCLOSED p.
Proof. intros. apply (Forall_map_to_list_snd PROCCLOSED). Qed.

(** Inserting a closed process into a closed pool gives a closed pool. *)
Lemma POOLCLOSED_insert : forall ι p Π,
  POOLCLOSED Π -> PROCCLOSED p -> POOLCLOSED (ι ↦ p ∥ Π).
Proof.
  intros * HΠ Hp. apply POOLCLOSED_lookup. intros k q.
  rewrite lookup_insert_pool. case_decide; [by intros [= <-]|]. by apply POOLCLOSED_lookup.
Qed.

(** Ethers are closed, if all signal lists in them are closed. *)
Lemma ETHERCLOSED_lookup : forall eth,
  ETHERCLOSED eth <-> forall k sl, eth !! k = Some sl -> Forall (fun s => SIGCLOSED s) sl.
Proof. intros. apply (Forall_map_to_list_snd (Forall (fun s => SIGCLOSED s))). Qed.

(** Adding a closed signal to a closed ether gives a closed ether. *)
Lemma etherAdd_closed : forall ιs ιd s eth,
  ETHERCLOSED eth -> SIGCLOSED s -> ETHERCLOSED (etherAdd ιs ιd s eth).
Proof.
  intros * Heth Hs. rewrite ETHERCLOSED_lookup in *. intros k sl.
  rewrite lookup_etherAdd. case_decide; [|apply Heth]. intros [= <-].
  apply Forall_app. split; [|by constructor].
  destruct (eth !! k) eqn:Hk; [by eapply Heth|constructor].
Qed.

(** The signal removed from a closed ether, and the remaining ether are
    closed. *)
Lemma etherPop_closed : forall ιs ιd eth s eth',
  etherPop ιs ιd eth = Some (s, eth') -> ETHERCLOSED eth -> SIGCLOSED s /\ ETHERCLOSED eth'.
Proof.
  intros * (l & Hl & ->)%etherPop_Some Heth. rewrite ETHERCLOSED_lookup in *.
  pose proof (Heth _ _ Hl) as [Hs Hl']%Forall_cons. split; [done|].
  intros k sl. rewrite lookup_insert_ether. case_decide; [by intros [= <-]|]. apply Heth.
Qed.

(** The links of a process terminated with a closed exit reason are closed. *)
Lemma gset_to_gmap_closed : forall v (s : gset PID),
  VALCLOSED v -> Forall (fun '(_, v) => VALCLOSED v) (map_to_list (gset_to_gmap v s)).
Proof.
  intros v s Hv. apply (Forall_map_to_list_snd (fun v => VALCLOSED v)).
  by intros ? ? [_ <-]%lookup_gset_to_gmap_Some.
Qed.

(** The mailbox operations preserve closedness. *)
Lemma mailboxPush_closed : forall mb v,
  MBCLOSED mb -> VALCLOSED v -> MBCLOSED (mailboxPush mb v).
Proof. intros [mb1 mb2] v [H1 H2] Hv. split; [done|]. apply Forall_app. by split; [|constructor]. Qed.

Lemma peekMessage_closed : forall mb v,
  peekMessage mb = Some v -> MBCLOSED mb -> VALCLOSED v.
Proof. intros [mb1 [|v' mb2]] v H [_ H2]; inv H. by inv H2. Qed.

Lemma recvNext_closed : forall mb mb',
  recvNext mb = Some mb' -> MBCLOSED mb -> MBCLOSED mb'.
Proof.
  intros [mb1 [|v mb2]] mb' H [H1 H2]; inv H. inv H2.
  split; [|done]. apply Forall_app. by split; [|constructor].
Qed.

Lemma removeMessage_closed : forall mb mb',
  removeMessage mb = Some mb' -> MBCLOSED mb -> MBCLOSED mb'.
Proof.
  intros [mb1 [|v mb2]] mb' H [H1 H2]; inv H. inv H2.
  split; [done|]. by apply Forall_app.
Qed.

(** Process-local steps preserve closedness, if the action is closed. *)
Theorem process_local_step_closed: forall p p' a,
  p -⌈ a ⌉-> p' -> PROCCLOSED p -> ACTIONCLOSED a -> PROCCLOSED p'.
Proof.
  intros p p' a D Hcl Hacl.
  inv D; simpl in Hcl, Hacl; try destruct Hcl as (Hfs & Hr & Hmb); cbn [PROCCLOSED];
    try refine (conj _ (conj _ _)); try done.
  all: try by apply (step_closedness _ _ _ _ H Hfs Hr).
  all: try by inv Hfs.
  all: try by eapply recvNext_closed.
  all: try by eapply removeMessage_closed.
  (* the timeouts move the scanned messages back to the unscanned part *)
  all: try (destruct Hmb as [Hscanned Hremaining]; split; [constructor|by apply Forall_app]).
  all: try by apply gset_to_gmap_closed.
  all: try (apply mailboxPush_closed; [done|by scope_solver]).
  all: try by scope_solver.
  * apply gset_to_gmap_closed. destruct_or! H; destruct_and! H; subst; by scope_solver.
  * apply (Forall_map_to_list_snd (fun v => VALCLOSED v)), map_Forall_delete.
    by apply (Forall_map_to_list_snd (fun v => VALCLOSED v)).
  * pose proof (peekMessage_closed _ _ H Hmb). by scope_solver.
  * inv Hr. decompose_Forall_hyps. by scope_solver.
  * destruct flag; by scope_solver.
  * inv Hr. decompose_Forall_hyps. by scope_solver.
  * apply gset_to_gmap_closed. destruct exc as [[[] ?] ?]; inv Hr; by scope_solver.
Qed.

(** The actions of the steps of closed nodes are closed. *)
Lemma step_action_closed: forall n n' pid a O,
  n -[ a | pid ]ₙ-> n' with O -> NODECLOSED n -> ACTIONCLOSED a.
Proof.
  intros [eth Π] [eth' Π'] ι a O
    (p & p' & Hp & Hstep & _ & Heths & _)%step_lookup [HΠ Heth].
  pose proof (proj1 (POOLCLOSED_lookup Π) HΠ _ _ Hp) as Hpcl. clear -Hstep Heths Heth Hpcl.
  inv Hstep; simpl in *; try done.
  all: try exact (proj1 (etherPop_closed _ _ _ _ _ Heths Heth)).
  all: try by apply (Forall_map_to_list_snd (fun v => VALCLOSED v)) in Hpcl; eapply Hpcl.
  all: destruct Hpcl as (Hfs & Hr & _); inv Hr; inv Hfs as [|? ? Hf]; inv Hf.
  all: by decompose_Forall_hyps.
Qed.

(** Steps of closed nodes result in closed nodes. *)
Theorem step_node_closed: forall n n' pid a O,
  n -[ a | pid ]ₙ-> n' with O -> NODECLOSED n -> NODECLOSED n'.
Proof.
  intros [eth Π] [eth' Π'] ι a O D Hcl.
  pose proof (step_action_closed _ _ _ _ _ D Hcl) as Hacl. destruct Hcl as [HΠ Heth].
  apply step_lookup in D as (p & p' & Hp & Hstep & _ & Heths & Hspawn).
  pose proof (process_local_step_closed _ _ _ Hstep
    (proj1 (POOLCLOSED_lookup Π) HΠ _ _ Hp) Hacl) as Hp'.
  split.
  * destruct a as [| | | ι' v1 v2 link | |]; cbn [spawnPIDOf spawnedProc] in Hspawn; subst;
      try by apply POOLCLOSED_insert.
    destruct Hspawn as (_ & _ & _ & p0 & Hp0 & ->). destruct Hacl as [Hv1 Hv2].
    destruct (mk_list v2) eqn:Hl; [|done].
    destruct (create_result (IApp v1) l) as [[r eff]|] eqn:Hr; inv Hp0.
    apply POOLCLOSED_insert; [by apply POOLCLOSED_insert|].
    split_and!; [constructor| |by split].
    apply (create_result_closed l (IApp v1) r eff); [by eapply mk_list_closed|by constructor|done].
  * destruct a; simpl in Heths; subst; try done.
    - by apply etherAdd_closed.
    - by eapply etherPop_closed.
Qed.
