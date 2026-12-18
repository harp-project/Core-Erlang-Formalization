(**
  This file collects results which are meaningful, but currently not used in
  the development:
  - properties of untaken PIDs (`isUntaken`) under reductions (the
    pre-compatibility of nodes connected by reductions is
    `compatibility_of_reductions(_rev)` in `NodeSemanticsLemmas.v`);
  - PID renaming (with a single renaming or a list of renamings) produces
    pre-compatible nodes (`preCompatibleNodes`) in both directions;
  - properties of the PID renaming lists of `BisimRenaming.v`
    (`PIDsRespectAction`, `does_not_respect`, `PIDsRespectNode`).
*)

From CoreErlang.Concurrent Require Export BisimRenaming.

Import ListNotations.

(** * Untaken PIDs *)

(** Untaken PIDs are not spawned. *)
Lemma no_spawn_untaken :
  forall O n n' l, n -[l]ₙ->* n' with O ->
    forall ι, isUntaken ι n ->
      ι ∉ (PIDsOf spawnPIDOf l).
Proof.
  intros * H ι [_ Hι]. by eapply isTargetedEther_no_spawn.
Qed.

(** A PID is untaken in a node with a composed pool iff it is untaken with
    both components. *)
Lemma isUntaken_comp :
  forall eth Π Π' ι, isUntaken ι (eth, Π ∪ Π') <->
    isUntaken ι (eth, Π) /\ isUntaken ι (eth, Π').
Proof.
  intros. unfold isUntaken. simpl. setoid_rewrite lookup_union_None. tauto.
Qed.

(** * PID renaming and pre-compatibility *)

(** Renaming does not change whether other PIDs are untaken. *)
Lemma isUntaken_renamePID :
  forall ι p p' eth Π, ι <> p -> ι <> p' ->
    isUntaken ι (renamePIDEther p p' eth, renamePIDPool p p' Π) <-> isUntaken ι (eth, Π).
Proof.
  intros * Hp Hp'. unfold isUntaken. simpl.
  by rewrite lookup_renamePIDPool, renamePIDPID_sym_other, fmap_None,
    <- isTargetedEther_rename_neq.
Qed.

(** Renaming the unobserved PID `p` to the unobserved PID `p'` produces a
    node that is pre-compatible with the original one. *)
Lemma rename_preCompatible:
  forall O eth Π p p',
  p' ∉ O ->
  p ∉ O ->
  preCompatibleNodes O (eth, Π)
    (renamePIDEther p p' eth, renamePIDPool p p' Π).
Proof.
  intros * Hp' Hp ι Hι. rewrite isUntaken_renamePID by set_solver. auto.
Qed.

(** The node produced by the renaming of `rename_preCompatible` and the
    original node are pre-compatible in both directions. *)
Corollary rename_preCompatible_sym :
  forall O eth Π p p',
  p' ∉ O ->
  p ∉ O ->
  symClos (preCompatibleNodes O) (eth, Π)
    (renamePIDEther p p' eth, renamePIDPool p p' Π).
Proof.
  intros * Hp' Hp. split; intros ι Hι; rewrite isUntaken_renamePID by set_solver; auto.
Qed.

(** Renaming a node with a list of PID renamings which neither rename
    observed PIDs nor rename to observed PIDs produces a node that is
    pre-compatible with the original one in both directions. *)
Lemma renamePIDs_preCompatible_sym :
  forall O l eth Π,
  Forall (fun '(from, to) => (from ∉ O) /\ (to ∉ O)) l ->
  symClos (preCompatibleNodes O) (eth, Π)
    (renamePIDs renamePIDEther l eth, renamePIDs renamePIDPool l Π).
Proof.
  intros O l. induction l as [|[from to] l IH]; intros eth Π Hl.
  * split; apply preCompatibleNodes_refl.
  * inversion Hl as [|? ? Hft Hl']; subst. destruct Hft as [Hfrom Hto].
    destruct (IH (renamePIDEther from to eth) (renamePIDPool from to Π) Hl') as [IH1 IH2].
    split.
    - eapply (preCompatibleNodes_trans _ _ (renamePIDEther from to eth, renamePIDPool from to Π));
        [|exact IH1].
      intros ι Hι. rewrite isUntaken_renamePID by set_solver. auto.
    - eapply (preCompatibleNodes_trans _ _ (renamePIDEther from to eth, renamePIDPool from to Π));
        [exact IH2|].
      intros ι Hι. rewrite isUntaken_renamePID by set_solver. auto.
Qed.

(** Renaming a node with a respecting list of PID renamings produces a node
    that is pre-compatible with the original one in both directions. *)
Corollary renameList_preCompatible_sym :
  forall O l eth Π,
  PIDsRespectNode O (eth, Π) l ->
  symClos (preCompatibleNodes O) (eth, Π)
    (renamePIDs renamePIDEther l eth, renamePIDs renamePIDPool l Π).
Proof.
  intros * Hn. apply renamePIDs_preCompatible_sym.
  revert eth Π Hn. induction l as [|[from to] l IH]; intros eth Π Hn; [done|].
  destruct Hn as [(Hfrom & Hto & _) Hn]. constructor; [done | exact (IH _ _ Hn)].
Qed.

(** * Properties of PID renaming lists *)

(** An action is respected by a PID renaming list, if every suffix of the
    list is respected by the action renamed with the corresponding prefix. *)
Lemma PIDsRespectAction_take_drop :
  forall l a,
    (forall n, PIDsRespectAction (renamePIDs renamePIDAct (take n l) a) (drop n l)) ->
    PIDsRespectAction a l.
Proof.
  induction l; intros. constructor.
  split. destruct a.
  * apply (H 0).
  * destruct a. simpl. apply IHl. intros. apply (H (S n)).
Qed.

(** The PIDs collected by `does_not_respect` are targets of the PID renaming
    list. *)
Lemma does_not_respect_elem_of :
  forall l from a, from ∈ does_not_respect l a ->
    from ∈ map snd l.
Proof.
  induction l; intros. inv H.
  simpl in *. destruct a. case_match.
  * apply elem_of_union in H as [|].
    - set_solver.
    - simpl. apply IHl in H. set_solver.
  * apply IHl in H. set_solver.
Qed.

(** The targets of a PID renaming list respecting a node are not
    observed. *)
Lemma PIDsRespectNode_elem_of_O :
  forall l O n from,
    PIDsRespectNode O n l ->
    from ∈ map snd l ->
    from ∉ O.
Proof.
  induction l; intros.
  * set_solver.
  * simpl in *. destruct a. inv H; simpl in *; destruct_hyps.
    apply elem_of_cons in H0 as [|].
    - subst. assumption.
    - eapply IHl in H2; eassumption.
Qed.

(** Renaming `from` to a fresh PID `to` (which appears neither in the action
    nor in the PID renaming list) in an action does not add new elements to
    the PIDs collected by `does_not_respect`, and removes `from` from
    them. *)
Lemma fresh_PID_increases_respect :
  forall l a from to ι,
    to ∉ map snd l ->
    to ∉ usedPIDsAct a ->
    from ∉ map fst l ->
    from ∉ map snd l ->
    to ∉ map fst l ->
    from ≠ to ->
    ι ∈ does_not_respect l (renamePIDAct from to a) ->
    ι ∈ does_not_respect l a ∖ {[from]}.
Proof.
  induction l as [|[f t] l IH]; intros a from to ι Hto Hto' Hfrom Hfrom' Hto'' Hne Hι;
    simpl in *; [set_solver|].
  assert (ι ∈ does_not_respect l (renamePIDAct f t (renamePIDAct from to a)) ->
    ι ∈ does_not_respect l (renamePIDAct f t a) ∖ {[from]}) as IH'.
  { rewrite renamePID_swap_act by set_solver. apply IH; [set_solver | | set_solver..].
    rewrite usedPIDsAct_rename. clear Hι. case_decide; set_solver. }
  clear IH. rewrite usedPIDsAct_rename in Hι.
  destruct (decide (ι ∈ does_not_respect l (renamePIDAct f t (renamePIDAct from to a)))) as [HS|HS].
  * apply IH' in HS. clear IH' Hι. case_decide; set_solver.
  * clear IH'. revert Hι. repeat case_decide; set_solver.
Qed.
