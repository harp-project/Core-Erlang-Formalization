(**
  This file collects results which are meaningful, but currently not used in
  the development:
  - properties of untaken PIDs (`isUntaken`) under reductions, and the
    pre-compatibility (`preCompatibleNodes`) of nodes connected by
    reductions;
  - PID renaming (with a single renaming or a list of renamings) produces
    pre-compatible nodes (`preCompatibleNodes`) in both directions;
  - properties of the PID renaming lists of `BisimRenaming.v`
    (`PIDsRespectAction`, `does_not_respect`, `PIDsRespectNode`).
*)

From CoreErlang.Concurrent Require Export BisimRenaming.

Import ListNotations.

(** * Untaken PIDs and pre-compatibility *)

(** Untaken PIDs are not spawned. *)
Lemma no_spawn_unTaken :
  forall O n n' l, n -[l]ₙ->* n' with O ->
    forall ι, isUntaken ι n ->
      ι ∉ (PIDsOf spawnPIDOf l).
Proof.
  intros O n n' l H. induction H; intros; simpl.
  * set_solver.
  * intro Hin. inv H; simpl in *.
    - apply IHclosureNodeSem in Hin. assumption.
      destruct H1. split; simpl in *.
      + repeat processpool_destruct; congruence.
      + now apply isTargetedEther_etherAdd.
    - apply IHclosureNodeSem in Hin. assumption.
      destruct H1. split; simpl in *.
      + repeat processpool_destruct; congruence.
      + eapply isTargetedEther_etherPop in H2 as [H2 | H2]; try eassumption.
        subst. repeat processpool_destruct. congruence.
    - assert (isUntaken ι0 (ether, ι ↦ p' ∥ Π)). {
        destruct H1; split; auto.
        simpl in *. repeat processpool_destruct; congruence.
      }
      apply IHclosureNodeSem in H. apply H.
      destruct a; auto. destruct H3 as [? | [? | ?]]; congruence.
    - apply elem_of_cons in Hin as [|].
      + clear H7. subst. destruct H1. simpl in *.
        apply H5. by left.
      + clear H6. assert (isUntaken ι0 (ether, ι' ↦ inl ([], r, emptyBox, if link_flag then {[ι]} else ∅, false) ∥ ι ↦ p' ∥ Π)). {
          destruct H1; split; auto.
          simpl in *. repeat processpool_destruct; try congruence.
          exfalso. apply H5. by left.
        }
        apply IHclosureNodeSem in H6. now apply H6.
Qed.

(** A PID is untaken in a node with a composed pool iff it is untaken with
    both components. *)
Lemma isUntaken_comp :
  forall eth Π Π' ι, isUntaken ι (eth, Π ∪ Π') <->
    isUntaken ι (eth, Π) /\ isUntaken ι (eth, Π').
Proof.
  split.
  {
    intros. destruct H. unfold isUntaken. simpl in *.
    apply lookup_union_None in H. intuition.
  }
  {
    intros. destruct H, H, H0. simpl in *.
    split; auto.
    simpl. now apply lookup_union_None.
  }
Qed.

(** Reduction sequences preserve untaken observed PIDs. *)
Lemma reduction_produces_preCompatibleNodes :
  forall O n1 n2 l, n1 -[l]ₙ->* n2 with O ->
    preCompatibleNodes O n1 n2.
Proof.
  intros. induction H.
  * apply preCompatibleNodes_refl.
  * eapply preCompatibleNodes_trans. 2: eassumption.
    clear -H. inv H.
    - split; intros; destruct H1; simpl.
      + repeat processpool_destruct; try congruence.
      + now apply isTargetedEther_etherAdd.
    - split; intros; destruct H2; simpl.
      + repeat processpool_destruct; try congruence.
      + simpl in *.
        eapply isTargetedEther_etherPop in H0 as [|]; eauto.
        subst. by setoid_rewrite lookup_insert_eq in H2.
    - split; intros; destruct H2; simpl.
      + repeat processpool_destruct; try congruence.
      + assumption.
    - split; intros; destruct H6; simpl in *.
      + repeat processpool_destruct; try congruence.
      + assumption.
Qed.

(** If no signal is sent to observed PIDs during a reduction sequence, then
    the untaken observed PIDs at the end were untaken at the beginning as
    well. *)
Lemma reduction_produces_preCompatibleNodes_sym :
  forall O n1 n2 l, n1 -[l]ₙ->* n2 with O ->
    (forall ι, ι ∈ (PIDsOf sendPIDOf l) -> ι ∉ O) ->
    preCompatibleNodes O n2 n1.
Proof.
  intros. induction H.
  * apply preCompatibleNodes_refl.
  * eapply preCompatibleNodes_trans.
    1: {
      apply IHclosureNodeSem.
      intros. apply H0. unfold PIDsOf. simpl.
      apply elem_of_app. now right.
    }
    clear IHclosureNodeSem.
    inv H.
    - split; intros; destruct H3; simpl in *.
      + repeat processpool_destruct; try congruence.
      + eapply isTargetedEther_etherAdd_rev in H4.
        processpool_destruct.
        destruct (Nat.eq_dec ι' ι0). 2: assumption. subst.
        specialize (H0 ι0 ltac:(now left)).
        apply isTargetedEther_no_spawn with (ι := ι0) in H1 as P. 2: assumption.
        eapply no_spawn_included in P. 2: eassumption.
        simpl in P. destruct P as [P _].
        apply P in H3. congruence.
    - split; intros; destruct H4; simpl in *.
      + repeat processpool_destruct; try congruence.
      + eapply isTargetedEther_etherPop_rev in H2; eauto.
    - split; intros; destruct H4; simpl in *.
      + repeat processpool_destruct; try congruence.
      + assumption.
    - split; intros; destruct H8; simpl in *.
      + repeat processpool_destruct; try congruence.
      + assumption.
Qed.

(** * PID renaming and pre-compatibility *)

(** Renaming the unobserved PID `p` to the unobserved PID `p'` which is not
    used in the pool produces a node that is pre-compatible with the
    original one. *)
Lemma rename_preCompatible:
  forall O eth Π p p',
  ¬isUsedPool p' Π ->
  p' ∉ O ->
  p ∉ O ->
  preCompatibleNodes O (eth, Π)
    (renamePIDEther p p' eth, renamePIDPool p p' Π).
Proof.
  split; simpl.
  * apply lookup_kmap_None; auto. intros.
    destruct H3. unfold renamePIDPID_sym in H4. repeat case_match; eqb_to_eq; subst.
    - simpl in *. congruence.
    - rewrite lookup_fmap.
      assert (Π !! p' = None). {
        apply eq_None_ne_Some_2. intros. intro. apply H. left.
        intro. congruence.
      }
      now setoid_rewrite H4.
    - rewrite lookup_fmap. simpl in *. now setoid_rewrite H3.
  * destruct H3. simpl in *.
    assert (ι ≠ p'). {
      intro. subst. congruence.
    }
    assert (ι ≠ p). {
      intro. subst.
      congruence.
    }
    now apply isTargetedEther_rename_neq.
Qed.

(** The node produced by the renaming of `rename_preCompatible` and the
    original node are pre-compatible in both directions. *)
Corollary rename_preCompatible_sym :
  forall O eth Π p p',
  ¬isUsedPool p' Π ->
  p' ∉ O ->
  p ∉ O ->
  symClos (preCompatibleNodes O) (eth, Π)
    (renamePIDEther p p' eth, renamePIDPool p p' Π).
Proof.
  intros. split.
  * apply rename_preCompatible; auto.
  * split; simpl.
    - destruct H3. simpl in *. setoid_rewrite lookup_kmap_None in H3; auto.
      specialize (H3 ι). unfold renamePIDPID_sym in H3.
      repeat break_match_hyp; eqb_to_eq; subst.
      + simpl in *. congruence.
      + congruence.
      + rewrite lookup_fmap in H3. simpl in *.
        specialize (H3 eq_refl).
        destruct (Π !! ι) eqn:P; setoid_rewrite P in H3. simpl in H3. congruence.
        reflexivity.
    - destruct H3. simpl in *.
      assert (ι ≠ p'). {
        intro. subst. congruence.
      }
      assert (ι ≠ p). {
        intro. subst.
        congruence.
      }
      by apply isTargetedEther_rename_neq in H4.
Qed.

(** Renaming a node with a respecting list of PID renamings produces a node
    that is pre-compatible with the original one in both directions. *)
Corollary renameList_preCompatible_sym :
  forall O l eth Π,
  PIDsRespectNode O (eth, Π) l ->
  symClos (preCompatibleNodes O) (eth, Π)
    (renamePIDs renamePIDEther l eth, renamePIDs renamePIDPool l Π).
Proof.
  induction l; intros.
  cbn. split; apply preCompatibleNodes_refl.
  inv H. destruct a. destruct_hyps. simpl in *.
  split.
  {
    eapply preCompatibleNodes_trans.
    eapply rename_preCompatible with (p := p) (p' := p0). 1-3: assumption.
    apply IHl; try assumption.
  }
  {
    eapply preCompatibleNodes_trans.
    apply IHl; try assumption.
    eapply rename_preCompatible_sym with (p := p) (p' := p0). 1-3: assumption.
  }
Qed.

(** A variant of `renameList_preCompatible_sym`, where the renaming list is
    required to rename unobserved PIDs to distinct, unobserved PIDs that are
    neither targeted in the ether nor used in the pool of the original
    node. *)
Corollary renameList_preCompatible_sym_old :
  forall O l eth Π,
  Forall (fun '(from, to) => ¬ isTargetedEther to eth /\ ¬isUsedPool to Π /\ (to ∉ O) /\ (from ∉ O)) l ->
  NoDup (map snd l) ->
  symClos (preCompatibleNodes O) (eth, Π)
    (renamePIDs renamePIDEther l eth, renamePIDs renamePIDPool l Π).
Proof.
  induction l; intros.
  cbn. split; apply preCompatibleNodes_refl.
  inv H. destruct a. simpl.
  split.
  {
    destruct_hyps. inv H0.
    eapply preCompatibleNodes_trans.
    eapply rename_preCompatible with (p := p) (p' := p0). 1-3: assumption.
    apply IHl; try assumption.
    {
      clear -H H1 H4 H7 H8.
      induction H4. constructor.
      destruct x. inv H8. simpl in H7. destruct_hyps. constructor.
      * split_and!; try assumption.
        intro. apply isTargetedEther_rename_neq in H9. congruence. 2: set_solver.
        intro. subst. apply isTargetedEther_rename_old in H9. congruence.
        intro. apply isUsedPool_rename_neq in H9. congruence. 2: set_solver.
        intro. subst. apply isUsedPool_rename_old in H9. congruence.
      * apply IHForall; auto. (* set_solver. *)
    }
  }
  {
    destruct_hyps. inv H0.
    eapply preCompatibleNodes_trans.
    apply IHl; try assumption.
    1: {
      clear -H H1 H4 H7 H8.
      induction H4; constructor; auto.
      * destruct x.
        clear IHForall. simpl in *.
        destruct_and!. split_and!.
        - intro. apply isTargetedEther_rename_neq in H5. congruence. 2: set_solver.
          intro. subst. apply isTargetedEther_rename_old in H5. congruence.
        - intro. apply isUsedPool_rename_neq in H5. congruence. 2: set_solver.
          intro. subst. apply isUsedPool_rename_old in H5. congruence.
        - set_solver.
        - set_solver.
      * apply IHForall; auto. set_solver. now inv H8.
    }
    eapply rename_preCompatible_sym with (p := p) (p' := p0). 1-3: assumption.
  }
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
  induction l; intros; simpl in *. set_solver.
  destruct a.
  rewrite usedPIDsAct_rename in H5; simpl in *.
  repeat destruct decide.
  * assert (p0 ≠ from) by set_solver.
    destruct (decide (ι = p0)).
    - set_solver.
    - apply elem_of_union in H5 as [|]. 1: set_solver.
      rewrite difference_union_distr_l_L. apply elem_of_union_r.
      apply IHl with (to := to); auto. 1, 3-5: set_solver.
      + rewrite usedPIDsAct_rename. destruct decide; set_solver.
      + rewrite renamePID_swap_act. assumption.
        ** intro. subst. set_solver.
        ** lia.
        ** set_solver.
  * destruct (decide (ι = p0)).
    - set_solver.
    - apply elem_of_union in H5 as [|]. 1: set_solver.
      apply IHl with (to := to); auto. 1, 3-5: set_solver.
      + rewrite usedPIDsAct_rename. destruct decide; set_solver.
      + rewrite renamePID_swap_act. assumption.
        ** intro. subst. set_solver.
        ** intro. set_solver.
        ** set_solver.
  * assert (p0 ≠ from) by set_solver.
    destruct (decide (ι = p0)).
    - set_solver.
    - apply elem_of_union in H5 as [|]. 1: set_solver.
      rewrite difference_union_distr_l_L. apply elem_of_union_r.
      apply IHl with (to := to); auto. 1, 3-5: set_solver.
      + rewrite usedPIDsAct_rename. destruct decide; set_solver.
      + rewrite renamePID_swap_act. assumption.
        ** intro. subst. set_solver.
        ** lia.
        ** set_solver.
  * destruct (decide (ι = p0)).
    - set_solver.
    - apply elem_of_union in H5 as [|]. 1: set_solver.
      apply IHl with (to := to); auto. 1, 3-5: set_solver.
      + rewrite usedPIDsAct_rename. destruct decide; set_solver.
      + rewrite renamePID_swap_act. assumption.
        ** intro. subst. set_solver.
        ** intro. set_solver.
        ** set_solver.
  * assert (to = p0) by set_solver. subst. set_solver.
  * assert (to ≠ p0) by set_solver.
    apply IHl with (to := to); auto. 1, 3-5: set_solver.
    + rewrite usedPIDsAct_rename. destruct decide; set_solver.
    + rewrite renamePID_swap_act. assumption.
      ** intro. subst. set_solver.
      ** intro. set_solver.
      ** set_solver.
  * assert (to = p0) by set_solver. subst. set_solver.
  * assert (to ≠ p0) by set_solver.
    apply IHl with (to := to); auto. 1, 3-5: set_solver.
    + rewrite usedPIDsAct_rename. destruct decide; set_solver.
    + rewrite renamePID_swap_act. assumption.
      ** intro. subst. set_solver.
      ** intro. set_solver.
      ** set_solver.
Qed.
