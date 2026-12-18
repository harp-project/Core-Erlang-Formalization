(**
  This file proves that certain reductions and modifications of nodes result
  in bisimilar nodes:
  - τ and `self` steps, and their sequences (`silent_steps_bisim`);
  - adding a terminated process without links (`terminated_process_bisim`);
  - updating the signals in transit between dead processes
    (`ether_update_terminated`);
  - adding an empty list of signals to the ether
    (`ether_empty_update_bisim`);
  - adding a finished process, which is not targeted by signals
    (`almost_terminated_bisim`).
  The last four theorems are proved without `cofix`, as instances of
  bisimulation up to fresh renaming (`bisim_up_to_renaming(_opt)`): it
  suffices to give a relation of nodes (`DeadExt`, `EthUpd`, `EthEmpty`,
  `AlmostExt`), and check that single steps and the barbs are preserved by
  it.
*)

From CoreErlang.Concurrent Require Export BisimUpToRenaming.

Import ListNotations.
Import Notations.

(** A step of a node does not associate observed PIDs with processes. *)
Theorem difference_O :
  forall O n n' a ι,
    dom n.2 ## O ->
    n -[a | ι]ₙ-> n' with O ->
    dom n'.2 ## O.
Proof.
  intros. inv H0; simpl in *; setoid_rewrite dom_insert_L; setoid_rewrite dom_insert_L in H.
  1-3: set_solver.
  setoid_rewrite dom_insert_L. set_solver.
Qed.

(** * Silent steps *)

(** If the process `ι` can take a τ or `self` step `s`, and also a step `a`,
    then either `a = s` (and the results are equal), or `a` is a signal
    arrival, and the two steps can be joined (if the arrival terminates the
    process, then the joining `s` step is not needed). *)
Lemma silent_det :
  forall O n n' n'' ι s a, s = τ \/ s = ASelf ι ->
    n -[s | ι]ₙ-> n' with O -> n -[a | ι]ₙ-> n'' with O ->
    (a = s /\ n'' = n') \/
    (exists t ι', a = AArrive ι' ι t /\
      exists n''', n' -[AArrive ι' ι t | ι]ₙ-> n''' with O /\
        (n'' -[s | ι]ₙ-> n''' with O \/ n'' = n''')).
Proof.
  intros O [eth Π] [eth1 Π1] [eth2 Π2] ι s a Hs H1 H2.
  apply step_lookup in H1 as (p & p1 & Hp & H1 & _ & He1 & HΠ1),
    H2 as (p' & p2 & Hp' & H2 & Hι & He2 & HΠ2).
  assert (eth1 = eth /\ Π1 = ι ↦ p1 ∥ Π /\ isChainable s /\ spawnPIDOf s = None)
    as (-> & -> & Hch & Hsp) by (destruct Hs as [-> | ->]; simpl in *; by subst).
  simplify_eq. destruct p as [p|]; [|by destruct Hs as [-> | ->]; inv H1].
  assert ((exists ιs t, a = AArrive ιs ι t) \/ forall ιs ιd t, a <> AArrive ιs ιd t)
    as [(ιs & t & ->) | Ha].
  { destruct a; try (right; congruence). simpl in Hι. subst. eauto. }
  * simpl in He2, HΠ2. subst Π2. right. exists t, ιs. split; [done|].
    destruct (arrive_later_local _ _ _ _ _ _ _ H1 H2 Hch ltac:(by rewrite Hsp))
      as (p3 & H3 & Hcase).
    exists (eth2, ι ↦ p3 ∥ Π). split.
    - apply step_lookup. exists p1, p3.
      by rewrite lookup_insert_pool, decide_True, insert_pool_insert.
    - destruct Hcase as [H4 | (links & reas & b & -> & -> & ->)].
      + left. apply step_lookup. exists p2, p3.
        rewrite lookup_insert_pool, decide_True, insert_pool_insert by done.
        by destruct Hs as [-> | ->].
      + right. by destruct Hs as [-> | ->].
  * pose proof (living_step_det _ _ _ _ _ H1 H2 ltac:(by destruct Hs as [-> | ->]) Ha) as Hdet.
    left. destruct Hs as [-> | ->]; destruct a; simpl in *; destruct_and?; subst; try congruence.
    all: split; [done|]; by rewrite (process_local_determinism _ _ _ H2 _ H1).
Qed.

(** A τ or `self` step results in a bisimilar node (the result is even
    expanded by the original node). *)
Theorem silent_step_bisim :
  forall O (n n' : Node) s ι, s = τ \/ s = ASelf ι ->
    n -[s | ι]ₙ-> n' with O ->
    n ~ᵇ n' observing O.
Proof.
  intros O n n' s ι Hs H. apply barbedExpansion_implies_bisim.
  assert (forall a, compatiblePIDOf s a) as Hcomp by (by destruct Hs as [-> | ->]).
  assert (forall A C, A -[s | ι]ₙ-> C with O -> A.1 = C.1) as Heth. {
    intros [] [] HAC. apply step_lookup in HAC as (_ & _ & _ & _ & _ & He & _).
    by destruct Hs as [-> | ->].
  }
  revert n n' H. cofix IH. intros A C HAC.
  constructor.
  * intros B a ι0 HAB. destruct (decide (ι = ι0)) as [<- | Hne].
    - destruct (silent_det _ _ _ _ _ _ _ Hs HAC HAB)
        as [[-> ->] | (t & ιs & -> & D & HCD & [HBD | <-])].
      + exists C, []. split_and!; [slia | constructor | apply barbedExpansion_refl].
      + exists D, [(AArrive ιs ι t, ι)].
        split_and!; [slia | by eapply n_trans, n_refl | by apply IH].
      + exists B, [(AArrive ιs ι t, ι)].
        split_and!; [slia | by eapply n_trans, n_refl | apply barbedExpansion_refl].
    - destruct (confluence _ _ _ _ _ HAC _ _ _ (Hcomp a) HAB Hne) as (D & HCD & HBD).
      exists D, [(a, ι0)]. split_and!; [slia | by eapply n_trans, n_refl | by eapply IH].
  * intros source dest _. exists source. rewrite (Heth _ _ HAC). apply Signal_list_eq_refl.
  * intros C' a ι0 HCC'. exists C', [(s, ι); (a, ι0)].
    split_and!; [slia | by eapply n_trans, n_trans, n_refl | apply barbedExpansion_refl].
  * intros source dest _. exists source, [], A. split; [constructor|].
    rewrite (Heth _ _ HAC). apply Signal_list_eq_refl.
Qed.

(** A τ step results in a bisimilar node. *)
Corollary normalisation_τ_bisim :
  forall O (n n' : Node) ι,
    n -[τ | ι]ₙ-> n' with O ->
    n ~ᵇ n' observing O.
Proof.
  intros * H. eapply silent_step_bisim; [by left | exact H].
Qed.

(** A `self` step results in a bisimilar node. *)
Corollary normalisation_self_bisim :
  forall O (n n' : Node) ι,
    n -[ASelf ι | ι]ₙ-> n' with O ->
    n ~ᵇ n' observing O.
Proof.
  intros * H. eapply silent_step_bisim; [by right | exact H].
Qed.

(** A sequence of τ and `self` steps results in a bisimilar node. *)
Theorem silent_steps_bisim :
  forall l O (n n' : Node),
    Forall (fun x => x.1 = τ \/ exists ι, x.1 = ASelf ι) l ->
    n -[l]ₙ->* n' with O ->
    n ~ᵇ n' observing O.
Proof.
  intros l O n n' Hl H. revert Hl.
  induction H as [|n n1 n2 l a ι Hstep _ IH]; intros Hl; [apply barbedBisim_refl|].
  inversion Hl as [|? ? Ha Hl']; subst.
  eapply barbedBisim_trans; [|by apply IH].
  destruct Ha as [Ha | [ι' Ha]]; simpl in Ha; subst.
  * by eapply normalisation_τ_bisim.
  * assert (ι' = ι) as ->. {
      destruct n, n1. by apply step_lookup in Hstep as (_ & _ & _ & _ & Hι & _).
    }
    by eapply normalisation_self_bisim.
Qed.

(** A sequence of τ steps results in a bisimilar node. *)
Corollary normalisation_τ_many_bisim :
  forall l O (n n' : Node),
    Forall (fun x => x.1 = τ) l ->
    n -[l]ₙ->* n' with O ->
    n ~ᵇ n' observing O.
Proof.
  intros * Hl H. eapply silent_steps_bisim; [|exact H].
  eapply Forall_impl; [|exact Hl]. intros x Hx. by left.
Qed.

(** * Terminated processes *)

(** Terminated processes without links cannot take steps. *)
Lemma no_step_dead_empty :
  forall a p', ¬ (inr ∅ -⌈a⌉-> p').
Proof.
  intros a p' H. inv H.
Qed.

(** A step of a node can also be taken after adding a process to the pool at
    a PID `ι` without a process, if the spawned PID (if any) is fresh in the
    extended pool. *)
Lemma pool_ext_step :
  forall O eth Π eth' Π' a ι0 ι q,
    Π !! ι = None ->
    (eth, Π) -[a | ι0]ₙ-> (eth', Π') with O ->
    (forall p, spawnPIDOf a = Some p -> ¬isUsedPool p (ι ↦ q ∥ Π) /\ ¬appearsEther p eth) ->
    (eth, ι ↦ q ∥ Π) -[a | ι0]ₙ-> (eth', ι ↦ q ∥ Π') with O /\ Π' !! ι = None.
Proof.
  intros O eth Π eth' Π' a ι0 ι q Hι D Hfresh.
  apply step_lookup in D as (p & p' & Hp & Hpp' & Ha & He & HΠ').
  assert (ι0 ≠ ι) as Hneq by (intros ->; congruence).
  rewrite step_lookup. setoid_rewrite lookup_insert_pool. rewrite decide_False by done.
  destruct (spawnPIDOf a) as [ι'|] eqn:Hsp.
  * destruct HΠ' as (HO & _ & _ & p0 & Hp0 & ->).
    destruct (Hfresh ι' eq_refl) as [Hu Hae].
    assert (ι' ≠ ι) as Hι'. { intros ->. apply Hu, isUsedPool_insert. by right; left. }
    split.
    - exists p, p'. split_and!; try done. exists p0. split; [done|].
      by rewrite (insert_pool_comm ι ι'), (insert_pool_comm ι ι0).
    - rewrite !lookup_insert_pool, !decide_False by done. done.
  * subst Π'. split.
    - exists p, p'. split_and!; try done. by rewrite insert_pool_comm.
    - rewrite lookup_insert_pool, decide_False by done. done.
Qed.

(** The converse of `pool_ext_step`: a step of a process other than `ι` in
    the extended pool can also be taken in the original pool, if the spawned
    PID (if any) is fresh in the original node. *)
Lemma pool_ext_step_rev :
  forall O eth Π B' a ι0 ι q, ι0 ≠ ι -> Π !! ι = None ->
    (eth, ι ↦ q ∥ Π) -[a | ι0]ₙ-> B' with O ->
    (forall p, spawnPIDOf a = Some p -> ¬isUsedPool p Π /\ ¬appearsEther p eth) ->
    exists A', (eth, Π) -[a | ι0]ₙ-> A' with O /\
      A'.2 !! ι = None /\ B' = (A'.1, ι ↦ q ∥ A'.2).
Proof.
  intros O eth Π [eth' Π'] a ι0 ι q Hneq Hι D Hfresh.
  apply step_lookup in D as (p & p' & Hp & Hpp' & Ha & He & HΠ').
  rewrite lookup_insert_pool, decide_False in Hp by done.
  destruct (spawnPIDOf a) as [ι'|] eqn:Hsp.
  * destruct HΠ' as (HO & Hu & _ & p0 & Hp0 & ->).
    destruct (Hfresh ι' eq_refl) as [Hu' Hae].
    assert (ι' ≠ ι) as Hι'. { intros ->. apply Hu, isUsedPool_insert. by right; left. }
    exists (eth', ι' ↦ p0 ∥ ι0 ↦ p' ∥ Π). split_and!.
    - apply step_lookup. exists p, p'. rewrite Hsp. split_and!; try done. eauto.
    - simpl. by rewrite !lookup_insert_pool, !decide_False.
    - simpl. by rewrite (insert_pool_comm ι ι'), (insert_pool_comm ι ι0).
  * subst Π'. exists (eth', ι0 ↦ p' ∥ Π). split_and!.
    - apply step_lookup. exists p, p'. by rewrite Hsp.
    - simpl. by rewrite lookup_insert_pool, decide_False.
    - simpl. by rewrite insert_pool_comm.
Qed.

(** `B` is `A` extended with a terminated process without links at `ι`. *)
Definition DeadExt (ι : PID) (A B : Node) : Prop :=
  A.2 !! ι = None /\ B = (A.1, ι ↦ inr ∅ ∥ A.2).

(** Steps of a node are matched by the node extended with a terminated
    process without links. *)
Lemma DeadExt_StepSim :
  forall O ι, StepSim O (DeadExt ι).
Proof.
  intros O ι [eth Π] B [eth' Π'] a ι0 [Hι ->] D Hfresh.
  destruct (pool_ext_step _ _ _ _ _ _ _ _ _ Hι D Hfresh) as [D' HΠ'].
  by eexists; split; [exact D'|].
Qed.

(** Steps of a node extended with a terminated process without links are
    matched by the original node. *)
Lemma DeadExt_StepSim_rev :
  forall O ι, StepSim O (fun B A => DeadExt ι A B).
Proof.
  intros O ι B [eth Π] B' a ι0 [Hι ->] D Hfresh.
  destruct (decide (ι0 = ι)) as [-> | Hneq].
  * destruct B' as [eth' Π']. apply step_lookup in D as (p & p' & Hp & Hpp' & _).
    rewrite lookup_insert_pool, decide_True in Hp by done. simplify_eq.
    by apply no_step_dead_empty in Hpp'.
  * destruct (pool_ext_step_rev _ _ _ _ _ _ _ _ Hneq Hι D Hfresh) as (A' & D' & HA' & ->).
    by exists A'.
Qed.

(** `DeadExt` preserves the signals in transit. *)
Lemma DeadExt_BarbSim :
  forall O ι, BarbSim O (DeadExt ι).
Proof.
  intros O ι A B [_ ->] s d _. exists s. apply Signal_list_eq_refl.
Qed.

(** `DeadExt` preserves the signals in transit (in the other direction). *)
Lemma DeadExt_BarbSim_rev :
  forall O ι, BarbSim O (fun B A => DeadExt ι A B).
Proof.
  intros O ι B A [_ ->] s d _. exists s. apply Signal_list_eq_refl.
Qed.

(** Adding a terminated process without links to the pool with an unobserved
    PID not associated with a process results in a bisimilar node. The
    hypothesis `ι ∉ O` is not used in the proof. *)
Theorem terminated_process_bisim :
  forall O A ι,
    (ι ∉ O) ->
    (ι ∉ dom A.2) ->
    A ~ᵇ (A.1, ι ↦ inr ∅ ∥ A.2) observing O.
Proof.
  intros O A ι _ Hdom.
  apply (bisim_up_to_renaming O (DeadExt ι)).
  1: apply DeadExt_StepSim.
  1: apply DeadExt_StepSim_rev.
  1: apply DeadExt_BarbSim.
  1: apply DeadExt_BarbSim_rev.
  split. 2: reflexivity.
  by apply not_elem_of_dom.
Qed.

(** * Updating the ether between dead processes *)

(** `optional_send a ιs ιd` is the singleton list of the signal sent by `a`,
    if `a` sends from `ιs` to `ιd`; otherwise, it is the empty list. *)
Definition optional_send (a : Action) (ιs ιd : PID) : list Signal :=
match a with
| ASend from to t => match (decide ((ιs, ιd) = (from, to))) with
                     | left _  => [t]
                     | right _ => []
                     end
| _ => []
end.

(** `optional_send_deleted a ιs ιd e` sets the signals in transit from `ιs` to
    `ιd` in `e` to the signal sent by `a`, if `a` sends from `ιs` to `ιd`;
    otherwise, it is `e`. *)
Definition optional_send_deleted (a : Action) (ιs ιd : PID) (e : Ether) : Ether :=
match a with
| ASend from to t => match (decide ((ιs, ιd) = (from, to))) with
                     | left _  => <[(ιs,ιd):=[t]]>e
                     | right _ => e
                     end
| _ => e
end.

(** If `ιs` and `ιd` are dead processes, then a step is preserved by setting
    the signals in transit from `ιs` to `ιd` to any list `l` (the signal
    sent by the step from `ιs` to `ιd` is appended to `l`), or by removing
    them (the signal sent by the step becomes the only one in transit),
    provided that the spawned PID (if any) does not appear in `l`. *)
Lemma ether_update_reduction :
  forall O Aeth AΠ Beth BΠ ιs ιd l a ι links links',
    AΠ !! ιd = Some (inr links) ->
    AΠ !! ιs = Some (inr links') ->
    (Aeth, AΠ) -[a | ι]ₙ-> (Beth, BΠ) with O ->
    (forall ιspawn, Some ιspawn = spawnPIDOf a -> (ιspawn ∉ flat_union usedPIDsSignal l)) ->
    (<[(ιs, ιd):=l]> Aeth, AΠ) -[ a | ι ]ₙ-> (<[(ιs, ιd):=l ++ optional_send a ιs ιd]>Beth, BΠ) with O /\
    (delete (ιs, ιd) Aeth, AΠ) -[ a | ι ]ₙ-> (optional_send_deleted a ιs ιd (delete (ιs, ιd) Beth), BΠ) with O.
Proof.
  intros * Hdead Hdead2 HD Hspawn. inv HD.
  * assert (<[(ιs, ιd):=l ++ optional_send (ASend ι ι' t) ιs ιd]> (etherAdd ι ι' t Aeth) = etherAdd ι ι' t (<[(ιs, ιd):=l]>Aeth) /\
            optional_send_deleted (ASend ι ι' t) ιs ιd (etherAdd ι ι' t Aeth -- (ιs, ιd)) =
            etherAdd ι ι' t (delete (ιs, ιd) Aeth)). {
    unfold etherAdd. simpl.
    destruct (decide ((ιs, ιd) = (ι, ι'))).
    * inv e. setoid_rewrite lookup_insert. destruct_decide_eq. case_match.
      all: setoid_rewrite insert_insert; destruct_decide_eq; split; f_equal.
      all: setoid_rewrite lookup_delete; destruct_decide_eq.
      all: setoid_rewrite delete_insert_eq.
      all: by setoid_rewrite insert_delete_eq.
    * setoid_rewrite lookup_insert_ne; auto.
      setoid_rewrite lookup_delete_ne; auto.
      case_match.
      ** setoid_rewrite H.
         setoid_rewrite insert_insert at 1; auto. destruct_decide_eq.
         rewrite app_nil_r.
         setoid_rewrite delete_insert_ne; by auto.
      ** setoid_rewrite H. setoid_rewrite insert_insert at 1; auto. destruct_decide_eq.
         setoid_rewrite delete_insert_ne; auto.
         by rewrite app_nil_r.
    }
    destruct H as [Hf Hs]. setoid_rewrite Hf. setoid_rewrite Hs.
    split; apply n_send; exact H3.
  * unfold etherPop in H4. repeat case_match; try congruence.
    inv H4.
    assert (ιd <> ι). {
      intro. subst. setoid_rewrite lookup_insert in Hdead. destruct_decide_eq. inv Hdead.
      inv H6.
    }
    split.
    - apply n_arrive with (ι0 := ι1).
      unfold etherPop.
      setoid_rewrite lookup_insert_ne. 2: intro X; inv X; lia.
      setoid_rewrite H. simpl. rewrite app_nil_r.
      setoid_rewrite insert_insert at 1. destruct_decide_eq. reflexivity.
      assumption.
    - apply n_arrive with (ι0 := ι1).
      unfold etherPop.
      setoid_rewrite lookup_delete_ne. 2: intro X; inv X; lia.
      setoid_rewrite H. simpl.
      setoid_rewrite delete_insert_ne at 1. reflexivity.
      intro X; inv X; lia.
      assumption.
  * assert (ιd <> ι). {
      intro. subst. setoid_rewrite lookup_insert in Hdead. destruct_decide_eq.
      inv Hdead. inv H4.
      destruct_or! H6; congruence.
    }
    destruct_or! H6; subst; simpl; rewrite app_nil_r.
    all: split; apply n_other; try assumption.
    all: set_solver.
  * assert (ιd <> ι). {
      intro. subst. setoid_rewrite lookup_insert in Hdead. destruct_decide_eq.
      inv Hdead. inv H10.
    }
    simpl. rewrite app_nil_r.
    split.
    - eapply n_spawn; try eassumption.
      {
        specialize (Hspawn _ eq_refl).
        intro. apply H8. destruct H0. 2: destruct H0.
        * destruct H0, H0.
          destruct (decide ((x, ι') = (ιs, ιd))).
          - inv e. setoid_rewrite lookup_insert in H0. inv H0.
            exfalso. apply H5. left.
            setoid_rewrite lookup_insert_ne; auto.
            setoid_rewrite lookup_insert_ne in Hdead; auto.
            by setoid_rewrite Hdead.
          - setoid_rewrite lookup_insert_ne in H0; auto.
            left. by exists x, x0.
        * destruct_hyps.
          destruct (decide ((ι', x) = (ιs, ιd))).
          - inv e.
            exfalso. apply H5. left.
            assert (ιs <> ι). {
              intro. subst. apply H5. left. by setoid_rewrite lookup_insert; destruct_decide_eq.
            }
            setoid_rewrite lookup_insert_ne; auto.
            setoid_rewrite lookup_insert_ne in Hdead2; auto.
            by setoid_rewrite Hdead2.
          - setoid_rewrite lookup_insert_ne in H0; auto.
            right. left. by exists x.
        * destruct_hyps.
          destruct (decide ((x, x0) = (ιs, ιd))).
          - inv e. setoid_rewrite lookup_insert in H0. destruct_decide_eq.
          - setoid_rewrite lookup_insert_ne in H0; auto.
            right. right. do 3 eexists. split; eassumption.
      }
    - eapply n_spawn; try eassumption.
      {
        specialize (Hspawn _ eq_refl).
        intro. apply H8. destruct H0. 2: destruct H0.
        * destruct H0, H0.
          destruct (decide ((x, ι') = (ιs, ιd))).
          - inv e. setoid_rewrite lookup_delete in H0. destruct_decide_eq.
          - setoid_rewrite lookup_delete_ne in H0; auto.
            left. by exists x, x0.
        * destruct_hyps.
          destruct (decide ((ι', x) = (ιs, ιd))).
          - inv e.
            exfalso. apply H5. left.
            assert (ιs <> ι). {
              intro. subst. apply H5. left. by setoid_rewrite lookup_insert; destruct_decide_eq.
            }
            setoid_rewrite lookup_insert_ne; auto.
            setoid_rewrite lookup_insert_ne in Hdead2; auto.
            by setoid_rewrite Hdead2.
          - setoid_rewrite lookup_delete_ne in H0; auto.
            right. left. by exists x.
        * destruct_hyps.
          destruct (decide ((x, x0) = (ιs, ιd))).
          - inv e. setoid_rewrite lookup_delete in H0. destruct_decide_eq.
          - setoid_rewrite lookup_delete_ne in H0; auto.
            right. right. do 3 eexists. split; eassumption.
      }
Qed.

(** `general_insert ιs ιd l e` sets the signals in transit from `ιs` to `ιd`
    in `e` to `l`, or removes them if `l` is `None`. *)
Definition general_insert (ιs ιd : PID) (l : option (list Signal)) (e : Ether)  : Ether :=
match l with
| None => e -- (ιs, ιd)
| Some l' => <[(ιs, ιd) := l']>e
end.

(** `offKey k0 E1 E2`: the ethers `E1` and `E2` agree, except possibly at the
    key `k0`. *)
Definition offKey (k0 : PID * PID) (E1 E2 : Ether) : Prop :=
  forall k, k ≠ k0 -> E1 !! k = E2 !! k.

(** `offKey` is symmetric. *)
Lemma offKey_sym :
  forall k0 E1 E2, offKey k0 E1 E2 -> offKey k0 E2 E1.
Proof.
  intros k0 E1 E2 H k Hk. symmetry. by apply H.
Qed.

(** Adding the same signal to ethers preserves `offKey`. *)
Lemma offKey_etherAdd :
  forall k0 E1 E2, offKey k0 E1 E2 ->
    forall s d m, offKey k0 (etherAdd s d m E1) (etherAdd s d m E2).
Proof.
  intros k0 E1 E2 H s d m k Hk. by rewrite !lookup_etherAdd, (H k Hk).
Qed.

(** Popping a signal from an entry other than `k0` preserves `offKey`, and
    does not change the entry `k0`. *)
Lemma offKey_etherPop :
  forall k0 E1 E2 E1' s d t, offKey k0 E1 E2 -> (s, d) ≠ k0 ->
    etherPop s d E1 = Some (t, E1') ->
    exists E2', etherPop s d E2 = Some (t, E2') /\ offKey k0 E1' E2' /\
      E1' !! k0 = E1 !! k0 /\ E2' !! k0 = E2 !! k0.
Proof.
  intros k0 E1 E2 E1' s d t H Hk (l & Hl & ->)%etherPop_Some.
  exists (<[(s, d):=l]> E2). split_and!.
  * apply etherPop_Some. exists l. by rewrite <- (H _ Hk).
  * intros k Hk'. rewrite !lookup_insert_ether. case_decide; [done|]. by apply H.
  * by rewrite lookup_insert_ether, decide_False.
  * by rewrite lookup_insert_ether, decide_False.
Qed.

(** A dead process cannot receive signals. *)
Lemma no_arrive_dead :
  forall d s r t p', ¬ (inr d -⌈AArrive s r t⌉-> p').
Proof.
  intros d s r t p' H. inv H.
Qed.

(** The relation of `ether_update_terminated`: the pools are the same, `ιd`
    is a dead process, and the ethers agree except at `(ιs, ιd)`. *)
Definition EthUpd (ιs ιd : PID) (A B : Node) : Prop :=
  A.2 = B.2 /\ (exists dx, A.2 !! ιd = Some (inr dx)) /\ offKey (ιs, ιd) A.1 B.1.

(** `EthUpd` is symmetric. *)
Lemma EthUpd_sym :
  forall ιs ιd A B, EthUpd ιs ιd A B -> EthUpd ιs ιd B A.
Proof.
  intros ιs ιd A B [H1 [[dx H2] H3]]. split_and!.
  * by symmetry.
  * exists dx. by rewrite <- H1.
  * by apply offKey_sym.
Qed.

(** Steps are preserved by `EthUpd`. *)
Lemma EthUpd_StepSim :
  forall O ιs ιd, StepSim O (EthUpd ιs ιd).
Proof.
  intros O ιs ιd [eth Π] [eth2 Π2] A' a ι0 [HΠ [[dx Hdx] Hoff]] D Hfresh.
  simpl in *. subst Π2.
  pose proof (dead_processes_stay_dead _ _ _ _ _ D _ _ Hdx) as Hdead.
  inv D; simpl in *.
  * eexists. split. 1: by apply n_send.
    split_and!. 1: reflexivity. 1: by eexists.
    by apply offKey_etherAdd.
  * assert ((ι1, ι0) ≠ (ιs, ιd)) as Hk. {
      intro Heq. inv Heq.
      setoid_rewrite lookup_insert_eq in Hdx. inv Hdx.
      eapply no_arrive_dead. eassumption.
    }
    edestruct offKey_etherPop as [E2' [Hpop2 [Hoff' _]]];
      [exact Hoff | exact Hk | eassumption |].
    eexists. split. 1: by eapply n_arrive.
    split_and!. 1: reflexivity. 1: by eexists.
    assumption.
  * eexists. split. 1: by eapply n_other.
    split_and!. 1: reflexivity. 1: by eexists.
    assumption.
  * destruct (Hfresh ι' eq_refl) as [Hu Ha].
    eexists. split. 1: by eapply n_spawn.
    split_and!. 1: reflexivity. 1: by eexists.
    assumption.
Qed.

(** Steps are preserved by `EthUpd` (in the other direction). *)
Lemma EthUpd_StepSim_rev :
  forall O ιs ιd, StepSim O (fun B A => EthUpd ιs ιd A B).
Proof.
  intros O ιs ιd B A B' a ι HR D Hfresh.
  destruct (EthUpd_StepSim O ιs ιd B A B' a ι (EthUpd_sym _ _ _ _ HR) D Hfresh)
    as [A' [HA HR']].
  exists A'. split. 1: assumption.
  by apply EthUpd_sym.
Qed.

(** `EthUpd` preserves the signals in transit to observed PIDs, if `ιd` is
    not observed. *)
Lemma EthUpd_BarbSim :
  forall O ιs ιd, ιd ∉ O -> BarbSim O (EthUpd ιs ιd).
Proof.
  intros O ιs ιd Hd A B [_ [_ Hoff]] s d HdO. exists s.
  rewrite (Hoff (s, d)). 2: { intro Heq. inv Heq. contradiction. }
  apply Signal_list_eq_refl.
Qed.

(** `EthUpd` preserves the signals in transit to observed PIDs (in the other
    direction), if `ιd` is not observed. *)
Lemma EthUpd_BarbSim_rev :
  forall O ιs ιd, ιd ∉ O -> BarbSim O (fun B A => EthUpd ιs ιd A B).
Proof.
  intros O ιs ιd Hd B A HR.
  apply (EthUpd_BarbSim O ιs ιd Hd B A (EthUpd_sym _ _ _ _ HR)).
Qed.

(** Updating (or removing) the signals in transit from a dead process to a
    dead, unobserved process results in a bisimilar node. *)
Theorem ether_update_terminated :
  forall O A ιs ιd l dx,
    A.2 !! ιd = Some (inr dx) ->
    (ιd ∉ O) ->
    A ~ᵇ (general_insert ιs ιd l A.1, A.2) observing O.
Proof.
  intros O A ιs ιd l dx Hdx Hd.
  apply (bisim_up_to_renaming O (EthUpd ιs ιd)).
  1: apply EthUpd_StepSim.
  1: apply EthUpd_StepSim_rev.
  1: by apply EthUpd_BarbSim.
  1: by apply EthUpd_BarbSim_rev.
  split_and!. 1: reflexivity. 1: by exists dx.
  intros k Hk. symmetry. destruct l; simpl.
  * apply lookup_insert_ne. congruence.
  * apply lookup_delete_ne. congruence.
Qed.

(*
  This definition expresses that there are no exits sent with the
  same source and destination with 'normal' reason.
 *)
(* Definition no_self_exits_via_link (e : Ether) :=
  forall ι l, e !! (ι, ι) = Some l ->
    Forall (fun s => forall b, s <> SExit normal b) l.

Theorem normalisation_2 :
  forall O A B ι a,
  (* Sends should not be included in chainability!
     A send can happen before termination that potentially causes difference
     in the two systems (in the other one, this send never happened). *)
    ether_wf A.1 -> (* message sending requires VALCLOSED - needed for dead processes *)
    no_self_exits_via_link A.1 ->
    isChainable2 a ->
    dom A.2 ## O ->
    A -[a |ι]ₙ-> B with O ->
    A ~ᵇ B observing O. *)

(** * Empty ether entries *)

(** An entry of the ether is empty, if it is missing or the empty list. *)
Definition emptyEntry (o : option (list Signal)) : Prop :=
  o = None \/ o = Some [].

(** The signals of an empty entry. *)
Lemma emptyEntry_default :
  forall o, emptyEntry o -> default [] o = [].
Proof.
  intros o [-> | ->]; reflexivity.
Qed.

(** The relation of `ether_empty_update_bisim`: the pools are the same, and
    the ethers agree except at `(ιs, ιd)`, where they are either equal, or
    both empty. *)
Definition EthEmpty (ιs ιd : PID) (A B : Node) : Prop :=
  A.2 = B.2 /\ offKey (ιs, ιd) A.1 B.1 /\
  (A.1 !! (ιs, ιd) = B.1 !! (ιs, ιd) \/
   (emptyEntry (A.1 !! (ιs, ιd)) /\ emptyEntry (B.1 !! (ιs, ιd)))).

(** `EthEmpty` is symmetric. *)
Lemma EthEmpty_sym :
  forall ιs ιd A B, EthEmpty ιs ιd A B -> EthEmpty ιs ιd B A.
Proof.
  intros ιs ιd A B [H1 [H2 [H3 | [H3 H4]]]]; split_and!.
  1,4: by symmetry.
  1,3: by apply offKey_sym.
  * left. by symmetry.
  * right. by split.
Qed.

(** Steps are preserved by `EthEmpty`. *)
Lemma EthEmpty_StepSim :
  forall O ιs ιd, StepSim O (EthEmpty ιs ιd).
Proof.
  intros O ιs ιd [eth Π] [eth2 Π2] A' a ι0 [HΠ [Hoff Hk0]] D Hfresh.
  simpl in *. subst Π2.
  inv D; simpl in *.
  * eexists. split. 1: by apply n_send.
    split_and!. 1: reflexivity. 1: by apply offKey_etherAdd.
    simpl. rewrite !lookup_etherAdd. case_decide; [left|done].
    destruct Hk0 as [-> | [H1 H2]]; [done|].
    by rewrite (emptyEntry_default _ H1), (emptyEntry_default _ H2).
  * destruct (decide ((ι1, ι0) = (ιs, ιd))) as [Heq | Hne].
    - injection Heq as -> ->.
      edestruct (proj1 (etherPop_Some ιs ιd eth t ether')) as (xs & Hxs & ->); [eassumption|].
      assert (eth2 !! (ιs, ιd) = Some (t :: xs)) as Hxs2. {
        destruct Hk0 as [Hk0 | [[Hk0 | Hk0] _]]; rewrite Hxs in Hk0; congruence.
      }
      eexists. split.
      1: { eapply n_arrive; [|eassumption]. apply etherPop_Some. by exists xs. }
      split_and!; [done| |left].
      + intros k Hk. simpl. rewrite !lookup_insert_ether. case_decide; [done|]. by apply Hoff.
      + simpl. rewrite !lookup_insert_ether. by case_decide.
    - edestruct offKey_etherPop as [E2' [Hpop2 [Hoff' [HE1 HE2]]]];
        [exact Hoff | exact Hne | eassumption |].
      eexists. split. 1: by eapply n_arrive.
      split_and!. 1: reflexivity. 1: assumption.
      simpl. by rewrite HE1, HE2.
  * eexists. split. 1: by eapply n_other.
    split_and!; try reflexivity; assumption.
  * destruct (Hfresh ι' eq_refl) as [Hu Ha].
    eexists. split. 1: by eapply n_spawn.
    split_and!; try reflexivity; assumption.
Qed.

(** Steps are preserved by `EthEmpty` (in the other direction). *)
Lemma EthEmpty_StepSim_rev :
  forall O ιs ιd, StepSim O (fun B A => EthEmpty ιs ιd A B).
Proof.
  intros O ιs ιd B A B' a ι HR D Hfresh.
  destruct (EthEmpty_StepSim O ιs ιd B A B' a ι (EthEmpty_sym _ _ _ _ HR) D Hfresh)
    as [A' [HA HR']].
  exists A'. split. 1: assumption.
  by apply EthEmpty_sym.
Qed.

(** `EthEmpty` preserves the signals in transit to observed PIDs, if `ιd` is
    not observed. *)
Lemma EthEmpty_BarbSim :
  forall O ιs ιd, ιd ∉ O -> BarbSim O (EthEmpty ιs ιd).
Proof.
  intros O ιs ιd Hd A B [_ [Hoff _]] s d HdO. exists s.
  rewrite (Hoff (s, d)). 2: { intro Heq. inv Heq. contradiction. }
  apply Signal_list_eq_refl.
Qed.

(** `EthEmpty` preserves the signals in transit to observed PIDs (in the
    other direction), if `ιd` is not observed. *)
Lemma EthEmpty_BarbSim_rev :
  forall O ιs ιd, ιd ∉ O -> BarbSim O (fun B A => EthEmpty ιs ιd A B).
Proof.
  intros O ιs ιd Hd B A HR.
  apply (EthEmpty_BarbSim O ιs ιd Hd B A (EthEmpty_sym _ _ _ _ HR)).
Qed.

(** Setting a missing or empty entry of the ether with an unobserved target
    to the empty list results in a bisimilar node. *)
Theorem ether_empty_update_bisim :
  forall ιs ιd A O,
    ιd ∉ O ->
    (A.1 !! (ιs, ιd) = None \/ A.1 !! (ιs, ιd) = Some []) ->
    A ~ᵇ (<[(ιs, ιd):=[]]>A.1, A.2) observing O.
Proof.
  intros ιs ιd A O Hd Hemp.
  apply (bisim_up_to_renaming O (EthEmpty ιs ιd)).
  1: apply EthEmpty_StepSim.
  1: apply EthEmpty_StepSim_rev.
  1: by apply EthEmpty_BarbSim.
  1: by apply EthEmpty_BarbSim_rev.
  split_and!. 1: reflexivity.
  * intros k Hk. symmetry. apply lookup_insert_ne. congruence.
  * right. split. 1: exact Hemp.
    right. apply lookup_insert_eq.
Qed.

(** * Finished processes *)

(** `ι` appears only as the source of signals in the ether `eth`: no signals
    are in transit to `ι`, `ι` does not appear inside the signals in transit,
    and the signals sent by `ι` are neither links nor exit signals. *)
Definition appearsOnlyAsSourceAndNoLink (ι : PID) (eth : Ether) : Prop :=
  ¬isTargetedEther ι eth /\
  (forall (ιs ιd : PID) (t : list Signal),
         eth !! (ιs, ιd) = Some t -> ι ∉ flat_union usedPIDsSignal t) /\
  (forall ιd l, eth !! (ι, ιd) = Some l -> (SLink ∉ l) /\ forall r b, SExit r b ∉ l).

(** If `ιs` appears only as a source in the ether, and it is not used in the
    pool, then this is preserved by the steps that do not spawn `ιs`. *)
Theorem appearsOnlyAsSource_preserved :
  forall A B ι a O,
    A -[a | ι]ₙ-> B with O ->
    forall ιs, appearsOnlyAsSourceAndNoLink ιs A.1 ->
      ¬ isUsedPool ιs A.2 ->
      Some ιs ≠ spawnPIDOf a ->
      appearsOnlyAsSourceAndNoLink ιs B.1 /\ ¬isUsedPool ιs B.2.
Proof.
  intros. inv H; simpl in *.
  * clear H2. destruct H0.
    split. split. 2: split.
    - intro. apply H. apply isTargetedEther_etherAdd_rev in H2. assumption.
      intro. subst. apply H1. right. exists ι, p. split. auto; by setoid_rewrite lookup_insert_eq.
      inv H3; simpl in *.
      1-4: set_solver.
      apply elem_of_union_list. exists ({[ιs]} ∪ usedPIDsVal reason).
      split. 2: set_solver.
      apply elem_of_elements, elem_of_map_to_set. do 2 eexists. split. 2: reflexivity.
      assumption.
    - intros. apply etherAdd_lookup in H2 as H2'. destruct H2'.
      + by apply H0 in H4.
      + destruct_hyps; subst.
        intro.
        assert (ιs ∈ usedPIDsSignal t). {
          unfold etherAdd in H2. case_match; setoid_rewrite lookup_insert_eq in H2.
          ** inv H2. apply app_inv_tail in H8. subst.
             apply H0 in H5. rewrite flat_union_app in H4. simpl in H4.
             set_solver.
          ** inv H2. destruct x; inv H8. 2: { destruct x; inv H9. }
             set_solver.
        }
        apply H1. right. exists ι, p. split. auto; by setoid_rewrite lookup_insert_eq.
        inv H3; simpl in *.
        1-4: set_solver.
        apply elem_of_union_list. exists ({[ι']} ∪ usedPIDsVal reason).
        split. 2: set_solver.
        apply elem_of_elements, elem_of_map_to_set. do 2 eexists. split. 2: reflexivity.
        assumption.
    - destruct H0. intros. apply etherAdd_lookup in H4 as H4'.
      destruct H4'.
      + by apply H2 in H5.
      + destruct_hyps; subst.
        assert (SLink ≠ t /\ forall r b, SExit r b <> t). {
          inv H3; auto; exfalso;
          apply H1; left; by setoid_rewrite lookup_insert_eq.
        }
        unfold etherAdd in H4. case_match; setoid_rewrite lookup_insert_eq in H4.
        ** inv H4. apply app_inv_tail in H8. subst.
           apply H2 in H6. set_solver.
        ** inv H4. destruct x; inv H8. 2: { destruct x; inv H9. }
           set_solver.
    - intro. apply H1. apply isUsedPool_insert_1 in H2.
      apply isUsedPool_insert_2. intuition.
      inv H3; simpl in *.
      1-4: do 2 right; set_solver.
      apply elem_of_union_list in H2. destruct_hyps.
      apply elem_of_elements, elem_of_map_to_set in H0; destruct_hyps. subst.
      apply lookup_delete_Some in H0 as [? ?].
      do 2 right. apply elem_of_union_list. exists ({[x0]} ∪ usedPIDsVal x1). split.
      2: assumption.
      apply elem_of_elements, elem_of_map_to_set. do 2 eexists. split. 2: reflexivity.
      assumption.
  * destruct H0. split. split. 2: split.
    - intro. apply H. eapply isTargetedEther_etherPop_rev; eassumption.
    - intros. unfold etherPop in H3. repeat case_match; try congruence. inv H3.
      apply H0 in H6. simpl in H6.
      destruct (decide ((ι1, ι) = (ιs0, ιd))).
      + inv e. setoid_rewrite lookup_insert_eq in H5. inv H5.
        set_solver.
      + setoid_rewrite lookup_insert_ne in H5; auto.
        by apply H0 in H5.
    - intros. unfold etherPop in H3. repeat case_match; try congruence. inv H3.
      destruct H0 as [_ H0].
      destruct (decide ((ι1, ι) = (ιs, ιd))).
      + inv e. setoid_rewrite lookup_insert_eq in H5. inv H5.
        apply H0 in H6. set_solver.
      + setoid_rewrite lookup_insert_ne in H5; auto.
        by apply H0 in H5.
    - intro. apply H1. apply isUsedPool_insert_1 in H5.
      apply isUsedPool_insert_2. destruct H5. 1: intuition. destruct H5. 1: intuition.
      unfold etherPop in H3. repeat case_match; try congruence. inv H3.
      destruct H0.
      specialize (H0 _ _ _ H6).
      simpl in H0.
      inv H4; simpl in *; do 2 right.
      + rewrite flat_union_app in H5. set_solver.
      (* the following 3 cases can't happen, but only 2 would cause
         issues (exit convert, link) since those add the source of the
         signal to the usedPIDsProc *)
      + set_solver.
      + apply elem_of_union_list in H5; destruct_hyps.
        apply elem_of_elements, elem_of_map_to_set in H4; destruct_hyps.
        subst. apply lookup_gset_to_gmap_Some in H4 as [? ?]. subst.
        apply elem_of_union in H5 as [|].
        ** set_solver.
        ** destruct_or! H12; destruct_hyps; subst; simpl in H5.
           all: set_solver.
      + rewrite flat_union_app in H5. simpl in H5.
        assert (ιs <> ι1). {
          intro. subst. apply H3 in H6 as [_ ?]. set_solver.
        }
        set_solver.
      + assert (ιs <> ι1). {
          intro. subst. apply H3 in H6. set_solver.
        }
        set_solver.
      + set_solver.
  * split. 1: assumption.
    eapply not_isUsedPool_step with (O := O) (eth := ether). eassumption.
    2: { eapply n_other. exact H3. assumption. }
    destruct_or! H4; subst; simpl. 1,3: set_solver.
    intro. apply H1. apply elem_of_singleton in H. subst. left; by setoid_rewrite lookup_insert_eq.
  * split. 1: assumption.
    eapply not_isUsedPool_step with (O := O) (eth := ether).
    eassumption. 2: eapply n_spawn; try eassumption.
    assert (ιs <> ι') by congruence.
    assert (ιs ∉ usedPIDsVal v1 ∪ usedPIDsVal v2). {
      intro. apply H1. right. exists ι, p. split. auto; by setoid_rewrite lookup_insert_eq.
      inv H8; simpl; simpl in H9; set_solver.
    }
    set_solver.
Qed.

(** A process that has finished its evaluation can only receive signals, or
    terminate. *)
Lemma finished_process_step :
  forall vs mb links flag a p',
    inl ([], RValSeq vs, mb, links, flag) -⌈a⌉-> p' ->
    (exists s d t, a = AArrive s d t) \/ (a = ε /\ p' = inr (gset_to_gmap normal links)).
Proof.
  intros vs mb links flag a p' H. inv H.
  all: try by left; do 3 eexists.
  all: try by right.
  exfalso. eapply value_nostep; [|eassumption]. constructor.
Qed.

(** `B` is `A` extended with a finished process without links at `ι`, where
    `ι` is not used in the pool of `A`, and appears only as a source in the
    ether of `A`. *)
Definition LiveExt (ι : PID) (vs : list Val) (mb : Mailbox) (flag : ProcessFlag)
  (A B : Node) : Prop :=
  appearsOnlyAsSourceAndNoLink ι A.1 /\ ¬isUsedPool ι A.2 /\
  B = (A.1, ι ↦ inl ([], RValSeq vs, mb, ∅, flag) ∥ A.2).

(** The relation of `almost_terminated_bisim`: the finished process at `ι`
    is still there (`LiveExt`), or it has already terminated (`DeadExt`). *)
Definition AlmostExt (ι : PID) (vs : list Val) (mb : Mailbox) (flag : ProcessFlag)
  (A B : Node) : Prop :=
  LiveExt ι vs mb flag A B \/ DeadExt ι A B.

(** Steps of a node are matched by the node extended with the finished
    process (or the terminated process). *)
Lemma AlmostExt_StepSim :
  forall O ι vs mb flag, StepSimOpt O (AlmostExt ι vs mb flag).
Proof.
  intros O ι vs mb flag [eth Π] B [eth' Π'] a ι0 [[Haoas [HU HB]] | HD] D Hfresh.
  * subst B. simpl in *.
    pose proof HU as [Hι _]%not_isUsedPool_lookup.
    destruct (pool_ext_step O eth Π eth' Π' a ι0 ι _ Hι D Hfresh) as [D' _].
    assert (Some ι ≠ spawnPIDOf a) as Hsp. {
      intro Hsp. symmetry in Hsp. destruct (Hfresh ι Hsp) as [Hu _].
      apply Hu. left. by setoid_rewrite lookup_insert_eq.
    }
    pose proof (appearsOnlyAsSource_preserved _ _ _ _ _ D ι Haoas HU Hsp) as [Ha' Hu'].
    eexists. split. 1: left; exact D'.
    left. by split_and!.
  * destruct (DeadExt_StepSim O ι _ _ _ _ _ HD D Hfresh) as [B' [HB' HR']].
    exists B'. split. 1: by left. by right.
Qed.

(** Steps of a node extended with the finished process (or the terminated
    process) are matched by the original node. The termination of the
    finished process is matched by not taking a step. *)
Lemma AlmostExt_StepSim_rev :
  forall O ι vs mb flag, StepSimOpt O (fun B A => AlmostExt ι vs mb flag A B).
Proof.
  intros O ι vs mb flag B [eth Π] B' a ι0 [[Haoas [HU HB]] | HD] D Hfresh.
  * subst B. simpl in *.
    pose proof HU as [Hι _]%not_isUsedPool_lookup.
    destruct (decide (ι0 = ι)) as [-> | Hneq].
    - (* the finished process can only terminate *)
      destruct B' as [eth' Π'].
      apply step_lookup in D as (p & p' & Hp & Hpp' & Ha & He & HΠ').
      rewrite lookup_insert_pool, decide_True in Hp by done. simplify_eq.
      destruct (finished_process_step _ _ _ _ _ _ Hpp') as [(s & d & t & ->) | [-> ->]].
      + (* arrivals: no signals are sent to ι *)
        exfalso. destruct Haoas as [HT _]. simpl in Ha, He. subst d.
        apply etherPop_Some in He as (xs & Hxs & _). apply HT. by exists s, (t :: xs).
      + (* termination: the other node does not take a step *)
        simpl in He, HΠ'. subst. exists (eth, Π). split; [by right|].
        right. split; [done|]. simpl. setoid_rewrite gset_to_gmap_empty.
        by rewrite insert_pool_insert.
    - destruct (pool_ext_step_rev O eth Π B' a ι0 ι _ Hneq Hι D Hfresh)
        as [A' [D' [_ ->]]].
      assert (Some ι ≠ spawnPIDOf a) as Hsp. {
        intro Hsp. symmetry in Hsp.
        apply (step_spawn_fresh _ _ _ _ _ D) in Hsp as (_ & Hsp & _).
        apply Hsp, isUsedPool_insert. by right; left.
      }
      pose proof (appearsOnlyAsSource_preserved _ _ _ _ _ D' ι Haoas HU Hsp) as [Ha' Hu'].
      exists A'. split. 1: by left.
      left. by split_and!.
  * destruct (DeadExt_StepSim_rev O ι _ _ _ _ _ HD D Hfresh) as [A' [HA' HR']].
    exists A'. split. 1: by left. by right.
Qed.

(** `AlmostExt` preserves the signals in transit. *)
Lemma AlmostExt_BarbSim :
  forall O ι vs mb flag, BarbSim O (AlmostExt ι vs mb flag).
Proof.
  intros O ι vs mb flag A B [[_ [_ ->]] | [_ ->]] s d _.
  all: exists s; apply Signal_list_eq_refl.
Qed.

(** `AlmostExt` preserves the signals in transit (in the other direction). *)
Lemma AlmostExt_BarbSim_rev :
  forall O ι vs mb flag, BarbSim O (fun B A => AlmostExt ι vs mb flag A B).
Proof.
  intros O ι vs mb flag B A [[_ [_ ->]] | [_ ->]] s d _.
  all: exists s; apply Signal_list_eq_refl.
Qed.

(** Adding a finished process without links at a PID `ι`, which is not used
    in the pool, and appears only as a source in the ether, results in a
    bisimilar node. The hypothesis `ι ∉ O` is not used in the proof. *)
Theorem almost_terminated_bisim :
  forall O A mb flag ι vs,
    appearsOnlyAsSourceAndNoLink ι A.1 ->
    ¬isUsedPool ι A.2 ->
    ι ∉ O ->
    A ~ᵇ (A.1, ι ↦ inl ([], RValSeq vs, mb, ∅, flag) ∥ A.2) observing O.
Proof.
  intros O A mb flag ι vs Haoas HU _.
  apply (bisim_up_to_renaming_opt O (AlmostExt ι vs mb flag)).
  1: apply AlmostExt_StepSim.
  1: apply AlmostExt_StepSim_rev.
  1: apply AlmostExt_BarbSim.
  1: apply AlmostExt_BarbSim_rev.
  left. by split_and!.
Qed.
