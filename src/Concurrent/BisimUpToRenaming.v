(**
  This file proves a reusable proof principle: bisimulation up to fresh
  renaming (`bisim_up_to_renaming`). To show that a relation `Rel` of nodes
  is included in bisimilarity, it suffices to check that
  - a step of the left node is answered by the same step of the right node,
    provided that the spawned PID (if any) is fresh in the right node, and
    vice versa (`StepSim`);
  - the signals in transit to observed PIDs agree (`BarbSim`).
  The freshness condition is established by renaming the spawned PIDs to
  fresh ones in both nodes (`RenRel`), which is a bisimulation by
  `rename_bisim_alt`. The proof does not use `cofix`; it shows that `RenRel`
  is a bisimulation (`is_barbed_bisim_alt`).

  The principle is a port of `BisimUpToRenaming.lean` of core-erlang-lean.
*)

From CoreErlang.Concurrent Require Export BisimRenaming.

Import ListNotations.

(** * The principle *)

(** The candidate relation: both nodes are renamed with respecting PID
    renaming lists, then they are related by `Rel`. *)
Definition RenRel (O : gset PID) (Rel : Node -> Node -> Prop) (A B : Node) : Prop :=
  exists l1 l2, PIDsRespectNode O A l1 /\ PIDsRespectNode O B l2 /\
    Rel (renamePIDs renamePIDEther l1 A.1, renamePIDs renamePIDPool l1 A.2)
        (renamePIDs renamePIDEther l2 B.1, renamePIDs renamePIDPool l2 B.2).

(** Steps of the left node of `Rel` are answered by the same step of the
    right node, provided that the spawned PID (if any) is fresh in the right
    node.
    Difference to `is_barbed_bisim_alt`: this notion has an extra freshness
    premise, moreover, steps of the first node are required to be answered
    by exactly the same step in the other node.
    *)
Definition StepSim (O : gset PID) (Rel : Node -> Node -> Prop) : Prop :=
  forall A B A' a ι, Rel A B -> A -[a | ι]ₙ-> A' with O ->
    (forall p, spawnPIDOf a = Some p -> ¬isUsedPool p B.2 /\ ¬appearsEther p B.1) ->
    exists B', B -[a | ι]ₙ-> B' with O /\ Rel A' B'.

(** `StepSim`, where the right node may also answer by not taking a step. *)
Definition StepSimOpt (O : gset PID) (Rel : Node -> Node -> Prop) : Prop :=
  forall A B A' a ι, Rel A B -> A -[a | ι]ₙ-> A' with O ->
    (forall p, spawnPIDOf a = Some p -> ¬isUsedPool p B.2 /\ ¬appearsEther p B.1) ->
    exists B', (B -[a | ι]ₙ-> B' with O \/ B' = B) /\ Rel A' B'.

(** The signals in transit to an observed PID in the left node of `Rel` are
    equal to the signals in transit to the same PID in the right node (with
    a possibly different source). *)
Definition BarbSim (O : gset PID) (Rel : Node -> Node -> Prop) : Prop :=
  forall A B, Rel A B -> forall s d, d ∈ O ->
    exists s', option_list_biforall Signal_eq (A.1 !! (s, d)) (B.1 !! (s', d)).

(** `StepSim` implies `StepSimOpt`. *)
Lemma StepSim_opt :
  forall O Rel, StepSim O Rel -> StepSimOpt O Rel.
Proof.
  intros O Rel S A B A' a ι HR D Hfresh.
  destruct (S _ _ _ _ _ HR D Hfresh) as [B' [HB HR']].
  exists B'. split. 1: by left. assumption.
Qed.

(** Steps of the left node of `RenRel` are matched by reduction sequences of
    the right node. *)
Lemma renRel_step_opt :
  forall O Rel, StepSimOpt O Rel ->
    forall A B, RenRel O Rel A B ->
      forall A' a ι, A -[a | ι]ₙ-> A' with O ->
        exists B' l, B -[l]ₙ->* B' with O /\ RenRel O Rel A' B'.
Proof.
  intros O Rel HStep [eth Π] [Beth BΠ] [l1 [l2 [H1 [H2 HR]]]] [eth' Π'] a ι D.
  simpl in HR.
  (* The right node answers the step of the renamed left node, then the
     answer is replayed on the original right node with the cancelling
     renaming list. *)
  assert (forall l1' a1 ι1, PIDsRespectNode O (eth', Π') l1' ->
    forall N, ((renamePIDs renamePIDEther l2 Beth, renamePIDs renamePIDPool l2 BΠ)
                  -[a1 | ι1]ₙ-> N with O \/
                N = (renamePIDs renamePIDEther l2 Beth, renamePIDs renamePIDPool l2 BΠ)) ->
    Rel (renamePIDs renamePIDEther l1' eth', renamePIDs renamePIDPool l1' Π') N ->
    exists B' l, (Beth, BΠ) -[l]ₙ->* B' with O /\ RenRel O Rel (eth', Π') B') as Finish.
  {
    intros l1' a1 ι1 Hn' [Neth NΠ] [HN | HN] HR'.
    * apply cancel_PIDsRespectNode in H2 as Hc.
      destruct (renamePIDs_forward _ _ _ _ Hc _ _ _ _ HN)
        as [B' [l' [HB [l3 [Hn3 HB']]]]].
      rewrite (cancel_renamePIDs_ether l2 O Beth BΠ H2),
              (cancel_renamePIDs_pool l2 O Beth BΠ H2) in HB.
      exists B', l'. split. 1: assumption.
      exists l1', (map prod_swap (reverse l3)). subst B'. simpl.
      split_and!.
      - assumption.
      - by apply cancel_PIDsRespectNode.
      - rewrite (cancel_renamePIDs_ether l3 O Neth NΠ Hn3),
                (cancel_renamePIDs_pool l3 O Neth NΠ Hn3).
        exact HR'.
    * exists (Beth, BΠ), []. split. 1: apply n_refl.
      exists l1', l2. simpl. split_and!; try assumption.
      by rewrite <- HN.
  }
  destruct (step_respects_avoid
    (allPIDsPool (renamePIDs renamePIDPool l2 BΠ) ∪ allPIDsEther (renamePIDs renamePIDEther l2 Beth))
    l1 O eth Π eth' Π' a ι D H1) as (l1' & Hn & Ha & Heth & HΠ & HK).
  pose proof (renamePIDs_is_preserved _ _ _ _ _ _ _ _ D Ha Hn) as D'.
  rewrite Heth, HΠ in D'.
  destruct (HStep _ _ _ _ _ HR D') as [N [HN HR']].
  { intros q Hq%HK. split.
    * apply allPIDsPool_not_isUsedPool. set_solver.
    * apply allPIDsEther_not_appearsEther. set_solver. }
  eapply Finish; [by eapply PIDsRespectNode_preserved | exact HN | exact HR'].
Qed.

(** The barbs of the left node of `RenRel` are reachable from the right
    node. *)
Lemma renRel_barb :
  forall O Rel, BarbSim O Rel ->
    forall A B, RenRel O Rel A B ->
      forall source dest, dest ∈ O ->
        exists source' l B', B -[l]ₙ->* B' with O /\
          option_list_biforall Signal_eq (A.1 !! (source, dest)) (B'.1 !! (source', dest)).
Proof.
  intros O Rel HBarb [Aeth AΠ] [Beth BΠ] [l1 [l2 [H1 [H2 HR]]]] source dest Hdest.
  simpl in *.
  pose proof (renamePIDs_barbs _ _ _ _ H1 source dest Hdest) as Hb1.
  destruct (HBarb _ _ HR (renamePIDs renamePIDPID_sym l1 source) dest Hdest) as [s2 Hb2].
  simpl in Hb2.
  apply cancel_PIDsRespectNode in H2 as Hc.
  pose proof (renamePIDs_barbs _ _ _ _ Hc s2 dest Hdest) as Hb3.
  rewrite (cancel_renamePIDs_ether l2 O Beth BΠ H2) in Hb3.
  eexists. exists [], (Beth, BΠ). split. 1: apply n_refl.
  simpl.
  eapply Signal_list_eq_trans; [exact Hb1|]. by eapply Signal_list_eq_trans.
Qed.

(** Bisimulation up to fresh renaming, where a step may also be answered by
    not taking a step. *)
Theorem bisim_up_to_renaming_opt :
  forall O Rel,
    StepSimOpt O Rel -> StepSimOpt O (fun B A => Rel A B) ->
    BarbSim O Rel -> BarbSim O (fun B A => Rel A B) ->
    forall A B, Rel A B -> A ~ᵇ B observing O.
Proof.
  intros O Rel HS1 HS2 HB1 HB2 A B HR.
  apply barbed_alt_barbed_1 with (R := RenRel O Rel).
  2: { exists [], []. destruct A, B. by split_and!. }
  clear A B HR. intros A B HAB.
  assert (RenRel O (fun B A => Rel A B) B A) as HBA.
  { destruct HAB as [l1 [l2 [Hl1 [Hl2 HR']]]]. by exists l2, l1. }
  split_and!.
  * exact (renRel_step_opt _ _ HS1 _ _ HAB).
  * exact (renRel_barb _ _ HB1 _ _ HAB).
  * intros B' a ι HB.
    destruct (renRel_step_opt _ _ HS2 _ _ HBA _ _ _ HB)
      as [A' [l [HA [l1 [l2 [Hl1 [Hl2 HR']]]]]]].
    exists A', l. split. 1: assumption.
    by exists l2, l1.
  * exact (renRel_barb _ _ HB2 _ _ HBA).
Qed.

(** Bisimulation up to fresh renaming: a relation satisfying `StepSim` and
    `BarbSim` in both directions is included in bisimilarity. *)
Theorem bisim_up_to_renaming :
  forall O Rel,
    StepSim O Rel -> StepSim O (fun B A => Rel A B) ->
    BarbSim O Rel -> BarbSim O (fun B A => Rel A B) ->
    forall A B, Rel A B -> A ~ᵇ B observing O.
Proof.
  intros O Rel HS1 HS2 HB1 HB2.
  apply bisim_up_to_renaming_opt; try assumption.
  all: by apply StepSim_opt.
Qed.
