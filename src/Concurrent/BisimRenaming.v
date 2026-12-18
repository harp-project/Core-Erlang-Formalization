(**
  This file shows that renaming the PIDs of a node with a list of PID
  renamings is a bisimulation (`rename_bisim`), if the targets of the
  renamings are fresh and no observed PID is renamed (`PIDsRespectNode`).

  The proof does not use `cofix`: it shows that the relation of nodes and
  their renamed versions is a bisimulation (`rename_bisim_alt`). Steps of the
  renamed node are handled by renaming it back with the reversed list of
  inverse renamings (`cancel_renamePIDs_ether`, `cancel_renamePIDs_pool`).
*)

From CoreErlang.Concurrent Require Export BarbedBisim.

Import ListNotations.

(** The PIDs sent to during a reduction sequence are not necessarily
    targeted in the ether or used in the pool of the initial node. This
    statement does not hold, e.g., a newly spawned process can send a message
    to itself, while its PID was unused initially. *)
Lemma impossible_send :
  forall O n n' l, n -[l]ₙ->* n' with O ->
    forall ι, ι ∈ (PIDsOf sendPIDOf l) ->
      (isTargetedEther ι n.1 \/ isUsedPool ι n.2).
Proof.
Abort.

(** * PID renaming lists *)

(** A list of PID renamings `(from, to)`, applied from left to right. *)
Definition PIDRenamingList := list (PID * PID).

(** `renamePIDs f l x` renames `x` with the elements of `l` (from left to
    right), using the PID renaming function `f`. *)
Definition renamePIDs {A} (f : PID -> PID -> A -> A) (l : PIDRenamingList) (x : A) : A :=
  fold_left (fun acc '(from, to) => f from to acc) l x.

(** `collapse_list P f o l`: `P` holds for the first element of `l` and `o`,
    then for the second element of `l` and `f (l !! 0) o`, and so on. *)
Fixpoint collapse_list {A B : Type} (P : A -> B -> Prop) (f : A -> B -> B) (o : B) (l : list A) : Prop :=
match l with
| [] => True
| x::xs => P x o /\ collapse_list P f (f x o) xs
end.

(** A PID renaming list respects a node, if every renaming `(from, to)` of it
    renames an unobserved PID to an unobserved PID, which is neither used in
    the pool nor appears in the ether of the node renamed with the previous
    elements of the list. Thus, a PID can only be renamed to a fresh one. *)
Definition PIDsRespectNode (O : gset PID) (n : Node) : list (PID * PID) -> Prop :=
  collapse_list (fun '(from, to) n =>
                   (from ∉ O) /\ (to ∉ O) /\ ¬isUsedPool to n.2 /\ ¬appearsEther to n.1)
                (fun '(from, to) => prod_map (renamePIDEther from to) (renamePIDPool from to)) n.

(** A PID renaming list respects an action, if the target of every renaming
    of it does not appear in the action renamed with the previous elements of
    the list. *)
Definition PIDsRespectAction (a : Action) : list (PID * PID) -> Prop :=
  collapse_list (fun '(from, to) a => to ∉ usedPIDsAct a) (fun '(from, to) => renamePIDAct from to) a.

(** Steps are preserved by renaming with a PID renaming list that respects
    both the node and the action of the step. *)
Theorem renamePIDs_is_preserved :
  forall l O eth eth' Π Π' a ι,
    (eth, Π) -[a | ι]ₙ-> (eth', Π') with O ->
      PIDsRespectAction a l ->
      PIDsRespectNode O (eth, Π) l ->
      (renamePIDs renamePIDEther l eth, renamePIDs renamePIDPool l Π)
    -[renamePIDs renamePIDAct l a | renamePIDs renamePIDPID_sym l ι]ₙ->
      (renamePIDs renamePIDEther l eth', renamePIDs renamePIDPool l Π') with O.
Proof.
  induction l as [|[from to] l IH]; intros * D Ha Hn; [done|].
  destruct Ha as [Hto Ha], Hn as [(_ & HO & Hp & He) Hn].
  eapply IH; [by apply renamePID_is_preserved | exact Ha | exact Hn].
Qed.

(** PID renaming lists respecting a node and the action of a step from the
    node also respect the result of the step. *)
Lemma PIDsRespectNode_preserved :
  forall l O n n' a ι,
    PIDsRespectNode O n l ->
    PIDsRespectAction a l ->
    n -[a | ι]ₙ-> n' with O ->
    PIDsRespectNode O n' l.
Proof.
  induction l as [|[from to] l IH]; intros * Hn Ha D; [done|].
  destruct n as [eth Π], n' as [eth' Π'].
  destruct Hn as [(Hfrom & HO & Hp & He) Hn], Ha as [Hto Ha].
  split.
  * split_and!; [done | done | by eapply not_isUsedPool_step | by eapply not_isUsedEther_step].
  * eapply IH; [exact Hn | exact Ha |]. by apply renamePID_is_preserved.
Qed.

(** `does_not_respect l a` collects the targets of the PID renaming list `l`
    which appear in the action `a` (renamed with the previous elements of
    `l`), i.e., which violate `PIDsRespectAction a l`. *)
Fixpoint does_not_respect (l : list (PID * PID)) (a : Action) : gset PID :=
match l with
| [] => ∅
| (from, to)::xs =>
  if decide (to ∈ usedPIDsAct a)
  then {[to]} ∪ does_not_respect xs (renamePIDAct from to a)
  else does_not_respect xs (renamePIDAct from to a)
end.

(** If no target of the PID renaming list violates `PIDsRespectAction`, the
    list respects the action. *)
Lemma does_not_respect_PIDsRespectAction :
  forall l a,
    does_not_respect l a = ∅ ->
    PIDsRespectAction a l.
Proof.
  induction l as [|[from to] l IH]; intros a H; [done|].
  simpl in *. case_decide; [set_solver|]. split; [done | by apply IH].
Qed.

(** The PID spawned by a renamed action is the renamed spawned PID. *)
Lemma spawnPIDOf_renamePIDAct :
  forall from to a,
    spawnPIDOf (renamePIDAct from to a) = option_map (renamePIDPID from to) (spawnPIDOf a).
Proof.
  by destruct a.
Qed.

(** The version of `spawnPIDOf_renamePIDAct` for PID renaming lists. *)
Lemma spawnPIDOf_renamePIDs :
  forall l a,
    spawnPIDOf (renamePIDs renamePIDAct l a) =
    option_map (renamePIDs renamePIDPID l) (spawnPIDOf a).
Proof.
  induction l as [|[from to] l IH]; intros a.
  * simpl. by destruct (spawnPIDOf a).
  * change (renamePIDs renamePIDAct ((from, to) :: l) a) with
      (renamePIDs renamePIDAct l (renamePIDAct from to a)).
    change (renamePIDs renamePIDPID ((from, to) :: l)) with
      (fun x => renamePIDs renamePIDPID l (renamePIDPID from to x)).
    rewrite IH, spawnPIDOf_renamePIDAct. by destruct (spawnPIDOf a).
Qed.

(** A PID which is not renamed by a renaming list is not changed by it. *)
Lemma renamePIDs_PID_fresh :
  forall l x, x ∉ map fst l -> renamePIDs renamePIDPID l x = x.
Proof.
  induction l as [|[from to] l IH]; intros x Hx.
  * reflexivity.
  * simpl in Hx. apply not_elem_of_cons in Hx as [Hx1 Hx2].
    change (renamePIDs renamePIDPID ((from, to) :: l) x) with
      (renamePIDs renamePIDPID l (renamePIDPID from to x)).
    replace (renamePIDPID from to x) with x.
    2: { unfold renamePIDPID. replace (x =? from) with false. 1: reflexivity.
         symmetry. by apply Nat.eqb_neq. }
    by apply IH.
Qed.

(** A PID renaming list respecting the node of a step respects the action of
    the step too, if the spawned PID (if any) is neither renamed nor a target
    of the list. *)
Lemma PIDsRespectAction_step :
  forall l O eth Π eth' Π' a ι,
  (eth, Π) -[a | ι]ₙ-> (eth', Π') with O ->
  PIDsRespectNode O (eth, Π) l ->
  (forall p, spawnPIDOf a = Some p -> (p ∉ map fst l) /\ (p ∉ map snd l)) ->
  PIDsRespectAction a l.
Proof.
  induction l as [|[from to] l IH]; intros * D Hn Hsp; [done|].
  destruct Hn as [(Hfrom & HO & Hp & He) Hn]. simpl in Hsp.
  assert (to ∉ usedPIDsAct a) as Hto.
  { destruct (fresh_pid_is_not_in_step _ _ _ _ _ D to) as [|(v1 & v2 & f & -> & _)]; [done..|].
    exfalso. specialize (Hsp to eq_refl). set_solver. }
  split; [done|].
  eapply IH; [by apply renamePID_is_preserved | exact Hn |].
  intros p' Hp'. rewrite spawnPIDOf_renamePIDAct in Hp'.
  destruct (spawnPIDOf a) as [p|]; simplify_eq/=.
  destruct (Hsp p eq_refl) as [Hf%not_elem_of_cons Hs%not_elem_of_cons].
  unfold renamePIDPID. rewrite (proj2 (Nat.eqb_neq p from)) by set_solver. set_solver.
Qed.

(** If a step does not spawn a process, every PID renaming list respecting
    the node respects the action too. *)
Corollary step_not_spawn_respects :
  forall l a eth Π eth' Π' O ι,
  (eth, Π) -[ a | ι ]ₙ-> (eth', Π') with O ->
  PIDsRespectNode O (eth, Π) l ->
  spawnPIDOf a = None -> PIDsRespectAction a l.
Proof.
  intros * D Hn Hsp. eapply PIDsRespectAction_step; [exact D | exact Hn |].
  by setoid_rewrite Hsp.
Qed.

(** If a step spawns a process with the PID `p`, a PID renaming list
    respecting the node can be extended with the renaming of `p` to a fresh
    PID `new` (which is also outside of a given set `K`), so that the
    extended list respects both the node and the action of the step. Since
    `p` has to be fresh in the node for spawning, the renaming of `p` does
    not modify the node. *)
Lemma step_spawn_respects_avoid :
  forall (K : gset PID) l a eth Π eth' Π' O ι,
  (eth, Π) -[ a | ι ]ₙ-> (eth', Π') with O ->
  PIDsRespectNode O (eth, Π) l ->
  forall p, spawnPIDOf a = Some p ->
    exists new, (new ∉ K) /\ (new ∉ map fst l) /\
    PIDsRespectNode O (eth, Π) ((p, new)::l) /\
    PIDsRespectAction a ((p, new) :: l).
Proof.
  intros K l a eth Π eth' Π' O ι D Hn p Hsp.
  destruct (step_spawn_fresh _ _ _ _ _ D _ Hsp) as (HpO & Hpp & Hpe).
  pose proof (infinite_is_fresh (elements K ++ elements (usedPIDsAct a) ++ elements O ++
    elements (allPIDsPool Π) ++ elements (allPIDsEther eth) ++ map snd l ++ map fst l)) as Hnew.
  remember (fresh _) as new eqn:Hfresh in Hnew. clear Hfresh.
  repeat apply not_elem_of_app in Hnew as [? Hnew].
  assert (¬isUsedPool new Π) as Hnp by (apply allPIDsPool_not_isUsedPool; set_solver).
  assert (¬appearsEther new eth) as Hne by (apply allPIDsEther_not_appearsEther; set_solver).
  assert (new ∉ O) as HnO by set_solver.
  assert (renamePIDEther p new eth = eth) as Heth by by apply does_not_appear_renamePID_ether.
  assert (renamePIDPool p new Π = Π) as HΠ by by apply isNotUsed_renamePID_pool.
  exists new. split_and!; [set_solver | set_solver | |].
  * split; [done|].
    change (PIDsRespectNode O (renamePIDEther p new eth, renamePIDPool p new Π) l).
    by rewrite Heth, HΠ.
  * split; [set_solver|].
    opose proof* (renamePID_is_preserved _ _ _ _ _ _ _ D p new) as D'; [set_solver | done..|].
    rewrite Heth, HΠ in D'.
    eapply PIDsRespectAction_step; [exact D' | exact Hn |].
    intros p' Hp'. rewrite spawnPIDOf_renamePIDAct, Hsp in Hp'.
    simplify_eq/=. rewrite renamePIDPID_1. set_solver.
Qed.

(** For every step, a PID renaming list respecting the node can be replaced by
    a list which renames the node in the same way, and also respects the
    action of the step. Moreover, the PID spawned by the renamed action (if
    any) is outside of a given set `K`. *)
Lemma step_respects_avoid :
  forall (K : gset PID) l O eth Π eth' Π' a ι,
  (eth, Π) -[a | ι]ₙ-> (eth', Π') with O ->
  PIDsRespectNode O (eth, Π) l ->
  exists l', PIDsRespectNode O (eth, Π) l' /\ PIDsRespectAction a l' /\
    renamePIDs renamePIDEther l' eth = renamePIDs renamePIDEther l eth /\
    renamePIDs renamePIDPool l' Π = renamePIDs renamePIDPool l Π /\
    (forall p, spawnPIDOf (renamePIDs renamePIDAct l' a) = Some p -> p ∉ K).
Proof.
  intros * D Hn. destruct (spawnPIDOf a) as [p|] eqn:Hsp.
  * destruct (step_spawn_fresh _ _ _ _ _ D _ Hsp) as (_ & Hpp & Hpe).
    destruct (step_spawn_respects_avoid K l a _ _ _ _ _ _ D Hn _ Hsp)
      as (new & HK & Hfst & Hn' & Ha').
    pose proof Hn' as [(_ & _ & Hnp & Hne) _].
    exists ((p, new) :: l). split_and!; [done | done | | |].
    - change (renamePIDs renamePIDEther l (renamePIDEther p new eth) =
        renamePIDs renamePIDEther l eth).
      by rewrite does_not_appear_renamePID_ether.
    - change (renamePIDs renamePIDPool l (renamePIDPool p new Π) =
        renamePIDs renamePIDPool l Π).
      by rewrite isNotUsed_renamePID_pool.
    - intros q. rewrite spawnPIDOf_renamePIDs, Hsp. intros [= <-].
      change (renamePIDs renamePIDPID l (renamePIDPID p new p) ∉ K).
      by rewrite renamePIDPID_1, renamePIDs_PID_fresh.
  * exists l. split_and!; [done | by eapply step_not_spawn_respects | done | done |].
    intros q. by rewrite spawnPIDOf_renamePIDs, Hsp.
Qed.

(** Steps of a node are matched by the node renamed with a respecting PID
    renaming list, and the results are related by renaming too. *)
Lemma renamePIDs_forward :
  forall l O eth Π, PIDsRespectNode O (eth, Π) l ->
    forall eth' Π' a ι, (eth, Π) -[a | ι]ₙ-> (eth', Π') with O ->
      exists B' l',
        (renamePIDs renamePIDEther l eth, renamePIDs renamePIDPool l Π) -[l']ₙ->* B' with O /\
        exists l2, PIDsRespectNode O (eth', Π') l2 /\
          B' = (renamePIDs renamePIDEther l2 eth', renamePIDs renamePIDPool l2 Π').
Proof.
  intros l O eth Π Hn eth' Π' a ι D.
  destruct (step_respects_avoid ∅ l O eth Π eth' Π' a ι D Hn) as (l' & Hn' & Ha & <- & <- & _).
  eexists _, [_]. split; [eapply n_trans, n_refl; by apply renamePIDs_is_preserved|].
  exists l'. split; [by eapply PIDsRespectNode_preserved | done].
Qed.

(** * Cancelling PID renaming lists *)

(** Renaming a pool with a respecting PID renaming list `l` is cancelled by
    renaming with the reversed list of inverse renamings. *)
Theorem cancel_renamePIDs_pool :
  forall l O eth Π,
  PIDsRespectNode O (eth, Π) l ->
  renamePIDs renamePIDPool (map prod_swap (reverse l)) (renamePIDs renamePIDPool l Π) = Π.
Proof.
  induction l; intros; simpl. reflexivity.
  inv H. destruct a as [from to]. destruct_hyps. apply IHl in H1.
  simpl in *.
  rewrite reverse_cons, map_app. simpl.
  unfold renamePIDs in *. rewrite fold_left_app. simpl.
  rewrite H1.
  by rewrite double_renamePID_pool.
Qed.

(** Renaming an ether with a respecting PID renaming list `l` is cancelled
    by renaming with the reversed list of inverse renamings. *)
Theorem cancel_renamePIDs_ether :
  forall l O eth Π,
  PIDsRespectNode O (eth, Π) l ->
  renamePIDs renamePIDEther (map prod_swap (reverse l)) (renamePIDs renamePIDEther l eth) = eth.
Proof.
  induction l; intros; simpl. reflexivity.
  inv H. destruct a as [from to]. destruct_hyps. apply IHl in H1.
  simpl in *.
  rewrite reverse_cons, map_app. simpl.
  unfold renamePIDs in *. rewrite fold_left_app. simpl.
  rewrite H1.
  by rewrite double_renamePID_ether.
Qed.

(** A concatenation of PID renaming lists respects a node, if the first list
    respects the node, and the second list respects the node renamed with
    the first list. *)
Lemma PIDsRespectNode_app :
  forall l₁ l₂ O n,
    PIDsRespectNode O n (l₁ ++ l₂) <->
    PIDsRespectNode O n l₁ /\
    PIDsRespectNode O (prod_map (renamePIDs renamePIDEther l₁)
                                  (renamePIDs renamePIDPool  l₁) n) l₂.
Proof.
  induction l₁; intros; cbn.
  1: split; intros; destruct_hyps; try split; trivial; try assumption.
  1-2: by destruct n.
  destruct a. split; intros.
  {
    destruct_hyps. apply IHl₁ in H0 as [? ?]. split_and!; try assumption.
  }
  {
    destruct_hyps. split_and!; try assumption.
    apply IHl₁. split; assumption.
  }
Qed.

(** The reversed list of inverse renamings of a PID renaming list respecting
    a node respects the renamed node. *)
Lemma cancel_PIDsRespectNode :
  forall l O eth Π,
  PIDsRespectNode O (eth, Π) l ->
  PIDsRespectNode O (renamePIDs renamePIDEther l eth, renamePIDs renamePIDPool l Π)
                      (map prod_swap (reverse l)).
Proof.
  induction l; intros; simpl. constructor.
  inv H. destruct a. simpl in *. apply IHl in H1 as H'. destruct_hyps.
  rewrite reverse_cons, map_app. unfold prod_swap at 2. cbn.
  apply PIDsRespectNode_app. split. assumption.
  cbn. split_and!; try assumption. 3: trivial.
  * erewrite cancel_renamePIDs_pool. 2: exact H1.
    intro. by apply isUsedPool_rename_old in H4.
  * erewrite cancel_renamePIDs_ether. 2: exact H1.
    intro. by apply appearsEther_rename_old in H4.
Qed.

(** Renaming a node with a respecting list of PID renamings preserves the
    signals in transit to the observed PIDs, where the source of the signals
    is renamed too. *)
Lemma renamePIDs_barbs :
  forall l O eth Π, PIDsRespectNode O (eth, Π) l ->
    forall source dest, dest ∈ O ->
      option_list_biforall Signal_eq (eth !! (source, dest))
        (renamePIDs renamePIDEther l eth !! (renamePIDs renamePIDPID_sym l source, dest)).
Proof.
  intros l O eth Π Hn source dest Hdest. revert eth Π Hn source.
  induction l as [|[from to] l IH]; intros eth Π Hn source; [apply Signal_list_eq_refl|].
  destruct Hn as [(Hfrom & HO & _) Hn].
  eapply Signal_list_eq_trans; [|exact (IH _ _ Hn (renamePIDPID_sym from to source))].
  rewrite lookup_renamePIDEther, renamePIDPID_sym_invol, (renamePIDPID_sym_other _ _ dest)
    by set_solver.
  simpl. destruct (eth !! _) as [sigs|]; simpl; [|done].
  induction sigs; constructor; auto using Signal_eq_renamePID.
Qed.

(** * PID renaming is a bisimulation *)

(** The relation of nodes and their versions renamed with a respecting PID
    renaming list is a bisimulation. A step of the renamed node is matched
    by renaming it back with the reversed list of inverse renamings, and the
    resulting nodes are related by the reversed list of inverse renamings of
    the list used for the step. *)
Theorem rename_bisim_alt :
  forall O,
    is_barbed_bisim_alt (
      fun '(eth, Π) '(eth', Π') =>
        exists l,
          PIDsRespectNode O (eth, Π) l /\
          renamePIDs renamePIDEther l eth = eth' /\
          renamePIDs renamePIDPool l Π = Π'
    ) O.
Proof.
  intros O [ethA ΠA] [ethB ΠB] (l & Hn & <- & <-). split_and!.
  * intros [ethA' ΠA'] a ι D.
    destruct (renamePIDs_forward _ _ _ _ Hn _ _ _ _ D) as (B' & l' & HB & l2 & Hl2 & ->).
    eexists _, l'. split; [exact HB|]. by exists l2.
  * intros source dest Hdest.
    eexists (renamePIDs renamePIDPID_sym l source), [], _. split; [apply n_refl|].
    by eapply renamePIDs_barbs.
  (* The renamed node is the original node renamed back with the reversed
     list of inverse renamings, thus the previous case can be repeated. *)
  * intros [ethB' ΠB'] a ι D.
    apply cancel_PIDsRespectNode in Hn as Hc.
    destruct (renamePIDs_forward _ _ _ _ Hc _ _ _ _ D) as (A' & l' & HA & l2 & Hl2 & ->).
    rewrite (cancel_renamePIDs_ether l O ethA ΠA Hn),
            (cancel_renamePIDs_pool l O ethA ΠA Hn) in HA.
    eexists _, l'. split; [exact HA|].
    exists (map prod_swap (reverse l2)). split_and!.
    - by apply cancel_PIDsRespectNode.
    - by eapply cancel_renamePIDs_ether.
    - by eapply cancel_renamePIDs_pool.
  * intros source dest Hdest.
    apply cancel_PIDsRespectNode in Hn as Hc.
    pose proof (renamePIDs_barbs _ _ _ _ Hc source dest Hdest) as Hb.
    rewrite (cancel_renamePIDs_ether l O ethA ΠA Hn) in Hb.
    eexists _, [], (ethA, ΠA). split; [apply n_refl | exact Hb].
Qed.

(** Renaming a node with a respecting PID renaming list results in a
    bisimilar node. *)
Corollary rename_bisim :
  forall O eth Π (l : list (PID * PID)),
    PIDsRespectNode O (eth, Π) l ->
    (eth, Π) ~ᵇ (renamePIDs renamePIDEther l eth, renamePIDs renamePIDPool l Π) observing O.
Proof.
  intros.
  eapply barbed_alt_barbed_1. apply rename_bisim_alt.
  simpl. exists l. split. assumption.
  split; reflexivity.
Qed.
