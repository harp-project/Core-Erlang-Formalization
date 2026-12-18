(**
  This file proves numerous properties about the process-local and inter-process
  semantics:
  - lifting sequential and process-local steps to nodes;
  - properties of the reflexive, transitive closure of the node semantics;
  - a characterisation of node steps with lookups (`step_lookup`), which is the
    basis of most proofs in this file;
  - determinism of internal steps and signal ordering;
  - spawned PIDs, process lifetime and untaken PIDs;
  - composition of process pools;
  - preservation of reduction steps under PID renaming, and the used PIDs of
    nodes during reduction;
  - confluence of steps of different processes;
  - freshness of PIDs, and decision procedures for the used PIDs;
  - steps of nodes with updated ethers and dead processes;
  - evaluating arrivals later (`chain_arrive_later`).
*)

From CoreErlang.FrameStack Require Export SubstSemanticsLemmas.
From CoreErlang.Concurrent Require Export NodeSemantics.

Import ListNotations.

(** * Lifting steps to nodes *)

(** Sequential reductions can be lifted to the inter-process level as `τ`
    steps. *)
Theorem sequential_to_node :
  forall k fs e fs' e', ⟨fs, e⟩ -[k]-> ⟨fs', e'⟩ ->
    forall O ι eth Π mb links flag,
      (eth, ι ↦ inl (fs, e, mb, links, flag) ∥ Π) -[repeat (τ, ι) k]ₙ->*
      (eth, ι ↦ inl (fs', e', mb, links, flag) ∥ Π) with O.
Proof.
  intros *. intro H. induction H; intros.
  * constructor.
  * simpl. econstructor.
    constructor. constructor. eassumption.
    by left.
    apply IHstep_rt.
Qed.

(** Everything which falls under the `n_other` category can be lifted to
    inter-process level. *)
Theorem process_local_to_node :
  forall p p' l ι, p -⌈l⌉->* p' ->
    Forall (fun a => a = τ \/ a = ε \/ a = ASelf ι) l ->
    forall O eth Π,
      (eth, ι ↦ p ∥ Π) -[map (fun a => (a, ι)) l]ₙ->*
      (eth, ι ↦ p' ∥ Π) with O.
Proof.
  intros *. intro H. induction H; intros.
  * constructor.
  * simpl. inv H1. specialize (IHLabelStar H5 O eth Π). econstructor.
    2: exact IHLabelStar.
    clear H5 H0 IHLabelStar. destruct_or! H4; subst.
    - constructor; auto.
    - constructor; auto.
    - constructor; auto.
Qed.

(** * The reflexive, transitive closure of the node semantics *)

(** The closure is transitive (the action logs are concatenated). *)
Theorem closureNodeSem_trans :
  forall O n n' l, n -[l]ₙ->* n'  with O -> forall n'' l', n' -[l']ₙ->* n''  with O
->
  n -[l ++ l']ₙ->* n''  with O.
Proof.
  intros O n n' l D1; induction D1; intros; simpl.
  * exact H.
  * eapply n_trans. exact H.
    eapply (IHD1 _ _ H0).
Qed.

(** A step remains valid with fewer observed PIDs. *)
Theorem reduce_O_step :
  forall O O' n n' a ι,
    O' ⊆ O ->
    n -[a | ι]ₙ-> n' with O ->
    n -[a | ι]ₙ-> n' with O'.
Proof.
  intros. inv H0; econstructor; try eassumption.
  set_solver.
Qed.

(** A reduction sequence can be split at any point of its action log. *)
Theorem closureNodeSem_trans_rev :
  forall O l n n'' l', n -[l ++ l']ₙ->* n'' with O
->
  exists n', n -[l]ₙ->* n' with O /\ n' -[l']ₙ->* n'' with O.
Proof.
  induction l; simpl; intros.
  * exists n. split; auto. constructor.
  * inversion H; subst. apply IHl in H5 as [n'2 [H5_1 H5_2]].
    exists n'2. split; auto.
    econstructor; eassumption.
Qed.

(** `n -->* n' with O`: `n` reduces to `n'` with `τ` steps only. *)
Definition internals O (n n' : Node) : Prop :=
  exists l, Forall (fun e => e.1 = τ) l /\ n -[l]ₙ->* n' with O.

Notation "n -->* n' 'with' O" := (internals O n n') (at level 50).

(** `-->*` is reflexive. *)
Theorem internals_refl :
  forall O n, n -->* n with O.
Proof.
  intros. exists []. split; auto. constructor.
Qed.

(** `-->*` is transitive. *)
Theorem internals_trans :
  forall O n n' n'', n -->* n' with O -> n' -->* n'' with O
->
  n -->* n'' with O.
Proof.
  intros. destruct H as [l1 [All1 D1]]. destruct H0 as [l2 [All2 D2]].
  exists (l1 ++ l2). split.
  * now apply Forall_app.
  * eapply closureNodeSem_trans; eassumption.
Qed.

(** `n -[* a | ι *]-> n' with O`: `n` reduces to `n'` with a single `a`
    step of `ι`, surrounded by `τ` steps. *)
Definition onlyOne O (a : Action) (ι : PID) (n n''' : Node) :=
  exists n' n'', n -->* n' with O /\ n' -[a|ι]ₙ-> n'' with O /\ n'' -->* n''' with O.

Notation "n -[* a | ι *]-> n' 'with' O" := (onlyOne O a ι n n') (at level 60).

(** * Process pools and ethers *)

(** Process pools are equal if their lookups are equal. *)
Lemma pool_eq : forall Π Π' : ProcessPool,
  (forall ι, Π !! ι = Π' !! ι) -> Π = Π'.
Proof. intros. by apply map_eq. Qed.

(** Ethers are equal if their lookups are equal. *)
Lemma ether_eq : forall eth eth' : Ether,
  (forall ιs ιd, eth !! (ιs, ιd) = eth' !! (ιs, ιd)) -> eth = eth'.
Proof. intros. apply map_eq. by intros []. Qed.

(** Inserting the process which is already associated with the PID does not
    change the pool. *)
Lemma insert_pool_id : forall ι p (Π : ProcessPool), Π !! ι = Some p -> ι ↦ p ∥ Π = Π.
Proof. intros. by apply insert_id. Qed.

(** Inserting a process overwrites the one inserted before with the same
    PID. *)
Lemma insert_pool_insert : forall ι p p' (Π : ProcessPool), ι ↦ p' ∥ ι ↦ p ∥ Π = ι ↦ p' ∥ Π.
Proof. intros. apply insert_insert_eq. Qed.

(** Processes with different PIDs can be inserted in any order. *)
Lemma insert_pool_comm : forall ι ι' p p' (Π : ProcessPool),
  ι <> ι' -> ι ↦ p ∥ ι' ↦ p' ∥ Π = ι' ↦ p' ∥ ι ↦ p ∥ Π.
Proof. intros. by apply insert_insert_ne. Qed.

(** A PID is not used in a pool iff it is neither associated with a process,
    nor used by a process of the pool. *)
Lemma not_isUsedPool_lookup : forall ι Π,
  ¬isUsedPool ι Π <-> Π !! ι = None /\ forall ι' p, Π !! ι' = Some p -> ι ∉ usedPIDsProc p.
Proof.
  intros. unfold isUsedPool. split.
  * intros Hι. split; [|naive_solver]. destruct (Π !! ι); [|done]. naive_solver.
  * naive_solver.
Qed.

(** The PIDs of existing processes are different from the ones which are not
    used in the pool. *)
Lemma lookup_not_isUsedPool : forall ι ι' p Π,
  Π !! ι = Some p -> ¬isUsedPool ι' Π -> ι <> ι'.
Proof. intros * Hp [Hn _]%not_isUsedPool_lookup ->. congruence. Qed.

(** A PID does not appear in an ether iff it is not the source, the target, or
    used in the signals of any of its entries. *)
Lemma not_appearsEther_lookup : forall ι eth,
  ¬appearsEther ι eth <->
  forall ιs ιd l, eth !! (ιs, ιd) = Some l ->
    ι <> ιs /\ ι <> ιd /\ Forall (fun s => ι ∉ usedPIDsSignal s) l.
Proof.
  intros. rewrite appearsEther_alt. setoid_rewrite elem_of_flat_union. split.
  * intros Hι ιs ιd l Hl. rewrite Forall_forall.
    split_and!; [intros ->|intros ->|intros s Hs Hιs]; apply Hι; eauto 10.
  * intros Hall (ιs & ιd & l & Hl & Hι). destruct (Hall _ _ _ Hl) as (Hs & Hd & Hsig).
    rewrite Forall_forall in Hsig. naive_solver.
Qed.

(** Signals with different sources or targets can be popped in any order. *)
Lemma etherPop_etherPop : forall ι1 ι2 ι1' ι2' s s' eth eth1 eth2,
  (ι1, ι2) <> (ι1', ι2') ->
  etherPop ι1 ι2 eth = Some (s, eth1) -> etherPop ι1' ι2' eth = Some (s', eth2) ->
  exists eth3, etherPop ι1' ι2' eth1 = Some (s', eth3) /\ etherPop ι1 ι2 eth2 = Some (s, eth3).
Proof.
  intros * Hne (l & Hl & ->)%etherPop_Some (l' & Hl' & ->)%etherPop_Some.
  exists (<[(ι1', ι2') := l']>(<[(ι1, ι2) := l]>eth)). rewrite !etherPop_Some. split.
  * exists l'. by rewrite lookup_insert_ether, decide_False.
  * exists l. rewrite lookup_insert_ether, decide_False by auto. split; [done|].
    by apply insert_insert_ne.
Qed.

(** * Characterising steps with lookups *)

(** The effect of an action on the ether. *)
Definition etherStep (a : Action) (eth eth' : Ether) : Prop :=
match a with
| ASend ιs ιd s => eth' = etherAdd ιs ιd s eth
| AArrive ιs ιd s => etherPop ιs ιd eth = Some (s, eth')
| _ => eth' = eth
end.

(** The process `ι` can take the action `a`: the PID of the acting process is
    `ι`, if the action contains it. *)
Definition isActor (a : Action) (ι : PID) : Prop :=
match a with
| ASend ι' _ _ | AArrive _ ι' _ | ASelf ι' => ι' = ι
| _ => True
end.

(** The process created by a spawn action taken by `ι`. *)
Definition spawnedProc (a : Action) (ι : PID) : option Process :=
match a with
| ASpawn _ v1 v2 link_flag =>
  match mk_list v2 with
  | Some l =>
    match create_result (IApp v1) l with
    | Some (r, _) => Some (inl ([], r, emptyBox, if link_flag then {[ι]} else ∅, false))
    | None => None
    end
  | None => None
  end
| _ => None
end.

(** A step of a node in terms of lookups: the acting process `ι` takes a
    process-local step, the ether is changed by the action, and if the action
    is a spawn, a new process is added with a fresh PID. This is more
    convenient in proofs than inverting the step, because the pools do not
    have to be split. *)
Lemma step_lookup :
  forall O (eth : Ether) (Π : ProcessPool) a ι (eth' : Ether) (Π' : ProcessPool),
  (eth, Π) -[a | ι]ₙ-> (eth', Π') with O <->
  (exists p p', Π !! ι = Some p /\ p -⌈a⌉-> p' /\ isActor a ι /\ etherStep a eth eth' /\
    match spawnPIDOf a with
    | Some ι' => (ι' ∉ O) /\ ¬isUsedPool ι' Π /\ ¬appearsEther ι' eth /\
        exists p0, spawnedProc a ι = Some p0 /\ Π' = ι' ↦ p0 ∥ ι ↦ p' ∥ Π
    | None => Π' = ι ↦ p' ∥ Π
    end).
Proof.
  intros. split.
  * intros H. inversion H as [| | |? ? ? ? ? l ? ? ? r eff ? Hl HO Hι' He Hr Hs]; subst;
      exists p, p'; rewrite insert_pool_insert, lookup_insert_pool, decide_True by done.
    all: split; [done|]; split; [done|].
    1-2: done.
    - destruct_or!; by subst.
    - cbn [spawnPIDOf isActor etherStep]. unfold spawnedProc. rewrite Hl, Hr. eauto 10.
  * intros (p & p' & Hp & Hstep & Hι & He & HΠ). rewrite <- (insert_pool_id _ _ _ Hp) at 1.
    destruct a; cbn [spawnPIDOf isActor etherStep] in *; subst; try (constructor; by auto).
    destruct HΠ as (HO & HΠ & He & p0 & Hp0 & ->). unfold spawnedProc in Hp0.
    destruct (mk_list t2) as [l|] eqn:Hl; [|done].
    destruct (create_result _ l) as [[r eff]|] eqn:Hr; [|done]. simplify_eq.
    econstructor; try eassumption. by rewrite insert_pool_id.
Qed.

(** The effect of an action on the ether is deterministic. *)
Lemma etherStep_det : forall a eth eth1 eth2,
  etherStep a eth eth1 -> etherStep a eth eth2 -> eth1 = eth2.
Proof. intros. destruct a; simpl in *; congruence. Qed.

(** The effects of the actions of two different processes on the ether can be
    applied in any order. *)
Lemma etherStep_comm : forall a a' ι ι' eth eth1 eth2,
  ι <> ι' -> isActor a ι -> isActor a' ι' ->
  etherStep a eth eth1 -> etherStep a' eth eth2 ->
  exists eth3, etherStep a' eth1 eth3 /\ etherStep a eth2 eth3.
Proof.
  intros a a' ι ι' eth eth1 eth2 Hne Ha Ha' H1 H2.
  destruct a, a'; simpl in *; subst; eauto using etherPop_etherAdd.
  * eexists. split; [done|]. apply etherAdd_swap. congruence.
  * eapply etherPop_etherPop; try eassumption. congruence.
Qed.

(** * Determinism and signal ordering *)

(** The node semantics is deterministic for a given action and process. *)
Lemma concurrent_determinism :
  forall O Π a ι Π', Π -[a | ι]ₙ-> Π' with O -> forall Π'', Π -[a | ι]ₙ-> Π'' with O -> Π' = Π''.
Proof.
  intros O [eth Π] a ι [eth1 Π1] H1 [eth2 Π2] H2.
  apply step_lookup in H1 as (p & p1 & Hp & H1 & _ & He1 & HΠ1), H2 as (p' & p2 & Hp' & H2 & _ & He2 & HΠ2).
  simplify_eq. rewrite (process_local_determinism _ _ _ H1 _ H2) in HΠ1.
  rewrite (etherStep_det _ _ _ _ He1 He2). f_equal.
  destruct (spawnPIDOf a); naive_solver.
Qed.

(** Two non-arrival steps of the same live process have the same actions, up to
    the PID of the acting process and the spawned PID. *)
Lemma living_step_det : forall p a a' p1 p2,
  inl p -⌈a⌉-> p1 -> inl p -⌈a'⌉-> p2 ->
  (forall src dst sig, a  <> AArrive src dst sig) ->
  (forall src dst sig, a' <> AArrive src dst sig) ->
  match a, a' with
  | ASend ιs ιd s, ASend ιs' ιd' s' => ιd = ιd' /\ s = s'
  | ASpawn ι v1 v2 f, ASpawn ι' v1' v2' f' => v1 = v1' /\ v2 = v2' /\ f = f'
  | ASelf _, ASelf _ => True
  | _, _ => a = a'
  end.
Proof.
  intros * H1 H2 Ha Ha'. inv H1; try by destruct (Ha _ _ _ eq_refl).
  all: inv H2; try by destruct (Ha' _ _ _ eq_refl).
  all: try done; try congruence.
  (* a primop or BIF application cannot take a sequential step *)
  all: rename select (⟨_, _⟩ --> ⟨_, _⟩) into Hseq; inv Hseq; simpl in *; by simplify_eq.
Qed.

(** The actions after which the arrival of a signal to the acting process
    can still be evaluated (`arrive_later_local`, `chain_arrive_later`).
    Arrive and ε actions create non-confluent reductions with any other
    reduction of the same process. *)
Definition isChainable (a : Action) : Prop :=
match a with
 | AArrive _ _ _ | ε | ASend _ _ SLink | ASend _ _ SUnlink
 | ASpawn _ _ _ false => False (* normal spaws are not chainable, because
                                  they potentially create a process that
                                  communicates to an observable node, without
                                  killing it on exit arrival *)
 | _ => True
end.

(** If a process can take a chainable step `a` and a signal can arrive to it,
    then the signal can arrive after `a` too. The result is either obtained by
    taking `a` after the arrival, or the arrival terminated the process (the
    process-local version of `chain_arrive_later`). In the latter case, the
    process linked by a `spawn_link` is also notified. *)
Lemma arrive_later_local : forall p a p1 ιs ι s p2,
  p -⌈a⌉-> p1 -> p -⌈AArrive ιs ι s⌉-> p2 -> isChainable a -> spawnPIDOf a <> Some ιs ->
  exists p3, p1 -⌈AArrive ιs ι s⌉-> p3 /\
    (p2 -⌈a⌉-> p3 \/
     exists links reas b, s = SExit reas b /\ p2 = inr links /\
       p3 = inr (match a with
                 | ASpawn ι' _ _ _ =>
                   <[ι' := if decide (b = false /\ reas = VLit "kill"%string)
                           then VLit "killed"%string else reas]>links
                 | _ => links
                 end)).
Proof.
  intros * H1 H2 Ha Hιs. inv H2.
  (* message *)
  * inv H1; simpl in Ha; try done.
    all: eexists; split; [apply p_arrive|left]; try by constructor.
    all: try destruct mb as [? []]; simpl in *; simplify_eq; rewrite <- ?app_assoc.
    all: constructor; simpl; by rewrite <- ?app_assoc.
  (* exit signal - dropped *)
  * inv H1; simpl in Ha; try done.
    all: eexists; split; [apply p_exit_drop|left; by constructor]; set_solver.
  (* exit signal - termination *)
  * assert (reason' = if decide (b = false /\ reason = VLit "kill"%string)
                      then VLit "killed"%string else reason) as Hr. {
      case_decide; naive_solver.
    }
    inv H1; simpl in Ha; try done.
    all: eexists; split; [|right; do 3 eexists; split; [done|]; split; [done|]].
    all: try (by eapply p_exit_terminate); try done.
    setoid_rewrite <- gset_to_gmap_union_singleton. eapply p_exit_terminate.
    destruct H6 as [H6|[(Hf & Hn & Hr & Hb & Hk)|H6]]; [by left| |by right; right].
    right. left. split_and!; try eassumption. intros Hb'%Hb. set_solver.
  (* exit signal - converted *)
  * inv H1; simpl in Ha; try done.
    all: eexists; split; [apply p_exit_convert; set_solver|left]; try by constructor.
    all: try destruct mb as [? []]; simpl in *; simplify_eq; rewrite <- ?app_assoc.
    all: constructor; simpl; by rewrite <- ?app_assoc.
  (* link *)
  * inv H1; simpl in Ha; try done.
    all: eexists; split; [apply p_link_arrived|left]; try by constructor.
    replace ({[ιs]} ∪ ({[ι0]} ∪ links)) with ({[ι0]} ∪ ({[ιs]} ∪ links)) by set_solver. by constructor.
  (* unlink *)
  * inv H1; simpl in Ha; try done.
    all: eexists; split; [apply p_unlink_arrived|left]; try by constructor.
    replace (({[ι0]} ∪ links) ∖ {[ιs]}) with ({[ι0]} ∪ links ∖ {[ιs]}) by set_solver. by constructor.
Qed.

(** If a live process can take a `τ` step and an `a` step, then either
    `a = τ` (and the results are equal), or `a` is a signal arrival, and the
    two steps can be joined (the process-level version of `internal_det`). *)
Lemma internal_equal :
  forall p p', inl p -⌈ τ ⌉-> p' -> forall p'' a, inl p -⌈ a ⌉-> p''
->
  (a = τ /\ p'' = p') \/
  (exists t ι ι', a = AArrive ι ι' t
   /\ exists p''', p' -⌈AArrive ι ι' t⌉-> p''' /\
   (p'' -⌈ τ ⌉-> p''' \/ p'' = p''')).
Proof.
  intros p p' Hp p'' a Ha. destruct a as [|ιs ι s| | | |].
  2: {
    right. exists s, ιs, ι. split; [done|].
    destruct (arrive_later_local _ _ _ _ _ _ _ Hp Ha I ltac:(done))
      as (p3 & H3 & [H|(links & reas & b & -> & -> & ->)]); eauto.
  }
  (* the other actions are determined by the process *)
  all: pose proof (living_step_det _ _ _ _ _ Hp Ha ltac:(done) ltac:(done)); try done.
  left. split; [done|]. by eapply process_local_determinism.
Qed.

(**
  If a <> τ, then a = arrive ι' ι σ, and the derivations with double lines exist:

  n -- ι:τ ----> n'
  |              ∥
  | ι:a          ∥ ι:a
  |              ∥
  v              v
 n'' == ι:τ ===> n'''

    or n'' = n''' (in case an exit signal was delivered)


  If a = τ, then:

  n ---ι:τ-----> n'
  |              |
  | ι:τ         /
  |            /
  v      ==   /
 n''---------

*)
Lemma internal_det :
  forall O n n' n'' ι a, n -[τ | ι]ₙ-> n' with O -> n -[a | ι]ₙ-> n'' with O
->
  (a = τ /\ n''= n') \/ (exists t ι', a = AArrive ι' ι t /\
                                 exists n''', n' -[AArrive ι' ι t | ι]ₙ-> n''' with O /\
                                 (n'' -[τ | ι]ₙ-> n''' with O \/ n'' = n''')).
Proof.
  intros O [eth Π] [eth1 Π1] [eth2 Π2] ι a H1 H2.
  apply step_lookup in H1 as (p & p1 & Hp & H1 & _ & He1 & HΠ1), H2 as (p' & p2 & Hp' & H2 & Hι & He2 & HΠ2).
  simplify_eq. simpl in He1, HΠ1. subst eth1 Π1.
  destruct (internal_is_alive _ _ H1) as [pl ->].
  destruct (internal_equal _ _ H1 _ _ H2) as [[-> ->]|(s & ιs & ι' & -> & p3 & H3 & Hcase)].
  * left. simpl in He2, HΠ2. by subst.
  * simpl in Hι, He2, HΠ2. subst. right. exists s, ιs. split; [done|].
    exists (eth2, ι ↦ p3 ∥ Π). split.
    - apply step_lookup. exists p1, p3. rewrite lookup_insert_pool, decide_True, insert_pool_insert by done. done.
    - destruct Hcase as [Hs| ->]; [left|by right].
      apply step_lookup. exists p2, p3. rewrite lookup_insert_pool, decide_True, insert_pool_insert by done. done.
Qed.

(** Two actions are compatible if a spawn does not use the PID which is
    the target of the other action (send or spawn). *)
Definition compatiblePIDOf (a1 a2 : Action) :=
match a1, a2 with
| ASend _ ι1 _, ASpawn ι2 _ _ _
| ASpawn ι1 _ _ _, ASend _ ι2 _
| ASpawn ι1 _ _ _, ASpawn ι2 _ _ _ => (ι1 <> ι2)%type
| _, _ => True
end.

(** Two actions are either compatible, or one of them spawns a PID `from`,
    such that renaming `from` to different fresh PIDs in the two actions
    makes them compatible. *)
Theorem compatiblePIDOf_options :
  forall a a',
    compatiblePIDOf a a' \/
    (exists from, (Some from = spawnPIDOf a \/ Some from = spawnPIDOf a') /\
      forall to1 to2, to1 ≠ to2 ->
      (to1 ∉ usedPIDsAct a) -> (to1 ∉ usedPIDsAct a') ->
      (to2 ∉ usedPIDsAct a) -> (to2 ∉ usedPIDsAct a') ->
      compatiblePIDOf (renamePIDAct from to1 a) (renamePIDAct from to2 a')).
Proof.
  intros. destruct a, a'; simpl; try by left; intros.
  * right. exists ι. split. by right. intros. renamePIDPID_case_match. set_solver.
  * right. exists ι. split. by left.  intros. renamePIDPID_case_match. set_solver.
  * right. exists ι. split. by left.  intros. renamePIDPID_case_match. set_solver.
Qed.

(** Two actions are either compatible, or for every PID `to` fresh in them,
    renaming the PID spawned by one of the actions to `to` makes them
    compatible. *)
Theorem compatiblePIDOf_options_alt :
  forall a a',
    compatiblePIDOf a a' \/
    forall to, (to ∉ usedPIDsAct a) -> (to ∉ usedPIDsAct a') ->
      (exists from, Some from = spawnPIDOf a /\
        compatiblePIDOf (renamePIDAct from to a) a') \/
      (exists from, Some from = spawnPIDOf a' /\
        compatiblePIDOf a (renamePIDAct from to a')).
Proof.
  intros. destruct a, a'; simpl; try by left; intros.
  * right; intros. right. exists ι. split. reflexivity. renamePIDPID_case_match. set_solver.
  * right; intros. left. exists ι. split. reflexivity. renamePIDPID_case_match. set_solver.
  * right; intros. left. exists ι. split. reflexivity. renamePIDPID_case_match. set_solver.
Qed.

(** If the signal `s` from `ι` to `ι'` does not arrive during a reduction
    sequence, then it stays in the ether, and only signals from the front of
    it can be removed. *)
Lemma no_ether_pop : forall O l Π Π',
  Π -[ l ]ₙ->* Π' with O ->
  forall ι ι' sigs s sigs',
  (AArrive ι ι' s, ι') ∉ l ->
  fst Π !! (ι, ι') = Some (sigs ++ s :: sigs') ->
  exists sigs1 sigs2, fst Π' !! (ι, ι') = Some (sigs1 ++ s :: sigs' ++ sigs2) /\
                      exists sigs1_1, sigs = sigs1_1 ++ sigs1.
Proof.
  intros * H. induction H as [|[eth Π] [eth1 Π1] n2 l a ι0 H _ IH]; intros * Hl Heth; simpl in *.
  * exists sigs, []. rewrite app_nil_r. split; [done|]. by exists [].
  * apply not_elem_of_cons in Hl as [Ha Hl].
    apply step_lookup in H as (_ & _ & _ & _ & Hι & He & _). destruct a; simpl in *; subst; try by apply IH.
    - (* send *)
      destruct (decide ((ι0, receiver) = (ι, ι'))) as [Heq|Hne].
      + destruct (IH ι ι' sigs s (sigs' ++ [t]) Hl) as (sigs1 & sigs2 & Hs & Hsigs).
        { rewrite lookup_etherAdd, decide_True, Heth by done. simpl. by rewrite <- app_assoc. }
        exists sigs1, (t :: sigs2). by rewrite <- app_assoc in Hs.
      + apply IH; [done|]. by rewrite lookup_etherAdd, decide_False.
    - (* arrive *)
      apply etherPop_Some in He as (sigs0 & Hs0 & ->).
      destruct (decide ((sender, ι0) = (ι, ι'))) as [Heq|Hne].
      + injection Heq as -> ->. rewrite Hs0 in Heth. destruct sigs as [|s0 sigs]; simplify_eq/=.
        destruct (IH ι ι' sigs s sigs' Hl) as (sigs1 & sigs2 & Hs & sigs3 & ->).
        { by rewrite lookup_insert_ether, decide_True. }
        exists sigs1, sigs2. split; [done|]. by exists (s0 :: sigs3).
      + apply IH; [done|]. by rewrite lookup_insert_ether, decide_False.
Qed.

(** Signal ordering: if `ι` sends `s1` and then `s2` to `ι'`, then `s2` cannot
    arrive before `s1`. *)
Lemma signal_ordering :
  forall O l Π (ι ι' : PID) s1 s2 Π' Π'' Π''' (NEQ : s1 <> s2),
            Π -[ASend ι ι' s1 | ι]ₙ-> Π' with O ->
            Π' -[ASend ι ι' s2 | ι]ₙ-> Π'' with O ->
            (AArrive ι ι' s1, ι') ∉ l ->
            (forall l, fst Π !! (ι, ι') = Some l -> s1 ∉ l) ->
            (forall l, fst Π !! (ι, ι') = Some l -> s2 ∉ l) ->
            Π'' -[l]ₙ->* Π''' with O ->
            ~exists Σ, Π''' -[AArrive ι ι' s2 | ι']ₙ-> Σ with O.
Proof.
  intros O l [eth Π] ι ι' s1 s2 [eth1 Π1] [eth2 Π2] [eth3 Π3] Hne H1 H2 Hl Hs1 Hs2 Hsteps [[eth4 Π4] H3].
  apply step_lookup in H1 as (_ & _ & _ & _ & _ & He1 & _), H2 as (_ & _ & _ & _ & _ & He2 & _),
    H3 as (_ & _ & _ & _ & _ & He3 & _). simpl in *. subst.
  assert (exists sigs, etherAdd ι ι' s2 (etherAdd ι ι' s1 eth) !! (ι, ι') = Some (sigs ++ [s1; s2]) /\ s2 ∉ sigs)
    as (sigs & Hsigs & Hnotin). {
    exists (default [] (eth !! (ι, ι'))). rewrite !lookup_etherAdd, !decide_True by done.
    simpl. rewrite <- app_assoc. split; [done|]. destruct (eth !! (ι, ι')) eqn:Heth; simpl; [by apply Hs2|set_solver].
  }
  destruct (no_ether_pop _ _ _ _ Hsteps ι ι' sigs s1 [s2] Hl Hsigs) as (sigs1 & sigs2 & Hs & sigs3 & ->).
  apply etherPop_Some in He3 as (sigs4 & Hs4 & _). simpl in Hs. rewrite Hs in Hs4.
  destruct sigs1; simplify_eq/=. set_solver.
Qed.

(** * Spawned PIDs and process lifetime *)

(** The PIDs of an action log are the PIDs of its elements. *)
Lemma PIDsOf_cons : forall f a ι l ι',
  ι' ∈ PIDsOf f ((a, ι) :: l) <-> (f a = Some ι' \/ ι' ∈ PIDsOf f l).
Proof.
  intros. unfold PIDsOf. simpl. rewrite elem_of_app. f_equiv.
  destruct (f a); set_solver.
Qed.

(** The PIDs which are not associated with a process after a step are the ones
    which were not associated with a process before it and are not spawned by
    it. *)
Lemma step_lookup_None : forall O n n' a ι, n -[a | ι]ₙ-> n' with O ->
  forall ι', n'.2 !! ι' = None <-> n.2 !! ι' = None /\ spawnPIDOf a <> Some ι'.
Proof.
  intros * H ι'. inv H; cbn; rewrite !lookup_insert_pool.
  1-2: case_decide; naive_solver.
  * destruct_or!; subst; case_decide; naive_solver.
  * repeat case_decide; naive_solver.
Qed.

(** The version of `step_lookup_None` for reduction sequences. *)
Lemma steps_lookup_None : forall O n n' l, n -[l]ₙ->* n' with O ->
  forall ι, n'.2 !! ι = None <-> n.2 !! ι = None /\ ι ∉ PIDsOf spawnPIDOf l.
Proof.
  intros * H ι. induction H.
  * set_solver.
  * rewrite IHclosureNodeSem, (step_lookup_None _ _ _ _ _ H), PIDsOf_cons. tauto.
Qed.

(** Spawned PIDs are fresh: they are not observed, not used in the pool, and
    do not appear in the ether. *)
Lemma step_spawn_fresh : forall O n n' a ι, n -[a | ι]ₙ-> n' with O ->
  forall ι', spawnPIDOf a = Some ι' ->
  (ι' ∉ O) /\ ¬isUsedPool ι' n.2 /\ ¬appearsEther ι' n.1.
Proof.
  intros * H ι' Ha. inv H; cbn in *; simplify_eq; [|done].
  destruct_or!; by subst.
Qed.

(** The PIDs which are not spawned during a reduction sequence are
    associated with a process after the sequence iff they were associated
    before. *)
Lemma no_spawn_included :
  forall O l n n', n -[l]ₙ->* n' with O ->
    forall ι, ι ∉ (PIDsOf spawnPIDOf l) ->
      n.2 !! ι = None <-> n'.2 !! ι = None.
Proof.
  intros * H ι Hι. rewrite (steps_lookup_None _ _ _ _ H). tauto.
Qed.

(** If a PID is not associated with any process after a reduction sequence,
    then it was not spawned during the sequence. *)
Lemma no_spawn_included_2 :
  forall O l n n', n -[l]ₙ->* n' with O ->
    forall ι, n'.2 !! ι = None ->
    ι ∉ (PIDsOf spawnPIDOf l).
Proof.
  intros * H ι Hι. by apply (steps_lookup_None _ _ _ _ H) in Hι as [_ Hι].
Qed.

(** Case-splits on whether the PID looked up in a process pool is the one
    inserted last (`ι0 ↦ _ ∥ _`), in the goal or in a hypothesis. *)
(* TODO: generalize *)
Ltac processpool_destruct :=
match goal with
| [H : (?ι0 ↦ _ ∥ _) !! ?ι = _ |- _] =>
  simpl in *; destruct (decide (ι0 = ι)); subst; [
    setoid_rewrite lookup_insert in H; try destruct_decide_eq
  |
    setoid_rewrite lookup_insert_ne in H; auto
  ]
| [|- (?ι0 ↦ _ ∥ _) !! ?ι = _] =>
  simpl in *; destruct (decide (ι0 = ι)); subst; [
    setoid_rewrite lookup_insert; try destruct_decide_eq
  |
    setoid_rewrite lookup_insert_ne; auto
  ]
| [H : (?ι0 ↦ _ ∥ _) !! ?ι ≠ _ |- _] =>
  simpl in *; destruct (decide (ι0 = ι)); subst; [
    setoid_rewrite lookup_insert in H; try destruct_decide_eq
  |
    setoid_rewrite lookup_insert_ne in H; auto
  ]
| [|- (?ι0 ↦ _ ∥ _) !! ?ι ≠ _] =>
  simpl in *; destruct (decide (ι0 = ι)); subst; [
    setoid_rewrite lookup_insert; try destruct_decide_eq
  |
    setoid_rewrite lookup_insert_ne; auto
  ]
end.

(** If a PID is not associated with any process after a reduction sequence,
    then it was not associated with any process before the sequence
    either. *)
Lemma processes_dont_die_None :
  forall O l n n', n -[l]ₙ->* n' with O ->
    forall ι, n'.2 !! ι = None -> n.2 !! ι = None.
Proof.
  intros * H ι Hι. by apply (steps_lookup_None _ _ _ _ H) in Hι as [Hι _].
Qed.

(** Processes are never removed from the pool (dead processes remain as
    `inr`). *)
Lemma processes_dont_die :
  forall O n n' l, n -[l]ₙ->* n' with O ->
    forall ι, n.2 !! ι <> None -> n'.2 !! ι <> None.
Proof.
  intros * H ι Hι Hn. by apply Hι, (processes_dont_die_None _ _ _ _ H).
Qed.

(** The previous property, phrased slightly differently: if a PID is
    associated with a process before a reduction sequence, then it is
    associated with some (possibly changed) process after it. *)
Corollary processes_dont_die_Some :
  forall O n n' l, n -[l]ₙ->* n' with O ->
    forall ι p, n.2 !! ι = Some p -> exists p', n'.2 !! ι = Some p'.
Proof.
  intros * H ι p Hp. apply not_eq_None_Some, (processes_dont_die _ _ _ _ H). by rewrite Hp.
Qed.

(** The PIDs of existing processes are not spawned. *)
Lemma no_spawn_on_Some :
  forall O n n' l, n -[l]ₙ->* n' with O ->
    forall ι, n.2 !! ι <> None ->
      ι ∉ (PIDsOf spawnPIDOf l).
Proof.
  intros * H ι. induction H as [|n n1 n2 a ι0 l H _ IH]; intros Hι; [set_solver|].
  intros [Ha|Hl]%PIDsOf_cons.
  * apply (step_spawn_fresh _ _ _ _ _ H) in Ha as (_ & Hu & _). apply Hu. by left.
  * revert Hl. apply IH. rewrite (step_lookup_None _ _ _ _ _ H). tauto.
Qed.

(** The PIDs targeted in the ether after a step are the ones which were
    targeted before it, and the target of the send. *)
Lemma step_isTargetedEther : forall O n n' a ι, n -[a | ι]ₙ-> n' with O ->
  forall ι', isTargetedEther ι' n'.1 <-> isTargetedEther ι' n.1 \/ sendPIDOf a = Some ι'.
Proof.
  intros * H ι'. inv H; cbn.
  * rewrite isTargetedEther_etherAdd_iff. naive_solver.
  * rewrite (isTargetedEther_etherPop_iff _ _ _ _ _ _ H0). naive_solver.
  * destruct_or!; subst; naive_solver.
  * naive_solver.
Qed.

(** The version of `step_isTargetedEther` for reduction sequences. *)
Lemma steps_isTargetedEther : forall O n n' l, n -[l]ₙ->* n' with O ->
  forall ι, isTargetedEther ι n'.1 <-> isTargetedEther ι n.1 \/ ι ∈ PIDsOf sendPIDOf l.
Proof.
  intros * H ι. induction H.
  * set_solver.
  * rewrite IHclosureNodeSem, (step_isTargetedEther _ _ _ _ _ H), PIDsOf_cons. tauto.
Qed.

(** The PIDs targeted in the ether are not spawned. *)
Lemma isTargetedEther_no_spawn :
  forall O n n' l, n -[l]ₙ->* n' with O ->
    forall ι, isTargetedEther ι n.1 ->
      ι ∉ (PIDsOf spawnPIDOf l).
Proof.
  intros * H ι. induction H as [|n n1 n2 a ι0 l H _ IH]; intros Hι; [set_solver|].
  intros [Ha|Hl]%PIDsOf_cons.
  * apply (step_spawn_fresh _ _ _ _ _ H) in Ha as (_ & _ & He). apply He. by left.
  * revert Hl. apply IH, (step_isTargetedEther _ _ _ _ _ H). by left.
Qed.

(** Observed PIDs are not spawned. *)
Lemma no_spawn_on_O :
  forall O n n' l, n -[l]ₙ->* n' with O ->
    forall ι, ι ∈ O ->
      ι ∉ (PIDsOf spawnPIDOf l).
Proof.
  intros * H ι Hι. induction H as [|n n1 n2 a ι0 l H _ IH]; [set_solver|].
  intros [Ha|Hl]%PIDsOf_cons; [|done].
  by apply (step_spawn_fresh _ _ _ _ _ H) in Ha as [HO _].
Qed.

(** * Untaken PIDs *)

(** A PID is untaken if it is not associated with a process, but it is
    targeted in the ether. *)
Definition isUntaken (ι : PID) (n : Node) : Prop :=
  n.2 !! ι = None /\ isTargetedEther ι n.1.

(** Steps preserve untaken PIDs. *)
Theorem compatibility_of_reduction :
  forall O n n' a ι, n -[a | ι]ₙ-> n' with O ->
    forall ι, isUntaken ι n ->
      isUntaken ι n'.
Proof.
  intros * H ι' [Hn Ht]. split.
  * apply (step_lookup_None _ _ _ _ _ H). split; [done|]. intros Ha.
    apply (step_spawn_fresh _ _ _ _ _ H) in Ha as (_ & _ & He). apply He. by left.
  * apply (step_isTargetedEther _ _ _ _ _ H). by left.
Qed.

(** Reduction sequences preserve untaken PIDs. *)
Corollary compatibility_of_reductions :
   forall O n n' l, n -[l]ₙ->* n' with O ->
    forall ι, isUntaken ι n ->
      isUntaken ι n'.
Proof.
  intros * H ι. induction H; [done|]. intros Hι.
  by eapply IHclosureNodeSem, compatibility_of_reduction.
Qed.

(** If a PID is untaken after a step, then either it was untaken before the
    step as well, or the step sent the first signal to it. *)
Theorem compatibility_of_reduction_rev :
  forall O n n' a ι, n -[a | ι]ₙ-> n' with O ->
    forall ι,
      isUntaken ι n' ->
      isUntaken ι n \/
      (sendPIDOf a = Some ι /\ ~isTargetedEther ι n.1 /\ n.2 !! ι = None).
Proof.
  intros * H ι' [[Hn _]%(step_lookup_None _ _ _ _ _ H) Ht%(step_isTargetedEther _ _ _ _ _ H)].
  unfold isUntaken. destruct (isTargetedEther_dec ι' n.1); tauto.
Qed.

(** If a PID is untaken after a reduction sequence, then either it was
    untaken before the sequence as well, or a signal was sent to it during
    the sequence. *)
Corollary compatibility_of_reductions_rev :
   forall O l n n', n -[l]ₙ->* n' with O ->
    forall ι,
      isUntaken ι n' ->
      isUntaken ι n \/
      (ι ∈ (PIDsOf sendPIDOf l) /\ ~isTargetedEther ι n.1 /\ n.2 !! ι = None).
Proof.
  intros * H ι [[Hn _]%(steps_lookup_None _ _ _ _ H) Ht%(steps_isTargetedEther _ _ _ _ H)].
  unfold isUntaken. destruct (isTargetedEther_dec ι n.1); tauto.
Qed.

(** Spawned PIDs are associated with processes. *)
Lemma included_spawn :
  forall O (l : list (Action * PID)) (n n' : Node),
  n -[ l ]ₙ->* n' with O ->
    forall ι : PID, ι ∈ (PIDsOf spawnPIDOf l) ->
      n'.2 !! ι <> None.
Proof.
  intros * H ι Hι Hn. by apply (no_spawn_included_2 _ _ _ _ H) in Hn.
Qed.

(** The target of a send is targeted in the ether after the reduction
    sequence. *)
Lemma isUsedEther_after_send :
  forall O n n' l, n -[l]ₙ->* n' with O ->
    forall ι,
      ι ∈ (PIDsOf sendPIDOf l) ->
      isTargetedEther ι n'.1.
Proof.
  intros * H ι Hι. apply (steps_isTargetedEther _ _ _ _ H). by right.
Qed.

(* Definition comp_pool (Π₁ Π₂ : ProcessPool) : ProcessPool :=
  union Π₁ Π₂. *)

(* Definition comp_ether (e1 e2 : Ether) : Ether :=
  fun ι₁ ι₂ => e1 ι₁ ι₂ ++ e2 ι₁ ι₂.

Definition comp_node (n1 n2 : Node) : Node :=
  (comp_ether n1.1 n2.1, comp_pool n1.2 n2.2).

Notation "n1 ∥∥ n2" := (comp_pool n1 n2) (at level 32, right associativity).

Theorem etherAdd_comp : (* This does not hold *)
  forall eth1 eth2 (ι1 ι2 : PID) (s : Signal),
    comp_ether (etherAdd ι1 ι2 s eth1) eth2 =
    etherAdd ι1 ι2 s (comp_ether eth1 eth2).
Proof.
  intros. unfold etherAdd, comp_ether.
  extensionality source. extensionality dest. unfold update.
  repeat break_match_goal;simpl; eqb_to_eq; auto.
Abort. *)

(* Theorem etherPop_comp :
  forall eth1 eth2 ether' (ι1 ι2 : PID) (s : Signal),
    etherPop ι1 ι2 eth1 = Some (s, ether') ->
    etherPop ι1 ι2 (comp_ether eth1 eth2) = Some (s, comp_ether ether' eth2).
Proof.

Abort. *)

(** `preCompatibleNodes O n1 n2`: the observed PIDs untaken in `n1` are
    untaken in `n2` too. *)
Definition preCompatibleNodes (O : gset PID) (n1 n2 : Node) : Prop :=
  forall ι, ι ∈ O ->
    isUntaken ι n1 -> isUntaken ι n2.

(** `preCompatibleNodes` is transitive. *)
Lemma preCompatibleNodes_trans :
  forall O n1 n2 n3, preCompatibleNodes O n1 n2 -> preCompatibleNodes O n2 n3 ->
    preCompatibleNodes O n1 n3.
Proof.
  unfold preCompatibleNodes. intros.
  apply H in H2; auto.
Qed.

(** `preCompatibleNodes` is reflexive. *)
Lemma preCompatibleNodes_refl :
  forall O n, preCompatibleNodes O n n.
Proof.
  intros. intros ???. assumption.
Qed.

(** * Composition of process pools *)

(** Inserting a process commutes with the union of pools. *)
Corollary par_comp_assoc_pool (Π1 Π2 : ProcessPool) (ι : PID) (p : Process) :
  (ι ↦ p ∥ Π1) ∪ Π2 = ι ↦ p ∥ (Π1 ∪ Π2).
Proof.
  now setoid_rewrite insert_union_l.
Qed.

(** Inserting a process into the right pool commutes with the union, if its
    PID is not in the left pool. *)
Lemma par_comp_assoc_pool_r (Π1 Π2 : ProcessPool) (ι : PID) (p : Process) :
  Π1 !! ι = None -> Π1 ∪ (ι ↦ p ∥ Π2) = ι ↦ p ∥ (Π1 ∪ Π2).
Proof.
  intros. symmetry. by apply insert_union_r.
Qed.

(** A PID used in the union of two pools is used in one of them. *)
Theorem isUsedPool_union_1 :
  forall Π Π' ι, isUsedPool ι (Π ∪ Π') -> isUsedPool ι Π \/ isUsedPool ι Π'.
Proof.
  intros * [Hι|(ι' & p & [Hp|[_ Hp]]%lookup_union_Some_raw & Hι)].
  * destruct (Π !! ι) eqn:Hp; [left; left; by rewrite Hp|]. right. left. intros Hp'.
    apply Hι. by apply lookup_union_None.
  * left. right. eauto.
  * right. right. eauto.
Qed.

(** A step is preserved by extending the pool on the right, if the spawned
    PID is not used in the extension. *)
Theorem reduction_is_preserved_by_comp_l :
  forall O Π Π' ether ether' a ι,
    (ether, Π) -[a | ι]ₙ-> (ether', Π') with O ->
    forall (Π2 : ProcessPool),
      (forall ι, spawnPIDOf a = Some ι -> ¬ isUsedPool ι Π2) ->
      (ether, Π ∪ Π2) -[a | ι]ₙ-> (ether', Π' ∪ Π2) with O.
Proof.
  intros * (p & p' & Hp & H & Hι & He & HΠ)%step_lookup Π2 Hspawn.
  apply step_lookup. exists p, p'. split_and!; try done.
  * by apply lookup_union_Some_l.
  * destruct (spawnPIDOf a) as [ι'|].
    - destruct HΠ as (HO & HΠ & He' & p0 & Hp0 & ->). split_and!; try done.
      + intros [|]%isUsedPool_union_1; [done|by eapply Hspawn].
      + exists p0. split; [done|]. by rewrite !par_comp_assoc_pool.
    - subst. by rewrite par_comp_assoc_pool.
Qed.

(*
TODO: strengthen premise 'dom Π2 ⊆ O' to 'PIDsOf Π2 ⊆ O'
Theorem reduction_is_preserved_by_comp_l_with_O :
  forall O Π Π' ether ether' a ι,
    (ether, Π) -[a | ι]ₙ-> (ether', Π') with O ->
    forall (Π2 : ProcessPool),
      dom Π2 ⊆ O ->
      (ether, Π ∪ Π2) -[a | ι]ₙ-> (ether', Π' ∪ Π2) with O.
Proof.
  intros. inv H; cbn.
  * do 2 rewrite par_comp_assoc_pool. now apply n_send.
  * do 2 rewrite par_comp_assoc_pool. now apply n_arrive.
  * do 2 rewrite par_comp_assoc_pool. now apply n_other.
  * do 3 rewrite par_comp_assoc_pool. econstructor; eauto.
    intro. apply isUsedPool_insert_1 in H. destruct_or!.
    - setoid_rewrite delete_union in H.
      apply isUsedPool_union_1 in H. destruct H.
      + apply H7. apply isUsedPool_insert_2. by left.
      +
    -
    -
    (* set_solver. *)
Abort.

Corollary reductions_are_preserved_by_comp_l_with_O :
  forall O Π Π' ether ether' l,
    (ether, Π) -[l]ₙ->* (ether', Π') with O ->
    forall (Π2 : ProcessPool),
      dom Π2 ⊆ O ->
      (ether, Π ∪ Π2) -[l]ₙ->* (ether', Π' ∪ Π2) with O.
Proof.
  intros ???????. dependent induction H; intros.
  * constructor.
  * destruct n'. specialize (IHclosureNodeSem _ _ _ _ JMeq_refl JMeq_refl).
    eapply reduction_is_preserved_by_comp_l_with_O with (Π2 := Π2) in H.
    2: { assumption. }
    econstructor; eauto.
Qed.

Theorem reduction_is_preserved_by_comp_r_with_O :
  forall O Π Π' ether ether' a ι,
    (ether, Π) -[a | ι]ₙ-> (ether', Π') with O ->
    forall (Π2 : ProcessPool),
      ι ∉ dom Π2 ->
      dom Π2 ⊆ O ->
      (ether, Π2 ∪ Π) -[a | ι]ₙ-> (ether', Π2 ∪ Π') with O.
Proof.
  intros. inv H; cbn.
  * setoid_rewrite <- insert_union_r.
    2-3: now apply not_elem_of_dom. now apply n_send.
  * setoid_rewrite <- insert_union_r.
    2-3: now apply not_elem_of_dom. now apply n_arrive.
  * setoid_rewrite <- insert_union_r.
    2-3: now apply not_elem_of_dom. now apply n_other.
  * setoid_rewrite <- insert_union_r. setoid_rewrite <- insert_union_r.
    2-4: try now apply not_elem_of_dom.
    2: { apply not_elem_of_dom. set_solver. }
    econstructor; eauto.
    admit. (* TODO: technical, create not_isUsedPool_insert_2! *)
Abort.

Corollary reductions_are_preserved_by_comp_r_with_O :
  forall O Π Π' ether ether' l,
    (ether, Π) -[l]ₙ->* (ether', Π') with O ->
    forall (Π2 : ProcessPool),
      (forall ι, ι  ∈ (map snd l) -> ¬isUsedPool ι Π2) ->
      dom Π2 ⊆ O ->
      (ether, Π2 ∪ Π) -[l]ₙ->* (ether', Π2 ∪ Π') with O.
Proof.
  intros ????????. dependent induction H; intros.
  * constructor.
  * destruct n'. specialize (IHclosureNodeSem _ _ _ _ JMeq_refl JMeq_refl).
    eapply reduction_is_preserved_by_comp_r_with_O with (Π2 := Π2) in H.
    2: {
      intro. apply (H1 ι). set_solver.
      left. intro. by apply not_elem_of_dom in H4.
    }
    2: { assumption. }
    econstructor; eauto.
    apply IHclosureNodeSem.
    intros. apply H1. cbn. now right.
    intros. apply H2.
Qed.

*)

(** Reduction sequences are preserved by extending the pool on the right, if
    the spawned PIDs are not used in the extension. *)
Corollary reductions_are_preserved_by_comp_l :
  forall O Π Π' ether ether' l,
    (ether, Π) -[l]ₙ->* (ether', Π') with O ->
    forall (Π2 : ProcessPool),
      (forall ι, ι ∈ (PIDsOf spawnPIDOf l) -> ¬isUsedPool ι Π2) ->
      (ether, Π ∪ Π2) -[l]ₙ->* (ether', Π' ∪ Π2) with O.
Proof.
  intros. revert Π Π' ether ether' H Π2 H0. induction l; simpl; intros.
  {
    inv H. constructor.
  }
  {
    inv H. destruct n'. eapply IHl in H6.
    2: {
      intros. apply H0. set_solver.
    }
    econstructor. 2: eassumption.
    simpl in *. clear H6.
    apply reduction_is_preserved_by_comp_l; try assumption.
    intros. apply H0.
    rewrite H. set_solver.
  }
Qed.

(** A step is preserved by extending the pool on the left, if the acting
    process is not in the extension, and the spawned PID is not used in
    it. *)
Theorem reduction_is_preserved_by_comp_r :
  forall O Π Π' ether ether' a ι,
    (ether, Π) -[a | ι]ₙ-> (ether', Π') with O ->
    forall (Π2 : ProcessPool),
      ι ∉ dom Π2 ->
      (forall ι, spawnPIDOf a = Some ι -> ¬isUsedPool ι Π2) ->
      (ether, Π2 ∪ Π) -[a | ι]ₙ-> (ether', Π2 ∪ Π') with O.
Proof.
  intros * (p & p' & Hp & H & Hι & He & HΠ)%step_lookup Π2 HιΠ%not_elem_of_dom Hspawn.
  apply step_lookup. exists p, p'. split_and!; try done.
  * apply lookup_union_Some_raw. auto.
  * destruct (spawnPIDOf a) as [ι'|].
    - destruct HΠ as (HO & HΠ & He' & p0 & Hp0 & ->). specialize (Hspawn _ eq_refl). split_and!; try done.
      + by intros [|]%isUsedPool_union_1.
      + exists p0. split; [done|]. apply not_isUsedPool_lookup in Hspawn as [Hι' _].
        by rewrite !par_comp_assoc_pool_r.
    - subst. by rewrite par_comp_assoc_pool_r.
Qed.

(** Reduction sequences are preserved by extending the pool on the left, if
    the acting processes are not in the extension, and the spawned PIDs are
    not used in it. *)
Corollary reductions_are_preserved_by_comp_r :
  forall O Π Π' ether ether' l,
    (ether, Π) -[l]ₙ->* (ether', Π') with O ->
    forall (Π2 : ProcessPool),
      (forall ι, ι ∈ (map snd l) -> ι ∉ dom Π2) ->
      (forall ι, ι ∈ (PIDsOf spawnPIDOf l) -> ¬isUsedPool ι Π2) ->
      (ether, Π2 ∪ Π) -[l]ₙ->* (ether', Π2 ∪ Π') with O.
Proof.
  intros. revert Π Π' ether ether' H Π2 H0 H1. induction l; simpl; intros.
  {
    inv H. constructor.
  }
  {
    inv H. destruct n'. eapply IHl in H7.
    2: {
      intros. apply H0. set_solver.
    }
    2: {
      intros. apply H1. set_solver.
    }
    econstructor. 2: eassumption.
    simpl in *. clear H7.
    apply reduction_is_preserved_by_comp_r; try assumption.
    * intros. apply H0. set_solver.
    * intros. apply H1. rewrite H. set_solver.
  }
Qed.

(** * PID renaming in nodes *)

(** Lookup in a renamed process pool. *)
Lemma lookup_renamePIDPool : forall p p' Π ι,
  Π .[p ⇔ p']ₚₚ !! ι = renamePIDProc p p' <$> Π !! renamePIDPID_sym p p' ι.
Proof.
  intros. rewrite <- (renamePIDPID_sym_invol p p' ι) at 1.
  unfold renamePIDPool. setoid_rewrite lookup_kmap; auto. apply lookup_fmap.
Qed.

(** Lookup in a renamed ether. *)
Lemma lookup_renamePIDEther : forall p p' eth ιs ιd,
  eth .[p ⇔ p']ₑ !! (ιs, ιd) =
  map (renamePIDSignal p p') <$> eth !! (renamePIDPID_sym p p' ιs, renamePIDPID_sym p p' ιd).
Proof.
  intros. rewrite <- (renamePIDPID_sym_invol p p' ιs), <- (renamePIDPID_sym_invol p p' ιd) at 1.
  unfold renamePIDEther.
  setoid_rewrite (lookup_kmap (prod_map _ _) _ (_, _)); auto. apply lookup_fmap.
Qed.

(** PID renaming commutes with inserting a process into a pool. *)
Lemma pool_insert_renamePID :
  forall prs ι p from to,
  (ι ↦ p ∥ prs) .[ from ⇔ to ]ₚₚ =
  renamePIDPID_sym from to ι ↦ renamePIDProc from to p ∥ prs .[from ⇔ to]ₚₚ.
Proof.
  intros. unfold renamePIDPool.
  setoid_rewrite <- kmap_insert; auto.
  f_equal. by setoid_rewrite fmap_insert.
Qed.

(** PID renaming commutes with inserting an entry into the ether. *)
Lemma ether_insert_renamePID : forall eth ιs ιd l from to,
  (<[(ιs, ιd) := l]>eth : Ether) .[ from ⇔ to ]ₑ =
  <[(renamePIDPID_sym from to ιs, renamePIDPID_sym from to ιd) := map (renamePIDSignal from to) l]>
    (eth .[ from ⇔ to ]ₑ).
Proof.
  intros. unfold renamePIDEther. setoid_rewrite fmap_insert. by setoid_rewrite kmap_insert; auto.
Qed.

(** PID renaming commutes with adding a signal to the ether. *)
Lemma etherAdd_renamePID :
  forall ιs ιd s from to eth,
    renamePIDEther from to (etherAdd ιs ιd s eth) =
    etherAdd (renamePIDPID_sym from to ιs) (renamePIDPID_sym from to ιd) (renamePIDSignal from to s) (renamePIDEther from to eth).
Proof.
  intros. unfold etherAdd. rewrite lookup_renamePIDEther, !renamePIDPID_sym_invol.
  case_match; simpl; rewrite ether_insert_renamePID; by rewrite ?map_app.
Qed.

(** PID renaming commutes with popping a signal from the ether. *)
Lemma etherPop_renamePID :
  forall eth ιs ιd from to,
  fmap (prod_map (renamePIDSignal from to) (renamePIDEther from to)) (etherPop ιs ιd eth)
  = etherPop (renamePIDPID_sym from to ιs) (renamePIDPID_sym from to ιd) eth .[ from ⇔ to ]ₑ.
Proof.
  intros. unfold etherPop. rewrite lookup_renamePIDEther, !renamePIDPID_sym_invol.
  destruct (eth !! (ιs, ιd)) as [[|s l]|]; simpl; try done.
  by rewrite ether_insert_renamePID.
Qed.

(** A PID is targeted in the ether iff its swapped version is targeted in
    the renamed ether. *)
Lemma isTargetedEther_renamePID :
  forall ι eth from to,
    isTargetedEther ι eth <-> isTargetedEther (renamePIDPID_sym from to ι) (renamePIDEther from to eth).
Proof.
  intros. unfold isTargetedEther. setoid_rewrite lookup_renamePIDEther.
  rewrite renamePIDPID_sym_invol. split.
  * intros (ιs & l & Hl). exists (renamePIDPID_sym from to ιs).
    rewrite renamePIDPID_sym_invol, Hl. by eexists.
  * intros (ιs & l & (l' & Hl & _)%fmap_Some). eauto.
Qed.

(** `p` is targeted in the ether iff `p'` is targeted after swapping
    them. *)
Lemma isTargetedEther_rename_new :
  forall p p' eth, isTargetedEther p eth <-> isTargetedEther p' (renamePIDEther p p' eth).
Proof.
  intros. rewrite (isTargetedEther_renamePID p eth p p'). by rewrite renamePIDPID_sym_1.
Qed.

(** `p'` is targeted in the ether iff `p` is targeted after swapping
    them. *)
Lemma isTargetedEther_rename_old :
  forall p p' eth, isTargetedEther p' eth <-> isTargetedEther p (renamePIDEther p p' eth).
Proof.
  intros. rewrite (isTargetedEther_renamePID p' eth p p'). by rewrite renamePIDPID_sym_r.
Qed.

(** PID renaming does not change whether other PIDs are targeted in the
    ether. *)
Lemma isTargetedEther_rename_neq :
  forall ι p p' eth,
    ι <> p -> ι <> p' ->
    isTargetedEther ι eth <-> isTargetedEther ι (renamePIDEther p p' eth).
Proof.
  intros. rewrite (isTargetedEther_renamePID ι eth p p'). by rewrite renamePIDPID_sym_other.
Qed.

(** Renaming a PID to itself leaves an ether unchanged. *)
Corollary renamePID_id_ether :
  forall eth p, renamePIDEther p p eth = eth.
Proof.
  intros. apply ether_eq. intros ιs ιd. rewrite lookup_renamePIDEther, !renamePIDPID_sym_id.
  destruct (eth !! _) as [l|]; simpl; [|done]. f_equal.
  rewrite <- (map_id l) at 2. apply map_ext. intros. apply renamePID_id_sig.
Qed.

(** Renaming a PID to itself leaves a pool unchanged. *)
Corollary renamePID_id_pool :
  forall Π p, renamePIDPool p p Π = Π.
Proof.
  intros. apply pool_eq. intros ι. rewrite lookup_renamePIDPool, renamePIDPID_sym_id.
  destruct (Π !! ι); simpl; by rewrite ?renamePID_id_proc.
Qed.

(** Renaming between PIDs that do not appear in an ether leaves it
    unchanged. *)
Corollary does_not_appear_renamePID_ether :
  forall eth p p', ¬ appearsEther p eth -> ¬ appearsEther p' eth ->
    renamePIDEther p p' eth = eth.
Proof.
  intros eth p p' Hp Hp'. rewrite not_appearsEther_lookup in Hp, Hp'.
  apply ether_eq. intros ιs ιd. apply option_eq. intros l. rewrite lookup_renamePIDEther, fmap_Some.
  split.
  * intros (l' & Hl & ->).
    destruct (Hp _ _ _ Hl) as (Hs & Hd & Hsig), (Hp' _ _ _ Hl) as (Hs' & Hd' & _).
    rewrite (map_id_Forall _ _ _ Hsig) by (intros; by apply isNotUsed_renamePID_sig).
    revert Hl. unfold renamePIDPID_sym in *. repeat case_match; eqb_to_eq; congruence.
  * intros Hl. destruct (Hp _ _ _ Hl) as (Hs & Hd & Hsig), (Hp' _ _ _ Hl) as (Hs' & Hd' & _).
    exists l. rewrite !renamePIDPID_sym_other by auto. split; [done|]. symmetry.
    apply (map_id_Forall _ _ _ Hsig). intros; by apply isNotUsed_renamePID_sig.
Qed.

(** Renaming between PIDs that are not used in a pool leaves it
    unchanged. *)
Corollary isNotUsed_renamePID_pool :
  forall Π p p', ¬ isUsedPool p Π -> ¬ isUsedPool p' Π ->
    renamePIDPool p p' Π = Π.
Proof.
  intros Π p p' [Hp HΠp]%not_isUsedPool_lookup [Hp' HΠp']%not_isUsedPool_lookup.
  apply pool_eq. intros ι. rewrite lookup_renamePIDPool.
  destruct (decide (ι = p)) as [->|Hne]; [|destruct (decide (ι = p')) as [->|Hne']].
  * rewrite renamePIDPID_sym_1, Hp, Hp'. done.
  * rewrite renamePIDPID_sym_r, Hp, Hp'. done.
  * rewrite renamePIDPID_sym_other by auto. destruct (Π !! ι) eqn:Hι; simpl; [|done].
    f_equal. apply isNotUsed_renamePID_proc; eauto.
Qed.

(** PID renaming does not change whether other PIDs are used by a process. *)
Lemma elem_of_usedPIDsProc_rename_neq : forall p ι from to,
  ι <> from -> ι <> to ->
  ι ∈ usedPIDsProc (renamePIDProc from to p) <-> ι ∈ usedPIDsProc p.
Proof.
  intros [p|d] ι from to Hf Ht.
  * rewrite usedPIDsLiveProc_rename. destruct decide; set_solver.
  * symmetry. by apply usedPIDsDeadProc_rename_neq.
Qed.

(** If a process uses `from`, then the renamed process uses `to`. *)
Lemma elem_of_usedPIDsProc_rename_new : forall p from to,
  from ∈ usedPIDsProc p -> to ∈ usedPIDsProc (renamePIDProc from to p).
Proof.
  intros [p|d] from to Hf.
  * rewrite usedPIDsLiveProc_rename, decide_True by done. set_solver.
  * by apply usedPIDsDeadProc_rename_new.
Qed.

(** If the renamed PID `from` is used by the renamed process, then the new PID
    `to` was used by the original one. *)
Lemma elem_of_usedPIDsProc_rename_old : forall p from to, from <> to ->
  from ∈ usedPIDsProc (renamePIDProc from to p) -> to ∈ usedPIDsProc p.
Proof.
  intros [p|d] from to Hne Hf.
  * rewrite usedPIDsLiveProc_rename in Hf. destruct decide; set_solver.
  * by apply usedPIDsDeadProc_rename_old in Hf.
Qed.

(** The PIDs used in a renamed pool. *)
Lemma isUsedPool_renamePIDPool : forall ι from to Π,
  isUsedPool ι (Π .[from ⇔ to]ₚₚ) <->
  Π !! renamePIDPID_sym from to ι <> None \/
  exists ι' p, Π !! ι' = Some p /\ ι ∈ usedPIDsProc (renamePIDProc from to p).
Proof.
  intros. unfold isUsedPool. setoid_rewrite lookup_renamePIDPool. f_equiv.
  * by rewrite fmap_None.
  * split.
    - intros (ι' & p & (q & Hq & ->)%fmap_Some & Hι). eauto.
    - intros (ι' & p & Hp & Hι). exists (renamePIDPID_sym from to ι'), (renamePIDProc from to p).
      by rewrite renamePIDPID_sym_invol, Hp.
Qed.

(** PID renaming does not change whether other PIDs are used in a pool. *)
Lemma isUsedPool_rename_neq :
  ∀ (ι p p' : PID) (Π : ProcessPool),
    ι ≠ p → ι ≠ p' → isUsedPool ι Π ↔ isUsedPool ι Π .[ p ⇔ p' ]ₚₚ.
Proof.
  intros. rewrite isUsedPool_renamePIDPool, renamePIDPID_sym_other by auto.
  by setoid_rewrite elem_of_usedPIDsProc_rename_neq.
Qed.

(** If the renamed PID `p` is used in the renamed pool, then the new PID
    `p'` was used in the original pool. *)
Lemma isUsedPool_rename_old :
  ∀ (p p' : PID) (Π : ProcessPool),
    isUsedPool p Π .[ p ⇔ p' ]ₚₚ -> isUsedPool p' Π .
Proof.
  intros p p' Π. destruct (decide (p = p')) as [->|Hne]; [by rewrite renamePID_id_pool|].
  rewrite isUsedPool_renamePIDPool, renamePIDPID_sym_1.
  intros [Hp|(ι & q & Hq & Hp)]; [by left|]. right. exists ι, q. split; [done|].
  by apply elem_of_usedPIDsProc_rename_old in Hp.
Qed.

(** If `p` is used in a pool, then `p'` is used in the renamed pool. *)
Lemma isUsedPool_rename_new_1 :
  ∀ (p p' : PID) (Π : ProcessPool),
    isUsedPool p Π -> isUsedPool p' Π .[ p ⇔ p' ]ₚₚ.
Proof.
  intros p p' Π. rewrite isUsedPool_renamePIDPool, renamePIDPID_sym_r.
  intros [Hp|(ι & q & Hq & Hp)]; [by left|]. right. exists ι, q. split; [done|].
  by apply elem_of_usedPIDsProc_rename_new.
Qed.

(** If `p'` is fresh in a pool, and it is used in the renamed pool, then `p`
    was used in the original pool. *)
Lemma isUsedPool_rename_new_2 :
  ∀ (p p' : PID) (Π : ProcessPool),
    ¬isUsedPool p' Π ->
    isUsedPool p' Π .[ p ⇔ p' ]ₚₚ -> isUsedPool p Π.
Proof.
  intros p p' Π [_ Hp']%not_isUsedPool_lookup.
  rewrite isUsedPool_renamePIDPool, renamePIDPID_sym_r.
  intros [Hp|(ι & q & Hq & Hp)]; [by left|]. right. exists ι, q. split; [done|].
  destruct (decide (p ∈ usedPIDsProc q)); [done|].
  rewrite isNotUsed_renamePID_proc in Hp; eauto. by apply (Hp' _ _ Hq) in Hp.
Qed.

(** If a PID is used in a pool after removing a process from it, then it was
    used in the pool before the removal as well. *)
Lemma isUsedPool_remove_1 :
  forall Π ι ι',
    isUsedPool ι (Π -- ι') ->
    isUsedPool ι Π.
Proof.
  intros Π ι ι' [Hι|(ι0 & p & Hp & Hι)].
  * left. intros Hn. apply Hι, lookup_delete_None. by right.
  * right. exists ι0, p. split; [|done]. by apply lookup_delete_Some in Hp as [_ Hp].
Qed.

(** A PID used in a pool stays used after removing another process which
    does not use it. *)
Lemma isUsedPool_remove_2 :
  forall Π ι ι',
    isUsedPool ι Π ->
    ι' <> ι ->
    (forall p, Π !! ι' = Some p -> ι ∉ usedPIDsProc p) ->
    isUsedPool ι (Π -- ι').
Proof.
  intros * [Hι|(ι0 & p & Hp & Hι)] Hne Hp'.
  * left. by setoid_rewrite lookup_delete_ne.
  * right. exists ι0, p. split; [|done]. apply lookup_delete_Some. split; [|done].
    intros ->. by apply Hp' in Hp.
Qed.

(** The PIDs appearing in a renamed ether. *)
Lemma appearsEther_renamePIDEther : forall ι from to eth,
  appearsEther ι (eth .[from ⇔ to]ₑ) <->
  exists ιs ιd l, eth !! (ιs, ιd) = Some l /\
    (renamePIDPID_sym from to ι = ιs \/ renamePIDPID_sym from to ι = ιd \/
     ι ∈ renamePIDSet from to (flat_union usedPIDsSignal l)).
Proof.
  intros. rewrite appearsEther_alt. setoid_rewrite lookup_renamePIDEther.
  assert (forall l, flat_union usedPIDsSignal (map (renamePIDSignal from to) l) =
            renamePIDSet from to (flat_union usedPIDsSignal l)) as Hl. {
    intros. apply (flat_union_renamePIDSet (fun _ => True)); [by apply Forall_true|].
    intros. apply usedPIDsSig_rename.
  }
  split.
  * intros (ιs & ιd & l & (l' & Hl' & ->)%fmap_Some & Hι). rewrite Hl in Hι.
    do 3 eexists. split; [exact Hl'|]. destruct Hι as [->|[->|Hι]]; auto.
  * intros (ιs & ιd & l & Hl' & Hι).
    exists (renamePIDPID_sym from to ιs), (renamePIDPID_sym from to ιd), (map (renamePIDSignal from to) l).
    rewrite !renamePIDPID_sym_invol, Hl', Hl. split; [done|].
    destruct Hι as [<-|[<-|Hι]]; rewrite ?renamePIDPID_sym_invol; auto.
Qed.

(** PID renaming does not change whether other PIDs appear in the ether. *)
Lemma appearsEther_rename_neq :
  ∀ (ι p p' : PID) (eth : Ether),
    ι ≠ p → ι ≠ p' → appearsEther ι eth ↔ appearsEther ι eth .[ p ⇔ p' ]ₑ.
Proof.
  intros. rewrite appearsEther_renamePIDEther, appearsEther_alt, renamePIDPID_sym_other by auto.
  assert (forall S, ι ∈ renamePIDSet p p' S <-> ι ∈ S) as HS by
    (intros; unfold renamePIDSet; destruct decide; set_solver).
  by setoid_rewrite HS.
Qed.

(** If the renamed PID `p` appears in the renamed ether, then the new PID
    `p'` appeared in the original ether. *)
Lemma appearsEther_rename_old :
  ∀ (p p' : PID) (eth : Ether),
    appearsEther p eth .[ p ⇔ p' ]ₑ -> appearsEther p' eth.
Proof.
  intros p p' eth. destruct (decide (p = p')) as [->|Hne]; [by rewrite renamePID_id_ether|].
  rewrite appearsEther_renamePIDEther, appearsEther_alt, renamePIDPID_sym_1.
  intros (ιs & ιd & l & Hl & Hp). exists ιs, ιd, l. split; [done|].
  destruct Hp as [|[|Hp]]; auto. exfalso. revert Hp. unfold renamePIDSet. destruct decide; set_solver.
Qed.

(** If `p` appears in the ether, then `p'` appears in the renamed ether. *)
Lemma appearsEther_rename_new_1 :
  ∀ (p p' : PID) (eth : Ether),
    appearsEther p eth -> appearsEther p' eth .[ p ⇔ p' ]ₑ.
Proof.
  intros p p' eth. rewrite appearsEther_renamePIDEther, appearsEther_alt, renamePIDPID_sym_r.
  intros (ιs & ιd & l & Hl & Hp). exists ιs, ιd, l. split; [done|].
  destruct Hp as [|[|Hp]]; auto. unfold renamePIDSet. rewrite decide_True by done. set_solver.
Qed.

(** If `p'` does not appear in the ether, but it appears in the renamed
    ether, then `p` appeared in the original ether. *)
Lemma appearsEther_rename_new_2 :
  ∀ (p p' : PID) (eth : Ether),
    ¬appearsEther p' eth ->
    appearsEther p' eth .[ p ⇔ p' ]ₑ -> appearsEther p eth.
Proof.
  intros p p' eth Hp'. rewrite appearsEther_alt in Hp'.
  rewrite appearsEther_renamePIDEther, appearsEther_alt, renamePIDPID_sym_r.
  intros (ιs & ιd & l & Hl & Hp). exists ιs, ιd, l. split; [done|].
  destruct Hp as [|[|Hp]]; auto. unfold renamePIDSet in Hp. destruct decide; [auto|].
  exfalso. apply Hp'. exists ιs, ιd, l. set_solver.
Qed.

(** PID renaming commutes with computing the spawned process. *)
Lemma spawnedProc_renamePID : forall a ι from to p0, ι <> to ->
  spawnedProc a ι = Some p0 ->
  spawnedProc (renamePIDAct from to a) (renamePIDPID_sym from to ι) = Some (renamePIDProc from to p0).
Proof.
  intros * Hne H. destruct a; try done. unfold spawnedProc in *. cbn [renamePIDAct].
  rewrite renamePID_mk_list. destruct (mk_list t2) as [l|]; [|done]. simpl option_map.
  destruct (create_result (IApp t1) l) as [[r eff]|] eqn:Hr; [|done]. simplify_eq.
  apply renamePID_create_result with (from := from) (to := to) in Hr. cbn [renamePIDFrameId] in Hr.
  rewrite Hr. simpl. rewrite renamePIDPID_sym_neq by done. do 3 f_equal. f_equal.
  destruct link; [by rewrite set_map_singleton_L|by rewrite set_map_empty].
Qed.

(** The effect of actions on the ether is preserved by renaming to a fresh
    PID. *)
Lemma etherStep_renamePID : forall a ι eth eth' from to, isActor a ι -> to ∉ usedPIDsAct a ->
  etherStep a eth eth' ->
  etherStep (renamePIDAct from to a) (eth .[from ⇔ to]ₑ) (eth' .[from ⇔ to]ₑ).
Proof.
  intros * Hι Hto H. destruct a; simpl in *; subst; try done.
  * rewrite etherAdd_renamePID, !renamePIDPID_sym_neq by set_solver. done.
  * rewrite <- !renamePIDPID_sym_neq by set_solver.
    by rewrite <- etherPop_renamePID, H.
Qed.

(** The steps of the node semantics are preserved by renaming to a fresh
    PID (one which is used neither by the node, nor by the action, and which
    is not observed). *)
Theorem renamePID_is_preserved :
  forall O eth eth' Π Π' a ι,
    (eth, Π) -[a | ι]ₙ-> (eth', Π') with O ->
    forall from to,
      to ∉ (usedPIDsAct a) ->
      ¬ appearsEther to eth ->
      ¬ isUsedPool to Π ->
      to ∉ O ->
      (renamePIDEther from to eth, renamePIDPool from to Π)
    -[renamePIDAct from to a | renamePIDPID_sym from to ι]ₙ->
      (renamePIDEther from to eth', renamePIDPool from to Π') with O.
Proof.
  intros * (p & p' & Hp & H & Hι & He & HΠ)%step_lookup from to Hto Heth Hpool HO.
  pose proof (lookup_not_isUsedPool _ _ _ _ Hp Hpool) as Hne.
  pose proof (proj2 (proj1 (not_isUsedPool_lookup _ _) Hpool) _ _ Hp) as Hp'.
  apply step_lookup. exists (renamePIDProc from to p), (renamePIDProc from to p'). split_and!.
  * by rewrite lookup_renamePIDPool, renamePIDPID_sym_invol, Hp.
  * by apply renamePID_is_preserved_local.
  * destruct a; simpl in *; try done; subst; by rewrite renamePIDPID_sym_neq.
  * by eapply etherStep_renamePID.
  * destruct a; simpl spawnPIDOf in *; cbn beta iota in *; try (subst; apply pool_insert_renamePID).
    destruct HΠ as (HO' & HΠ' & He' & p0 & Hp0 & ->).
    assert (ι0 <> to) as Hne' by set_solver. rewrite <- renamePIDPID_sym_neq by done.
    unfold renamePIDPID_sym at 1 2 3. destruct (Nat.eqb_spec ι0 from) as [->|Hnf].
    - split_and!; [done|..].
      + intros Hu%isUsedPool_rename_new_2; done.
      + intros Hu%appearsEther_rename_new_2; done.
      + eexists. split; [by apply spawnedProc_renamePID|].
        by rewrite !pool_insert_renamePID, renamePIDPID_sym_1.
    - rewrite (proj2 (Nat.eqb_neq _ _) Hne'). split_and!; [done|..].
      + by rewrite <- isUsedPool_rename_neq.
      + by rewrite <- appearsEther_rename_neq.
      + eexists. split; [by apply spawnedProc_renamePID|].
        by rewrite !pool_insert_renamePID, (renamePIDPID_sym_other _ _ ι0).
Qed.

(** * Used PIDs during reduction *)

(** A PID which does not appear in the ether and is not used by the action
    does not appear in the ether after the step. *)
Theorem not_isUsedEther_step :
  forall O eth Π eth' Π' a ι ι',
    ¬appearsEther ι' eth ->
    ι' ∉ (usedPIDsAct a) ->
    (eth, Π) -[a | ι]ₙ-> (eth', Π') with O ->
    ¬appearsEther ι' eth'.
Proof.
  intros * He Ha H. inv H; try done.
  * rewrite appearsEther_etherAdd_iff. simpl in Ha. set_solver.
  * intros He'. apply He. by eapply appearsEther_etherPop_rev.
Qed.

(** The PIDs used after a closing substitution come from the expression or from
    the substituted values. *)
Lemma list_subst_usedPIDs : forall e vs ι,
  ι ∈ usedPIDsExp e.[list_subst vs idsubst] -> ι ∈ usedPIDsExp e \/ ι ∈ flat_union usedPIDsVal vs.
Proof.
  intros * [He|(n & v & Hv%list_subst_idsubst_inl & Hι)]%subst_usedPIDs; [by left|right].
  apply elem_of_flat_union. eauto.
Qed.

(** The PIDs used in a flattened list of pairs. *)
Lemma flatten_list_usedPIDs : forall l,
  flat_union usedPIDsExp (flatten_list l) = flat_union (fun x => usedPIDsExp x.1 ∪ usedPIDsExp x.2) l.
Proof. induction l as [|[e1 e2] l IH]; simpl; [done|]. by rewrite IH, (assoc_L (∪)). Qed.

(** The closures created from a list of functions only use the PIDs of the
    function bodies. *)
Lemma convert_to_closlist_usedPIDs : forall ext,
  flat_union usedPIDsVal (convert_to_closlist ext) ⊆ flat_union (fun x => usedPIDsExp x.2) ext.
Proof.
  intros ext ι (v & Hv & Hι)%elem_of_flat_union.
  apply list_elem_of_fmap in Hv as ([[id vc] e] & -> & He). simpl in Hι.
  apply elem_of_union in Hι as [Hι|Hι]; [|done]. apply elem_of_flat_union. by exists (id, vc, e).
Qed.

(** Sequential steps do not introduce new PIDs. NOTE: the reverse of this
    theorem does not hold! *)
Theorem not_isUsedProc_sequential :
  forall fs r fs' r' ι',
    ι' ∈ (usedPIDsStack fs' ∪ usedPIDsRed r') ->
    ⟨fs, r⟩ --> ⟨fs', r'⟩ ->
    ι' ∈ (usedPIDsStack fs ∪ usedPIDsRed r).
Proof.
  intros * Hι H. inv H; simpl in *; rewrite ?flat_union_app, ?app_nil_r in *; try done.
  all: try set_solver.
  * (* cool, parameter list with no parameters *)
    pose proof (create_result_usedPIDs _ _ _ _ (eq_sym H1)). set_solver.
  * pose proof (create_result_usedPIDs _ _ _ _ (eq_sym H0)) as Hr. rewrite flat_union_app in Hr. set_solver.
  * (* map *) rewrite flatten_list_usedPIDs in Hι. set_solver.
  * (* let *) pose proof (list_subst_usedPIDs e2 vs ι'). set_solver.
  * (* case *) pose proof (list_subst_usedPIDs e1 vs' ι'). pose proof (list_subst_usedPIDs e2 vs' ι').
    pose proof (match_pattern_list_usedPIDs _ _ _ ι' H0). set_solver.
  * (* binary segment *) unfold segment_to_bitstring in *. repeat case_match; simplify_eq; set_solver.
  * (* letrec *) pose proof (list_subst_usedPIDs e (convert_to_closlist (map (fun '(x, y) => (0, x, y)) l)) ι').
    pose proof (convert_to_closlist_usedPIDs (map (fun '(x, y) => (0, x, y)) l)) as Hl.
    assert (flat_union (fun x => usedPIDsExp x.2) (map (fun '(x, y) => (0, x, y)) l) =
            flat_union (fun x => usedPIDsExp x.2) l) as Heq by (clear; induction l as [|[]]; simpl; congruence).
    set_solver.
  * (* try, normal result *) pose proof (list_subst_usedPIDs e2 vs ι'). set_solver.
  * (* try, exception *)
    pose proof (list_subst_usedPIDs e3 [exclass_to_value class; reason; details] ι').
    assert (usedPIDsVal (exclass_to_value class) = ∅) by (by destruct class). simpl in *. set_solver.
Qed.

(** The PIDs used by a process which terminated with the links `links` and the
    reason `v`. *)
Lemma usedPIDsDeadProc_gset_to_gmap : forall ι v (links : gset PID),
  ι ∈ usedPIDsProc (inr (gset_to_gmap v links)) <->
  ι ∈ links \/ (links <> ∅ /\ ι ∈ usedPIDsVal v).
Proof.
  intros. rewrite elem_of_usedPIDsDeadProc. setoid_rewrite lookup_gset_to_gmap_Some. split.
  * intros (k & w & [Hk <-] & [->|Hι]); [by left|right]. split; [set_solver|done].
  * intros [Hι|[[k Hk]%set_choose_L Hι]]; eauto 8.
Qed.

(** Removing a link of a dead process does not introduce new PIDs. *)
Lemma usedPIDsDeadProc_delete : forall (d : DeadProcess) ι ι',
  ι ∈ usedPIDsProc (inr (delete ι' d)) -> ι ∈ usedPIDsProc (inr d).
Proof.
  intros *. rewrite !elem_of_usedPIDsDeadProc.
  intros (k & v & [_ Hk]%lookup_delete_Some & Hι). eauto.
Qed.

(** Process-local steps do not introduce new PIDs, except for the ones of the
    action. NOTE: the reverse of this theorem does not hold! *)
Theorem not_isUsedProc_step :
  forall p p' a ι',
    ι' ∈ (usedPIDsProc p') ->
    ι' ∉ (usedPIDsAct a) ->
    p -⌈a⌉-> p' ->
    ι' ∈ (usedPIDsProc p).
Proof.
  intros * Hp' Ha H. inv H; try done.
  all: try (apply usedPIDsDeadProc_gset_to_gmap in Hp' as [Hp'|[_ Hp']]).
  all: try by eapply usedPIDsDeadProc_delete.
  all: simpl in *; rewrite ?flat_union_app; try set_solver.
  * (* sequential step *)
    assert (ι' ∈ usedPIDsStack fs' ∪ usedPIDsRed e' -> ι' ∈ usedPIDsStack fs ∪ usedPIDsRed e)
      by (intros; by eapply not_isUsedProc_sequential).
    set_solver.
  * (* message arrival *) destruct mb. simpl in *. rewrite flat_union_app in Hp'. set_solver.
  * (* exit arrival *) destruct mb. simpl in *. rewrite flat_union_app in Hp'. set_solver.
  * (* recv_peek_message *) destruct mb as [? []]; simpl in *; simplify_eq; set_solver.
  * (* recv_next *) destruct mb as [? []]; simpl in *; simplify_eq; simpl in *.
    rewrite flat_union_app in Hp'. set_solver.
  * (* remove_message *) destruct mb as [? []]; simpl in *; simplify_eq; simpl in *.
    rewrite flat_union_app in Hp'. set_solver.
  * (* recv_wait_timeout_0 *) rewrite flat_union_app in Hp'. set_solver.
  * (* recv_wait_timeout_invalid *) rewrite flat_union_app in Hp'. set_solver.
  * (* set_flag *) destruct flag; set_solver.
  * (* exceptional termination *) destruct exc as [[[] r] d]; set_solver.
Qed.

(** The PIDs of a Core Erlang list are the PIDs of its elements. *)
Lemma mk_list_usedPIDs :
  forall v l, mk_list v = Some l -> usedPIDsVal v = flat_union usedPIDsVal l.
Proof.
  induction v; intros vs Hvs; simpl in *; simplify_eq; [done|].
  destruct (mk_list v2) as [vs'|]; simplify_eq. simpl. by rewrite (IHv2 vs').
Qed.

(** The PIDs used by a spawned process are the PID of the spawning process (for
    `spawn_link`), or come from the arguments of the spawn. *)
Lemma spawned_usedPIDs : forall v1 v2 l r eff ι (link_flag : bool) ι',
  mk_list v2 = Some l -> create_result (IApp v1) l = Some (r, eff) ->
  ι' ∈ usedPIDsProc (inl ([], r, emptyBox, if link_flag then {[ι]} else ∅, false)) ->
  ι' = ι \/ ι' ∈ usedPIDsVal v1 ∪ usedPIDsVal v2.
Proof.
  intros * Hl Hr%create_result_usedPIDs Hι'. apply mk_list_usedPIDs in Hl. simpl in *.
  destruct link_flag; set_solver.
Qed.

(** A PID which is not used in the pool and by the action is not used in the
    pool after the step. NOTE: the reverse of this theorem does not hold! *)
Theorem not_isUsedPool_step :
  forall O eth Π eth' Π' a ι ι',
    ¬isUsedPool ι' Π ->
    ι' ∉ (usedPIDsAct a) ->
    (eth, Π) -[a | ι]ₙ-> (eth', Π') with O ->
    ¬isUsedPool ι' Π'.
Proof.
  intros * HΠ Ha H.
  assert (forall p p' Π0, ¬isUsedPool ι' (ι ↦ p ∥ Π0) -> p -⌈a⌉-> p' ->
            ¬isUsedPool ι' (ι ↦ p' ∥ Π0)) as Hstep. {
    intros p p' Π0 Hp Hpp'. rewrite isUsedPool_insert in *.
    intros [Hι'|[Hι'|Hι']]; apply Hp; auto. right. right. by eapply not_isUsedProc_step.
  }
  inv H; [by eapply Hstep..|].
  assert (¬isUsedPool ι' (ι ↦ p' ∥ Π0)) as Hp' by by eapply Hstep.
  rewrite isUsedPool_insert. intros [Hι'|[->|Hι']].
  * by apply isUsedPool_remove_1 in Hι'.
  * simpl in Ha. set_solver.
  * eapply spawned_usedPIDs in Hι' as [->|Hι']; [| |eassumption..].
    - apply Hp', isUsedPool_insert. auto.
    - simpl in Ha. set_solver.
Qed.

(** A PID which is fresh in a node (not used in the pool, not appearing in
    the ether, not observed) is not used by a step, except as the PID of a
    newly spawned process. *)
Lemma fresh_pid_is_not_in_step :
  forall O n n' a ι,
  n -[ a | ι ]ₙ-> n' with O ->
  (forall p',
    ¬ isUsedPool p' n.2 ->
    ¬ appearsEther p' n.1 ->
    p' ∉ O ->
   p' ∉ (usedPIDsAct a) \/ (exists v1 v2 f, a = ASpawn p' v1 v2 f /\ p' ∉ usedPIDsVal v1 ∪ usedPIDsVal v2)).
Proof.
  intros * H ι' Hp He _. inv H; cbn in *; rewrite isUsedPool_insert in Hp.
  * left. inv H0; simpl in *; try set_solver.
    assert (ι'0 ∈ usedPIDsProc (inr links) /\ (ι' ∈ usedPIDsVal reason -> ι' ∈ usedPIDsProc (inr links))) as [? ?]
      by (split; intros; apply elem_of_usedPIDsDeadProc; eauto).
    set_solver.
  * left. rewrite (appearsEther_etherPop_iff _ _ _ _ _ _ H0) in He.
    assert (ι' <> ι1). {
      intros ->. apply He. right. apply etherPop_Some in H0 as (l & _ & ->).
      apply appearsEther_alt. exists ι1, ι, l. rewrite lookup_insert_ether, decide_True; auto.
    }
    set_solver.
  * left. destruct_or!; subst; set_solver.
  * destruct (decide (ι' = ι'0)) as [->|Hne]; [right|left].
    - do 3 eexists. split; [done|]. inv H5; set_solver.
    - inv H5; set_solver.
Qed.

(** Fresh PIDs stay fresh after a step, unless they are spawned by it. *)
Lemma fresh_step : forall O n n' a ι ι', n -[a | ι]ₙ-> n' with O ->
  ι' ∉ O -> ¬isUsedPool ι' n.2 -> ¬appearsEther ι' n.1 -> spawnPIDOf a <> Some ι' ->
  ¬isUsedPool ι' n'.2 /\ ¬appearsEther ι' n'.1.
Proof.
  intros O [eth Π] [eth' Π'] a ι ι' H HO Hp He Ha.
  assert (ι' ∉ usedPIDsAct a) as Hι'. {
    destruct (fresh_pid_is_not_in_step _ _ _ _ _ H ι') as [|(v1 & v2 & f & -> & _)]; done.
  }
  split; [by eapply not_isUsedPool_step|by eapply not_isUsedEther_step].
Qed.

(** Reduction sequences are preserved by renaming to a fresh PID. *)
Corollary renamePID_is_preserved_steps :
  forall O eth eth' Π Π' l,
    (eth, Π) -[l]ₙ->* (eth', Π') with O ->
    forall from to,
      to ∉ (flat_union (usedPIDsAct ∘ fst) l) ->
      ¬ appearsEther to eth ->
      ¬ isUsedPool to Π ->
      to ∉ O ->
      (renamePIDEther from to eth, renamePIDPool from to Π)
    -[map (prod_map (renamePIDAct from to) (renamePIDPID_sym from to)) l]ₙ->*
      (renamePIDEther from to eth', renamePIDPool from to Π') with O.
Proof.
  intros O eth eth' Π Π' l.
  revert Π Π' eth eth'. induction l; simpl in *; intros.
  {
    inv H. constructor.
  }
  {
    inv H. destruct n'. eapply IHl in H9.
    econstructor. 2: eassumption.
    2: {
      set_solver.
    }
    2: {
      eapply not_isUsedEther_step; try eassumption.
      set_solver.
    }
    2: {
      eapply not_isUsedPool_step; try eassumption.
      set_solver.
    }
    2: {
      assumption.
    }
    simpl. apply renamePID_is_preserved; try assumption.
    set_solver.
  }
Qed.

(** The signals to a non-existing process are not affected by a reduction
    sequence in which all send targets exist at the end. *)
Lemma ether_is_not_affected :
  forall O n n' l, n -[l]ₙ->* n' with O ->
    (forall ι, ι ∈ (PIDsOf sendPIDOf l) -> n'.2 !! ι <> None) ->
    forall source dest,
      n'.2 !! dest = None ->
      n.1 !! (source, dest) = n'.1 !! (source, dest).
Proof.
  intros * H Hsend ιs ιd Hd.
  induction H as [|n n1 n2 a ι l H Hl IH]; [done|].
  rewrite <- IH by (try done; intros; apply Hsend, PIDsOf_cons; auto). clear IH.
  apply (steps_lookup_None _ _ _ _ Hl) in Hd as Hd'. destruct Hd' as [Hd' _]. inv H; cbn in *.
  * rewrite lookup_etherAdd. case_decide; [|done]. simplify_eq. exfalso.
    apply (Hsend ιd); [by left|done].
  * apply etherPop_Some in H0 as (l' & _ & ->). rewrite lookup_insert_ether.
    case_decide; [|done]. simplify_eq. rewrite lookup_insert_pool, decide_True in Hd' by done. done.
  * done.
  * done.
Qed.

(** Renaming the PID `from` to `to` and then back restores an ether in which
    `to` does not appear. *)
Corollary double_renamePID_ether :
  forall eth from to, ¬ appearsEther to eth -> renamePIDEther to from (renamePIDEther from to eth) = eth.
Proof.
  intros eth from to Hto. rewrite not_appearsEther_lookup in Hto.
  apply ether_eq. intros ιs ιd. rewrite !lookup_renamePIDEther, !(renamePIDPID_sym_comm to from), !renamePIDPID_sym_invol.
  destruct (eth !! (ιs, ιd)) as [l|] eqn:Hl; simpl; [|done]. apply Hto in Hl as (_ & _ & Hl).
  f_equal. rewrite map_map. apply (map_id_Forall _ _ _ Hl). intros. by apply double_renamePID_sig.
Qed.

(** Renaming the PID `from` to `to` and then back restores a pool in which
    `to` is not used. *)
Corollary double_renamePID_pool :
  forall Π from to, ¬ isUsedPool to Π -> renamePIDPool to from (renamePIDPool from to Π) = Π.
Proof.
  intros Π from to [_ Hto]%not_isUsedPool_lookup.
  apply pool_eq. intros ι. rewrite !lookup_renamePIDPool, (renamePIDPID_sym_comm to from), renamePIDPID_sym_invol.
  destruct (Π !! ι) eqn:Hι; simpl; [|done]. f_equal. apply double_renamePID_proc. eauto.
Qed.

(** Two independent PID renamings with different new PIDs can be applied to
    an ether in either order. *)
Corollary renamePID_swap_ether :
  forall eth from1 from2 to1 to2,
    from1 ≠ from2 -> from1 ≠ to2 -> from2 ≠ to1 -> to1 ≠ to2 ->
    renamePIDEther from2 to2 (renamePIDEther from1 to1 eth) =
    renamePIDEther from1 to1 (renamePIDEther from2 to2 eth).
Proof.
  intros. apply ether_eq. intros ιs ιd. rewrite !lookup_renamePIDEther.
  rewrite !(renamePIDPID_sym_swap from1 from2) by auto.
  destruct (eth !! _); simpl; [|done]. f_equal. rewrite !map_map.
  apply map_ext. intros. by apply renamePID_swap_sig.
Qed.

(** Two independent PID renamings with different new PIDs can be applied to
    a pool in either order. *)
Corollary renamePID_swap_pool :
  forall Π from1 from2 to1 to2,
    from1 ≠ from2 -> from1 ≠ to2 -> from2 ≠ to1 -> to1 ≠ to2 ->
    renamePIDPool from2 to2 (renamePIDPool from1 to1 Π) =
    renamePIDPool from1 to1 (renamePIDPool from2 to2 Π).
Proof.
  intros. apply pool_eq. intros ι. rewrite !lookup_renamePIDPool.
  rewrite (renamePIDPID_sym_swap from1 from2) by auto.
  destruct (Π !! _); simpl; [|done]. f_equal. by apply renamePID_swap_proc.
Qed.

(** * Confluence *)

(** Steps of different processes with compatible actions can be taken in
    either order, and they result in the same node. *)
Lemma confluence :
  forall O n n' ι a, n -[a | ι]ₙ-> n' with O -> forall n'' a' ι'
    (Spawns : compatiblePIDOf a a'),
   n -[a' | ι']ₙ-> n'' with O ->
  ι <> ι'
->
  exists n''', n' -[a' | ι']ₙ-> n''' with O /\ n'' -[a | ι]ₙ-> n''' with O.
Proof.
  intros O [eth Π] [eth1 Π1] ι a H1 [eth2 Π2] a' ι' Hcomp H2 Hne.
  (* the spawned PIDs stay fresh *)
  assert (forall ι0, spawnPIDOf a = Some ι0 -> spawnPIDOf a' <> Some ι0) as Hspawn
    by (destruct a, a'; naive_solver).
  assert (forall ι0, spawnPIDOf a = Some ι0 -> ¬isUsedPool ι0 Π2 /\ ¬appearsEther ι0 eth2) as Hf2. {
    intros ι0 Ha. destruct (step_spawn_fresh _ _ _ _ _ H1 _ Ha) as (HO & Hp & He).
    eapply (fresh_step _ _ _ _ _ _ H2); eauto.
  }
  assert (forall ι0, spawnPIDOf a' = Some ι0 -> ¬isUsedPool ι0 Π1 /\ ¬appearsEther ι0 eth1) as Hf1. {
    intros ι0 Ha. destruct (step_spawn_fresh _ _ _ _ _ H2 _ Ha) as (HO & Hp & He).
    eapply (fresh_step _ _ _ _ _ _ H1); eauto. intros Ha'. by eapply Hspawn.
  }
  apply step_lookup in H1 as (p1 & p1' & Hp1 & Hs1 & Ha1 & He1 & HΠ1).
  apply step_lookup in H2 as (p2 & p2' & Hp2 & Hs2 & Ha2 & He2 & HΠ2).
  destruct (etherStep_comm _ _ _ _ _ _ _ Hne Ha1 Ha2 He1 He2) as (eth3 & He1' & He2').
  enough (exists Π3,
    match spawnPIDOf a' with
    | Some ι0 => exists p0, spawnedProc a' ι' = Some p0 /\ Π3 = ι0 ↦ p0 ∥ ι' ↦ p2' ∥ Π1
    | None => Π3 = ι' ↦ p2' ∥ Π1
    end /\
    match spawnPIDOf a with
    | Some ι0 => exists p0, spawnedProc a ι = Some p0 /\ Π3 = ι0 ↦ p0 ∥ ι ↦ p1' ∥ Π2
    | None => Π3 = ι ↦ p1' ∥ Π2
    end /\ Π1 !! ι' = Some p2 /\ Π2 !! ι = Some p1) as (Π3 & HΠ1' & HΠ2' & Hp2' & Hp1'). {
    exists (eth3, Π3). split; apply step_lookup.
    * exists p2, p2'. destruct (spawnPIDOf a') eqn:Ha'; naive_solver.
    * exists p1, p1'. destruct (spawnPIDOf a) eqn:Ha; naive_solver.
  }
  destruct (spawnPIDOf a) as [ι1|], (spawnPIDOf a') as [ι2|].
  * destruct HΠ1 as (_ & HΠ & _ & p3 & -> & ->), HΠ2 as (_ & HΠ' & _ & p4 & -> & ->).
    pose proof (Hspawn _ eq_refl).
    pose proof (lookup_not_isUsedPool _ _ _ _ Hp1 HΠ). pose proof (lookup_not_isUsedPool _ _ _ _ Hp2 HΠ).
    pose proof (lookup_not_isUsedPool _ _ _ _ Hp1 HΠ'). pose proof (lookup_not_isUsedPool _ _ _ _ Hp2 HΠ').
    eexists. split_and!; [by eexists|eexists; split; [done|]|..].
    - apply pool_eq. intros. rewrite !lookup_insert_pool. repeat case_decide; congruence.
    - rewrite !lookup_insert_pool. by repeat case_decide.
    - rewrite !lookup_insert_pool. by repeat case_decide.
  * destruct HΠ1 as (_ & HΠ & _ & p3 & -> & ->). subst Π2.
    pose proof (lookup_not_isUsedPool _ _ _ _ Hp1 HΠ). pose proof (lookup_not_isUsedPool _ _ _ _ Hp2 HΠ).
    eexists. split_and!; [done|eexists; split; [done|]|..].
    - apply pool_eq. intros. rewrite !lookup_insert_pool. repeat case_decide; congruence.
    - rewrite !lookup_insert_pool. by repeat case_decide.
    - rewrite !lookup_insert_pool. by repeat case_decide.
  * destruct HΠ2 as (_ & HΠ & _ & p3 & -> & ->). subst Π1.
    pose proof (lookup_not_isUsedPool _ _ _ _ Hp1 HΠ). pose proof (lookup_not_isUsedPool _ _ _ _ Hp2 HΠ).
    eexists. split_and!; [eexists; split; [done|reflexivity]|..].
    - apply pool_eq. intros. rewrite !lookup_insert_pool. repeat case_decide; congruence.
    - rewrite !lookup_insert_pool. by repeat case_decide.
    - rewrite !lookup_insert_pool. by repeat case_decide.
  * subst. eexists. split_and!; [done|by apply insert_pool_comm|..].
    - rewrite !lookup_insert_pool. by case_decide.
    - rewrite !lookup_insert_pool. by case_decide.
Qed.

(** * Further properties of composition and freshness *)

(** If inserting a process results in a union of two pools, then the process
    is in the left pool, or it is in the right pool and not in the left
    one. *)
Lemma insert_of_union :
  forall ι p Π Π2 prs,
  ι ↦ p ∥ prs = Π ∪ Π2 ->
  Π = ι ↦ p ∥ Π \/ ((ι ∉ dom Π) /\ Π2 = ι ↦ p ∥ Π2).
Proof.
  intros.
  put (lookup ι : ProcessPool -> _) on H as H'. simpl in H'.
  setoid_rewrite lookup_insert in H'.
  symmetry in H'. destruct_decide_eq.
  apply lookup_union_Some_raw in H'. destruct H' as [H' | [H_1 H_2]].
  * left. apply map_eq. intros.
    destruct (decide (i = ι)); subst.
    - by setoid_rewrite lookup_insert; destruct_decide_eq.
    - by setoid_rewrite lookup_insert_ne.
  * right. split. now apply not_elem_of_dom.
    apply map_eq. intros.
    destruct (decide (i = ι)); subst.
    - by setoid_rewrite lookup_insert; destruct_decide_eq.
    - by setoid_rewrite lookup_insert_ne.
Qed.

(** A step of a composed pool is a step of one of its components. This
    proof is not finished: it needs an additional condition on the domain of
    the right component. *)
Lemma step_in_comp :
  forall O eth eth' Π Π2 Π' a ι,
    (eth, Π ∪ Π2) -[ a | ι ]ₙ-> (eth', Π') with O ->
    (exists n'', (eth, Π) -[ a | ι ]ₙ-> (eth', n'') with O /\ (Π' = n'' ∪ Π2)) \/
    (exists n'', (eth, Π2) -[ a | ι ]ₙ-> (eth', n'') with O /\ (Π' = Π ∪ n'')).
Proof.
  intros. inv H.
  * apply insert_of_union in H2 as H2'. destruct_or!.
    - setoid_rewrite H2'. left. exists (ι ↦ p' ∥ Π).
      split. now apply n_send.
      apply map_eq. intros. put (lookup i : ProcessPool -> _) on H2 as H2''.
      simpl in *. rewrite par_comp_assoc_pool.
      repeat processpool_destruct; try congruence.
    - inv H2'. setoid_rewrite H0. right. exists (ι ↦ p' ∥ Π2).
      split. 1: now apply n_send.
      apply map_eq. intros. put (lookup i : ProcessPool -> _) on H2 as H2''.
      simpl in *. setoid_rewrite <- insert_union_r. 2: now apply not_elem_of_dom.
      repeat processpool_destruct; try congruence.
  * apply insert_of_union in H1 as H1'. destruct_or!.
    - setoid_rewrite H1'. left. exists (ι ↦ p' ∥ Π).
      split. apply n_arrive; auto.
      apply map_eq. intros. put (lookup i : ProcessPool -> _) on H1 as H1''.
      simpl in *. rewrite par_comp_assoc_pool.
      repeat processpool_destruct; try congruence.
    - inv H1'. setoid_rewrite H0. right. exists (ι ↦ p' ∥ Π2).
      split. 1: now apply n_arrive.
      apply map_eq. intros. put (lookup i : ProcessPool -> _) on H1 as H1''.
      simpl in *. setoid_rewrite <- insert_union_r. 2: now apply not_elem_of_dom.
      repeat processpool_destruct; try congruence.
  * apply insert_of_union in H1 as H1'. destruct H1'.
    - setoid_rewrite H. left. exists (ι ↦ p' ∥ Π).
      split. apply n_other; auto.
      apply map_eq. intros. put (lookup i : ProcessPool -> _) on H1 as H1''.
      simpl in *. rewrite par_comp_assoc_pool.
      repeat processpool_destruct; try congruence.
    - inv H. setoid_rewrite H2. right. exists (ι ↦ p' ∥ Π2).
      split. 1: now apply n_other.
      apply map_eq. intros. put (lookup i : ProcessPool -> _) on H1 as H1''.
      simpl in *. setoid_rewrite <- insert_union_r. 2: now apply not_elem_of_dom.
      repeat processpool_destruct; try congruence.
  * apply insert_of_union in H1 as H1'. destruct_or!.
    - setoid_rewrite H1'. left.
      exists (ι' ↦ inl ([], r, emptyBox, if link_flag then {[ι]} else ∅, false) ∥ ι ↦ p' ∥ Π).
      split. eapply n_spawn; eauto.
      {
        intro. apply H6.
        apply isUsedPool_insert_1 in H.
        apply isUsedPool_insert_2. destruct_or!.
        2-3: clear-H. 2: right; by left. 2: right; by right.
        left.
        destruct H.
        * left. intro. apply H.
          put (lookup ι' : ProcessPool -> option Process) on H1 as HL. simpl in HL.
          processpool_destruct.
          - by setoid_rewrite lookup_delete in H; destruct_decide_eq.
          - apply lookup_delete_None in H0 as [|]. congruence.
            setoid_rewrite H0 in HL. apply eq_sym, lookup_union_None in HL as [? ?].
            apply lookup_delete_None. by right.
        * destruct_hyps. right.
          put (lookup x : ProcessPool -> option Process) on H1 as HL. simpl in HL.
          setoid_rewrite lookup_delete_Some in H. destruct_hyps.
          processpool_destruct.
          setoid_rewrite lookup_union in HL.
          setoid_rewrite H2 in HL. rewrite union_Some_l in HL.
          exists x, x0. split. setoid_rewrite lookup_delete_Some. split; assumption.
          assumption.
      }
      {
        apply map_eq. intros. put (lookup i : ProcessPool -> _) on H1 as H1''.
        simpl in *. do 2 rewrite par_comp_assoc_pool.
        repeat processpool_destruct; try congruence.
      }
    - inv H1'. setoid_rewrite H0. right. exists (ι' ↦ inl ([], r, emptyBox, if link_flag then {[ι]} else ∅, false) ∥ ι ↦ p' ∥ Π2).
      split.
      {
        1: eapply n_spawn; eauto.
        rewrite H1 in H6. rewrite H0 in H6.
        setoid_rewrite <- insert_union_r in H6. 2: by apply not_elem_of_dom.
        intro X. destruct X.
        * apply H6; left. destruct (decide (ι = ι')).
          - subst. by setoid_rewrite lookup_insert; destruct_decide_eq.
          - setoid_rewrite lookup_insert_ne. 2: lia.
            setoid_rewrite lookup_insert_ne in H2. 2: lia.
            intro. apply H2.
            by apply lookup_union_None in H3 as [? ?].
        * (* destruct_hyps. apply H6.
          destruct (decide (x = ι)).
          - subst. setoid_rewrite lookup_insert in H2.
            inv H2. right. do 2 eexists.
            setoid_rewrite lookup_insert. split. reflexivity. assumption.
          - rewrite <- H0 in H2. apply not_isUsedPool_insert_1 in H6 as D.
            destruct D.



            setoid_rewrite lookup_insert_ne in H2. 2: lia.
            exists x, x0.
            setoid_rewrite lookup_insert_ne. 2: lia.
            split.
            setoid_rewrite lookup_union_r. 2: { apply not_elem_of_dom in H. *)
            admit. (* Additional condition is needed on the domain of Π2! *)
      }

      apply map_eq. intros. put (lookup i : ProcessPool -> _) on H1 as H1''.
      simpl in *. repeat setoid_rewrite <- insert_union_r.
      2: now apply not_elem_of_dom.
      repeat processpool_destruct; try congruence.
      apply not_isUsedPool_insert_1 in H6 as [? ?].
      apply not_elem_of_dom.
      put (dom : ProcessPool -> gset PID) on H1 as H1'. simpl in H1'.
      clear -H1' H2 H3.
      setoid_rewrite dom_union_L in H1'. setoid_rewrite dom_insert_L in H1'.
      set_solver.
Abort.

(** Reduction sequences do not create processes with observed PIDs. *)
Lemma reductions_preserve_O_dom :
  forall l O n n', n -[l]ₙ->* n' with O ->
    O ## dom n.2 ->
    O ## dom n'.2.
Proof.
  intros * H HO ι Hι. apply not_elem_of_dom, (steps_lookup_None _ _ _ _ H). split.
  * apply not_elem_of_dom. set_solver.
  * by eapply no_spawn_on_O.
Qed.

(** The spawned PIDs of an action log are among its used PIDs. *)
Lemma spawnPIDs_subset_all :
  forall l, list_to_set (PIDsOf spawnPIDOf l) ⊆ flat_union (fun '(a, ι) => {[ι]} ∪ usedPIDsAct a) l.
Proof.
  induction l as [|[a ι] l IH]; simpl; [done|]. destruct a; set_solver.
Qed.

(** The send targets of an action log are among its used PIDs. *)
Lemma sendPIDs_subset_all :
  forall l, list_to_set (PIDsOf sendPIDOf l) ⊆ flat_union (fun '(a, ι) => {[ι]} ∪ usedPIDsAct a) l.
Proof.
  induction l as [|[a ι] l IH]; simpl; [done|]. destruct a; set_solver.
Qed.

(** * Deciding the used PIDs *)

(** Decides whether a PID is used in a pool. *)
Definition usedInPool : PID -> ProcessPool -> bool :=
  fun pid prs =>
    if gset_elem_of_dec pid (allPIDsPool prs)
    then true
    else false.

(** Decides whether a PID appears in an ether. *)
Definition usedInEther : PID -> Ether -> bool :=
  fun pid eth =>
    if gset_elem_of_dec pid (allPIDsEther eth)
    then true
    else false.

(** `usedInEther` is false exactly for the PIDs that do not appear in the
    ether. *)
Lemma usedInEther_false : forall ι eth, usedInEther ι eth = false <-> ¬appearsEther ι eth.
Proof. intros. unfold usedInEther. rewrite <- elem_of_allPIDsEther. by destruct gset_elem_of_dec. Qed.

(** `usedInPool` is false exactly for the PIDs that are not used in the
    pool. *)
Lemma usedInPool_false : forall ι Π, usedInPool ι Π = false <-> ¬isUsedPool ι Π.
Proof. intros. unfold usedInPool. rewrite <- elem_of_allPIDsPool. by destruct gset_elem_of_dec. Qed.

(** * Steps of nodes *)

(** A step of a node decomposes into the process-local step of the acting
    process, and the rest of the pool. *)
Theorem deconstruct_reduction :
  forall O A B ι a eth eth',
    (eth, A) -[a | ι]ₙ-> (eth', B) with O->
    exists p p' A' B', A = ι ↦ p ∥ A' /\ B = ι ↦ p' ∥ B' /\
      p -⌈a⌉-> p'.
Proof.
  intros. inv H; do 4 eexists; split_and!; try reflexivity; try assumption. 2: eassumption.
  setoid_rewrite insert_insert at 1. destruct_decide_eq.
  - exfalso. subst. apply H6. left. setoid_rewrite lookup_insert. by destruct_decide_eq.
  - by f_equal.
Qed.

(** Adding a signal to the ether does not prevent a step, if the signal is
    not in conflict with the step: the spawned PID (if any) does not appear
    in the signal, and the step does not send to the same target from the
    same source. *)
Theorem etherAdd_step :
  forall A B O ι a,
    A -[a | ι]ₙ-> B with O ->
    forall ιs ιd s,
      (forall ι', spawnPIDOf a = Some ι' -> ιs <> ι' /\ ιd <> ι' /\ (ι' ∉ usedPIDsSignal s)) ->
      (ι = ιs -> sendPIDOf a <> Some ιd) -> (* The addition to the ether should not be in conflict with the (send) action taken *)
      (etherAdd ιs ιd s A.1, A.2) -[a | ι]ₙ-> (etherAdd ιs ιd s B.1, B.2) with O.
Proof.
  intros [eth Π] [eth' Π'] O ι a (p & p' & Hp & H & Hι & He & HΠ)%step_lookup ιs ιd s Hspawn Hsend.
  apply step_lookup. exists p, p'. split_and!; try done.
  * destruct a; simpl in *; subst; try done.
    - apply etherAdd_swap. naive_solver.
    - by apply etherPop_etherAdd.
  * destruct (spawnPIDOf a) as [ι'|]; [|done]. destruct HΠ as (HO & HΠ & He' & Hp0).
    split_and!; try done. rewrite appearsEther_etherAdd_iff. naive_solver.
Qed.

(** A step of a node does not change the dead processes, apart from removing
    the link to the target of a send from the dead process taking the
    step. *)
Theorem dead_processes_stay_dead :
  forall O (A B : Node) (a : Action) (ι : PID),
    A -[a | ι]ₙ-> B with O ->
    forall (ι' : PID) (d : DeadProcess), A.2 !! ι' = Some (inr d) ->
      B.2 !! ι' = Some (inr (if decide (ι = ι')
                             then match sendPIDOf a with
                                  | Some ιd => delete ιd d
                                  | _ => d
                                  end
                             else d)).
Proof.
  intros O [eth Π] [eth' Π'] a ι (p & p' & Hp & H & _ & _ & HΠ)%step_lookup ι' d Hd. simpl in *.
  destruct (spawnPIDOf a) as [ι0|] eqn:Ha.
  * destruct HΠ as (_ & Hι0 & _ & p0 & _ & ->).
    pose proof (lookup_not_isUsedPool _ _ _ _ Hd Hι0).
    rewrite !lookup_insert_pool, decide_False by done. case_decide; [|done].
    subst. pose proof (eq_trans (eq_sym Hp) Hd) as [= ->]. by inv H.
  * subst Π'. rewrite lookup_insert_pool. case_decide; [|done].
    subst. pose proof (eq_trans (eq_sym Hp) Hd) as [= ->]. by inv H.
Qed.

(** Non-arrival steps of a live process are deterministic: two such steps of
    the same process take the same action, if the spawned PIDs coincide. This
    justifies that the interpreter computes a single non-arrival action for
    live processes (`nonArrivalAction` in `Interpreter/Scheduler.v`). *)
Theorem livingNonArrivalDet: forall eth pp n' n'' a a' pid O,
  (forall src dst sig, a  <> AArrive src dst sig) ->
  (forall src dst sig, a' <> AArrive src dst sig) ->
  (eth, pp) -[a | pid]ₙ-> n'  with O ->
  (eth, pp) -[a'| pid]ₙ-> n'' with O ->
  (forall src dst sig p, a = ASend src dst sig -> pp !! src <> Some (inr p)) ->
  (forall fpid fpid' v1 v1' v2 v2' b b',
      a = ASpawn fpid v1 v2 b -> a' = ASpawn fpid' v1' v2' b' -> fpid = fpid') ->
  a = a'.
Proof.
  intros eth Π [eth1 Π1] [eth2 Π2] a a' ι O Ha Ha' H1 H2 Hlive Hspawn.
  apply step_lookup in H1 as (p & p1 & Hp & H1 & Hι & _), H2 as (p' & p2 & Hp' & H2 & Hι' & _).
  simplify_eq. destruct p as [p|d].
  * pose proof (living_step_det _ _ _ _ _ H1 H2 Ha Ha') as Hdet.
    destruct a, a'; simpl in *; naive_solver.
  * inv H1. simpl in Hι. subst. by destruct (Hlive _ _ _ d eq_refl).
Qed.

(** * Evaluating arrivals later *)

(** `optional_update Π a ιbase s` is the pool `Π`, extended with the effect
    of `a` taken by the process `ιbase`, when `ιbase` was terminated by the
    arrival of `s` before `a`: for spawns, the new process is added, and for
    `spawn_link`, the new process is linked to the (dead) `ιbase`. *)
Definition optional_update (Π : ProcessPool) (a : Action) (ιbase : PID) (s : Signal) : ProcessPool :=
match a with
| ASpawn ι v1 v2 f =>
  match mk_list v2 with
  | Some l =>
    (* NOTE: keep this consistent with the definition in NodeSemantics.v *)
    match create_result (IApp v1) l, f with
    | Some (r, eff), true =>
      match Π !! ιbase, s with
      (* NOTE: Π !! ιbase is always going to be a dead process where this function is used *)
      | Some (inr links), SExit reas b =>
         match b, decide (reas = VLit "kill"%string) with
         | false, left _ =>
           ι ↦ inl ([], r, emptyBox, {[ιbase]}, false) ∥
           ιbase ↦ inr (<[ι:=VLit "killed"%string]>links) ∥ Π
         | _, _ =>
           ι ↦ inl ([], r, emptyBox, {[ιbase]}, false) ∥
           ιbase ↦ inr (<[ι:=reas]>links) ∥ Π
         end
      | _, _ => Π
      end
    | Some (r, eff), false => ι ↦ inl ([], r, emptyBox, ∅, false) ∥ Π
    | _, _ => Π
    end
  | _ => Π
  end
| _ => Π
end.

(* In Lanese et al., Lemma 9 does not hold for this semantics,
   because arrival can change the semantics of receive primops!!!
   E.g., recv_peek_message returns None for empty mailbox, while the
   first message if it is nonempty (and arrival can put a message into the
   empty mailbox).
*)

(** The source of a popped signal appears in the ether. *)
Lemma appearsEther_source : forall ιs ιd eth s eth',
  etherPop ιs ιd eth = Some (s, eth') -> appearsEther ιs eth.
Proof.
  intros * (l & Hl & _)%etherPop_Some. right. left. exists ιd. by rewrite Hl.
Qed.

(** If the process `ι` can take a chainable step `a` and a signal can arrive
    to it, then the arrival can be evaluated after `a` too, and the results
    are joinable: either by taking `a` after the arrival, or (if the arrival
    terminated `ι`) the result is obtained by `optional_update`. *)
Theorem chain_arrive_later :
  forall O A B C a ι ιs s,
  A -[ a | ι ]ₙ-> B with O ->
  isChainable a ->
  A -[ AArrive ιs ι s | ι]ₙ-> C with O ->
  exists D, B -[ AArrive ιs ι s | ι]ₙ-> D with O /\ (* Arrive can be evaluated later *)
    ((exists neweth, etherPop ιs ι B.1 = Some (s, neweth) /\ (* We remove the arrived signal from B's ether *)
     (neweth, optional_update C.2 a ι s) = D
     ) \/ (* For spawns, there is a new process, moreover, for spawn_links the dead process has a new link in the list of links! *)
     C -[ a | ι ]ₙ-> D with O) (* For most actions, arrives are confluent *).
Proof.
  intros O [eth Π] [eth1 Π1] [eth2 Π2] a ι ιs s H1 Ha H2.
  assert (forall ι0, spawnPIDOf a = Some ι0 -> ι0 <> ι /\ ¬isUsedPool ι0 Π2 /\ ¬appearsEther ι0 eth2) as Hf. {
    intros ι0 Hι0. destruct (step_spawn_fresh _ _ _ _ _ H1 _ Hι0) as (HO & Hp & He). split.
    * apply step_lookup in H1 as (p & _ & Hι & _). intros <-. by eapply lookup_not_isUsedPool.
    * by eapply (fresh_step _ _ _ _ _ _ H2).
  }
  apply step_lookup in H1 as (p & p1 & Hp & H1 & Hι & He1 & HΠ1).
  apply step_lookup in H2 as (p' & p2 & Hp' & H2 & _ & He2 & HΠ2). simplify_eq. simpl in He2, HΠ2. subst Π2.
  destruct (arrive_later_local _ _ _ _ _ _ _ H1 H2 Ha) as (p3 & H3 & Hcase). {
    intros Hs. rewrite Hs in HΠ1. destruct HΠ1 as (_ & _ & He & _). apply He. by eapply appearsEther_source.
  }
  assert (exists eth3, etherPop ιs ι eth1 = Some (s, eth3) /\ etherStep a eth2 eth3) as (eth3 & He1' & He2'). {
    destruct a; simpl in *; subst; eauto using etherPop_etherAdd. done.
  }
  destruct (spawnPIDOf a) as [ι0|] eqn:Ha'.
  * destruct (Hf ι0 eq_refl) as (Hne & Hu & He), HΠ1 as (HO & _ & _ & p0 & Hp0 & ->).
    exists (eth3, ι0 ↦ p0 ∥ ι ↦ p3 ∥ Π). split.
    { apply step_lookup. exists p1, p3. rewrite !lookup_insert_pool, decide_False, decide_True by done.
      split_and!; try done. by rewrite (insert_pool_comm ι ι0), insert_pool_insert. }
    destruct Hcase as [Hs|(links & reas & b & -> & -> & ->)]; [right|left].
    - apply step_lookup. exists p2, p3. rewrite lookup_insert_pool, decide_True, Ha', insert_pool_insert by done.
      split_and!; try done. by exists p0.
    - exists eth3. split; [done|]. destruct a; simplify_eq. simpl in Ha, Ha'. destruct link; [|done]. simplify_eq.
      unfold spawnedProc in Hp0. unfold optional_update.
      destruct (mk_list t2) as [l|]; [|done]. destruct (create_result _ l) as [[r eff]|]; [|done]. simplify_eq.
      cbn [snd]. rewrite lookup_insert_pool, decide_True, !insert_pool_insert by done.
      f_equal. destruct b, (decide (reas = VLit "kill"%string)).
      all: by first [rewrite decide_True by done|rewrite decide_False by naive_solver].
  * subst Π1. exists (eth3, ι ↦ p3 ∥ Π). split.
    { apply step_lookup. exists p1, p3. rewrite lookup_insert_pool, decide_True, insert_pool_insert by done. done. }
    destruct Hcase as [Hs|(links & reas & b & -> & -> & ->)]; [right|left].
    - apply step_lookup. exists p2, p3. rewrite lookup_insert_pool, decide_True, Ha', insert_pool_insert by done. done.
    - exists eth3. split; [done|]. by destruct a.
Qed.

(** The actions which do not modify the ether: τ, `spawn_link` and `self`.
    For these actions, the arrival of a signal can be evaluated later
    without modifying the ether of the result (`chain_arrive_later_2`). *)
Definition isChainable2 (a : Action) : Prop :=
match a with
 | τ | ASpawn _ _ _ true | ASelf _  => True
 | _ => False
end.

(** The version of `chain_arrive_later` for the actions in `isChainable2`:
    if the arrival has to be evaluated later, the ether of the result is the
    ether after the arrival. *)
Corollary chain_arrive_later_2 :
  forall O A B C a ι ιs s,
  A -[ a | ι ]ₙ-> B with O ->
  isChainable2 a ->
  A -[ AArrive ιs ι s | ι]ₙ-> C with O ->
  exists D, B -[ AArrive ιs ι s | ι]ₙ-> D with O /\ (* Arrive can be evaluated later *)
    ((C.1, optional_update C.2 a ι s) = D \/ (* For spawns, there is a new process, moreover, for spawn_links the dead process has a new link in the list of links! *)
     C -[ a | ι ]ₙ-> D with O) (* For most actions, arrives are confluent *).
Proof.
  intros O [eth Π] [eth1 Π1] [eth2 Π2] a ι ιs s H1 Ha H2.
  destruct (chain_arrive_later _ _ _ _ _ _ _ _ H1 ltac:(by destruct a) H2) as (D & HD & [(eth3 & Hpop & <-)|Hs]);
    eexists; (split; [exact HD|]); [left|by right].
  apply step_lookup in H1 as (_ & _ & _ & _ & _ & He1 & _), H2 as (_ & _ & _ & _ & _ & He2 & _).
  destruct a; simpl in *; try done; congruence.
Qed.
