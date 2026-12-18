(**
  This file contains the inter-process semantics of Core Erlang. This semantics
  defines how concurrent actions should be propagated between processes.

  The file contains:
  - the ether (the signals in transit), process pools and nodes;
  - the operations of the ether and their properties;
  - the inter-process (node) semantics and its reflexive, transitive closure;
  - the PIDs used in ethers and process pools;
  - PID renaming in process pools and ethers.
*)

From CoreErlang.Concurrent Require Export ProcessSemantics.
From stdpp Require Export base fin_maps gmap.

Import ListNotations.

(** * Ethers, process pools and nodes *)

(** The ether contains the signals in transit, indexed by their source and
    destination. This representation assures that signals sent from the same
    process to the same destination are delivered in the same order. *)
Definition Ether : Set := gmap (PID * PID) (list Signal).

(** Inserting a list of signals into the ether *)
Local Example ether_insert_lookup :
  ((<[(1, 2):=[]]>∅ : Ether) !! (1, 2)) = Some [].
Proof.
  cbn. reflexivity.
Qed.

(** The domain of an ether with a single inserted entry *)
Local Example ether_insert_dom :
  dom (<[(1, 2):=[]]>∅ : Ether) = {[(1,2)]}.
Proof.
  reflexivity.
Qed.

(** Process pools map PIDs to processes. *)
Definition ProcessPool : Set := gmap PID Process.

(** Inserting a process into a pool *)
Local Example pool_insert_lookup :
  (<[1:=inl ([], RValSeq [VNil], ([], []), ∅, false)]>∅ : ProcessPool) !! 1 <> None.
Proof.
  intro. inv H.
Qed.

(** `ι ↦ p ∥ Π` inserts the process `p` with PID `ι` into the pool `Π`, and
    `Π -- ι` removes the process with PID `ι`. *)
Notation "pid ↦ p ∥ n" := (@insert PID Process ProcessPool _ pid p n) (at level 32, right associativity).
Notation "n -- pid" := (delete pid n) (at level 31, left associativity).

(** Nodes consist of an ether and a process pool. *)
Definition Node : Set := Ether * ProcessPool.

(** Removing a process from a pool *)
Local Example pool_insert_delete :
  (<[1:=inl ([], RValSeq [VNil], ([], []), ∅, false)]>∅ -- 1 : ProcessPool) = ∅.
Proof. cbn. reflexivity. Qed.

(** * Ether operations *)

(** Appends the signal `m` from `source` to `dest` to the ether. *)
Definition etherAdd (source dest : PID) (m : Signal) (n : Ether) : Ether :=
  match n !! (source, dest) with
  | Some l => <[(source, dest) := l ++ [m]]>n
  | None   => <[(source, dest) := [m]]>n
  end.

(** Removes the first signal in transit from `source` to `dest` from the
    ether, if there is one. *)
Definition etherPop (source dest : PID) (n : Ether) :
  option (Signal * Ether) :=
match n !! (source, dest) with
| None | Some [] => None
| Some (x::xs) => Some (x, <[(source, dest):=xs]>n)
end.

(** Looking up an entry after inserting one into an ether (`lookup_insert`,
    stated for `Ether`, so that it can be used with `rewrite`). *)
Lemma lookup_insert_ether : forall (eth : Ether) k l k',
  (<[k := l]>eth : Ether) !! k' = if decide (k = k') then Some l else eth !! k'.
Proof. intros. apply lookup_insert. Qed.

(** The entries of an ether after adding a signal. *)
Lemma lookup_etherAdd : forall ιs ιd s eth k,
  etherAdd ιs ιd s eth !! k =
  if decide ((ιs, ιd) = k) then Some (default [] (eth !! k) ++ [s]) else eth !! k.
Proof.
  intros. unfold etherAdd. destruct decide as [<-|Hk]; case_match.
  all: rewrite lookup_insert_ether; by case_decide.
Qed.

(** Popping a signal succeeds exactly if the entry of the source-destination pair
    is not empty. *)
Lemma etherPop_Some : forall ιs ιd eth s eth',
  etherPop ιs ιd eth = Some (s, eth') <->
  exists l, eth !! (ιs, ιd) = Some (s :: l) /\ eth' = <[(ιs, ιd) := l]>eth.
Proof.
  intros. unfold etherPop. split.
  * intros H. repeat case_match; inv H. eauto.
  * intros (l & Hl & ->). by setoid_rewrite Hl.
Qed.

(** Popping a signal from the ether commutes with adding a signal. *)
Lemma etherPop_etherAdd :
  forall ι ether s ι' ether', etherPop ι ι' ether = Some (s, ether') ->
  forall ι'' ι''' s', etherPop ι ι' (etherAdd ι'' ι''' s' ether) = Some (s, etherAdd ι'' ι''' s' ether').
Proof.
  intros ι eth s ι' eth' (l & Hl & ->)%etherPop_Some ι'' ι''' s'.
  apply etherPop_Some. rewrite lookup_etherAdd, Hl.
  exists (if decide ((ι'', ι''') = (ι, ι')) then l ++ [s'] else l).
  split; [by case_decide|].
  apply map_eq. intros k. rewrite lookup_etherAdd, !lookup_insert_ether, lookup_etherAdd.
  destruct (decide ((ι, ι') = k)) as [<-|Hk]; by case_decide.
Qed.

(** Adding signals between different source-destination pairs can be done in
    either order. *)
Lemma etherAdd_swap :
  forall ether ιs1 ιd1 m1 ιs2 ιd2 m2, (ιs1, ιd1) <> (ιs2, ιd2) ->
    etherAdd ιs1 ιd1 m1 (etherAdd ιs2 ιd2 m2 ether) =
    etherAdd ιs2 ιd2 m2 (etherAdd ιs1 ιd1 m1 ether).
Proof.
  intros. apply map_eq. intros k. rewrite !lookup_etherAdd.
  repeat case_decide; congruence.
Qed.

(** Adding signals from different sources can be done in either order. *)
Corollary etherAdd_swap_1 :
  forall ether ιs1 ιd1 m1 ιs2 ιd2 m2, ιs1 <> ιs2 ->
    etherAdd ιs1 ιd1 m1 (etherAdd ιs2 ιd2 m2 ether) =
    etherAdd ιs2 ιd2 m2 (etherAdd ιs1 ιd1 m1 ether).
Proof.
  intros. apply etherAdd_swap. congruence.
Qed.

(** Adding signals to different destinations can be done in either order. *)
Corollary etherAdd_swap_2 :
  forall ether ιs1 ιd1 m1 ιs2 ιd2 m2, ιd1 <> ιd2 ->
    etherAdd ιs1 ιd1 m1 (etherAdd ιs2 ιd2 m2 ether) =
    etherAdd ιs2 ιd2 m2 (etherAdd ιs1 ιd1 m1 ether).
Proof.
  intros. apply etherAdd_swap. congruence.
Qed.

(** An entry of the ether after adding a signal is either an original entry,
    or the entry of the updated source-destination pair, ending with the new
    signal. *)
Lemma etherAdd_lookup :
  forall ιs ιd ι1 ι2 t l eth,
    etherAdd ιs ιd t eth !! (ι1, ι2) = Some l ->
      eth !! (ι1, ι2) = Some l \/
      (ι1 = ιs /\ ι2 = ιd /\ exists l', l = l' ++ [t]).
Proof.
  intros *. rewrite lookup_etherAdd. case_decide; [|by left].
  intros [= <-]. right. simplify_eq. eauto.
Qed.

(** * PIDs appearing in the ether *)

(** Targetedness checks whether the ether potentially contains (or
    contained) signals with the given destination. *)
Definition isTargetedEther (ι : PID) (n : Ether) : Prop :=
  exists ι' l, n !! (ι', ι) = Some l.

(** If a PID appears in the ether, it is either targeted, or it is the
    source of a signal, or it appears inside a signal. *)
Definition appearsEther (ι : PID) (eth : Ether) : Prop :=
  isTargetedEther ι eth \/
  (exists (ι' : PID), eth !! (ι, ι') ≠ None) \/
  (exists (ιs ιd : PID) (t : list Signal),
     eth !! (ιs, ιd) = Some t /\ ι ∈ (flat_union usedPIDsSignal t)).

(** `appearsEther` with one existential: the PID is the source or the destination
    of an entry, or it is used in the signals of the entry. *)
Lemma appearsEther_alt : forall ι eth,
  appearsEther ι eth <->
  exists ιs ιd l, eth !! (ιs, ιd) = Some l /\ (ι = ιs \/ ι = ιd \/ ι ∈ flat_union usedPIDsSignal l).
Proof.
  intros. split.
  * intros [(ιs & l & Hl)|[(ιd & [l Hl]%not_eq_None_Some)|(ιs & ιd & l & Hl & Hι)]]; eauto 8.
  * intros (ιs & ιd & l & Hl & [->|[->|Hι]]).
    - right. left. exists ιd. by rewrite Hl.
    - left. by exists ιs, l.
    - right. right. eauto.
Qed.

(** A PID does not appear in the ether, if it is neither the destination nor
    the source of signals, and it does not occur in any signal. *)
Proposition not_appearsEther_alt :
  forall ι eth, ¬appearsEther ι eth <->
    (
      (forall ι', eth !! (ι', ι) = None) /\
      (forall ι', eth !! (ι, ι') = None) /\
      (forall ιs ιd t, eth !! (ιs, ιd) = Some t -> ι ∉ (flat_union usedPIDsSignal t))
    ).
Proof.
  intros. rewrite appearsEther_alt. setoid_rewrite eq_None_not_Some.
  unfold is_Some. naive_solver.
Qed.

(** The targeted PIDs after adding a signal. *)
Lemma isTargetedEther_etherAdd_iff : forall ether ι ι' ι'' s,
  isTargetedEther ι (etherAdd ι' ι'' s ether) <-> ι = ι'' \/ isTargetedEther ι ether.
Proof.
  intros. unfold isTargetedEther. setoid_rewrite lookup_etherAdd. split.
  * intros (ιs & l & Hl). case_decide; simplify_eq; eauto.
  * intros [->|(ιs & l & Hl)].
    - exists ι'. rewrite decide_True by done. eauto.
    - exists ιs. case_decide; eauto.
Qed.

(** The PIDs appearing in the ether after adding a signal. *)
Lemma appearsEther_etherAdd_iff : forall ether ι ι' ι'' s,
  appearsEther ι (etherAdd ι' ι'' s ether) <->
  ι = ι' \/ ι = ι'' \/ ι ∈ usedPIDsSignal s \/ appearsEther ι ether.
Proof.
  intros. rewrite !appearsEther_alt. setoid_rewrite lookup_etherAdd. split.
  * intros (ιs & ιd & l & Hl & Hι). case_decide; simplify_eq; [|eauto 10].
    rewrite flat_union_app in Hι. cbn in Hι.
    destruct (ether !! (ιs, ιd)) eqn:Hl'; cbn in Hι; set_solver.
  * intros [->|[->|[Hι|(ιs & ιd & l & Hl & Hι)]]].
    1-3: exists ι', ι''; rewrite decide_True by done; eexists; split; [done|].
    1-2: auto. 1: rewrite flat_union_app; set_solver.
    exists ιs, ιd. case_decide; [|eauto]. eexists. split; [done|].
    rewrite Hl, flat_union_app. cbn. set_solver.
Qed.

(** Popping a signal does not change which PIDs are targeted (the entry is kept,
    even if it becomes empty). *)
Lemma isTargetedEther_etherPop_iff : forall ether ι ι' ι'' s ether',
  etherPop ι' ι'' ether = Some (s, ether') ->
  isTargetedEther ι ether' <-> isTargetedEther ι ether.
Proof.
  intros * (l & Hl & ->)%etherPop_Some. unfold isTargetedEther.
  setoid_rewrite lookup_insert_ether. split; intros (ιs & l' & Hl'); exists ιs.
  * case_decide; simplify_eq; eauto.
  * case_decide; eauto.
Qed.

(** The PIDs appearing in the ether before popping a signal. *)
Lemma appearsEther_etherPop_iff : forall ether ι ι' ι'' s ether',
  etherPop ι' ι'' ether = Some (s, ether') ->
  appearsEther ι ether <-> ι ∈ usedPIDsSignal s \/ appearsEther ι ether'.
Proof.
  intros * (l & Hl & ->)%etherPop_Some. rewrite !appearsEther_alt.
  setoid_rewrite lookup_insert_ether. split.
  * intros (ιs & ιd & l' & Hl' & Hι). destruct (decide ((ι', ι'') = (ιs, ιd))) as [Heq|Hne].
    - simplify_eq. cbn in Hι.
      assert (ι ∈ usedPIDsSignal s \/ ι = ιs \/ ι = ιd \/ ι ∈ flat_union usedPIDsSignal l) as [?|?] by set_solver; auto.
      right. exists ιs, ιd, l. by rewrite decide_True.
    - right. exists ιs, ιd, l'. by rewrite decide_False.
  * intros [Hι|(ιs & ιd & l' & Hl' & Hι)].
    - exists ι', ι'', (s :: l). cbn. split; [done|]. set_solver.
    - case_decide; simplify_eq; [|eauto]. exists ιs, ιd, (s :: l'). cbn. split; [done|]. set_solver.
Qed.

(** Adding a signal preserves targetedness. *)
Lemma isTargetedEther_etherAdd :
  forall ether ι ι' ι'' s,
    isTargetedEther ι ether ->
    isTargetedEther ι (etherAdd ι' ι'' s ether).
Proof.
  intros. apply isTargetedEther_etherAdd_iff. auto.
Qed.

(** If a PID is targeted after adding a signal with a different destination,
    then it was targeted before adding the signal as well. *)
Lemma isTargetedEther_etherAdd_rev :
  forall ether ι ι' ι'' s,
    isTargetedEther ι (etherAdd ι' ι'' s ether) ->
    ι'' <> ι ->
    isTargetedEther ι ether.
Proof.
  intros *. rewrite isTargetedEther_etherAdd_iff. naive_solver.
Qed.

(** If a PID appears in the ether after adding a signal in which it does not
    occur (neither as source, nor as destination, nor in the signal), then it
    appeared in the ether before adding the signal as well. *)
Lemma appearsEther_etherAdd_rev :
  forall ether ι ι' ι'' s,
    appearsEther ι (etherAdd ι' ι'' s ether) ->
    ι'' <> ι ->
    ι' <> ι ->
    ι ∉ usedPIDsSignal s ->
    appearsEther ι ether.
Proof.
  intros * H%appearsEther_etherAdd_iff. naive_solver.
Qed.

(** Popping a signal preserves targetedness. *)
Lemma isTargetedEther_etherPop :
  forall {ether ι ι' ι'' s ether'},
    isTargetedEther ι ether ->
    etherPop ι' ι'' ether = Some (s, ether') ->
    isTargetedEther ι ether'.
Proof.
  intros * H Hpop. by apply (isTargetedEther_etherPop_iff _ _ _ _ _ _ Hpop).
Qed.

(** If a PID is targeted after popping a signal, then it was targeted before
    popping the signal as well. *)
Lemma isTargetedEther_etherPop_rev :
  forall {ether ι ι' ι'' s ether'},
    isTargetedEther ι ether' ->
    etherPop ι' ι'' ether = Some (s, ether') ->
    isTargetedEther ι ether.
Proof.
  intros * H Hpop. by apply (isTargetedEther_etherPop_iff _ _ _ _ _ _ Hpop).
Qed.

(** If a PID appears in the ether after popping a signal, then it appeared in
    the ether before popping the signal as well. *)
Lemma appearsEther_etherPop_rev :
  forall {ether ι ι' ι'' s ether'},
    appearsEther ι ether' ->
    etherPop ι' ι'' ether = Some (s, ether') ->
    appearsEther ι ether.
Proof.
  intros * H Hpop. apply (appearsEther_etherPop_iff _ _ _ _ _ _ Hpop). auto.
Qed.

(** * Inter-process semantics *)

(** A PID is used in a pool if it is associated with a process, or it occurs
    in a process. *)
Definition isUsedPool (ι : PID) (Π : ProcessPool) :=
  Π !! ι <> None \/
  (exists ι' p, Π !! ι' = Some p /\ ι ∈ (usedPIDsProc p)).

Reserved Notation "n -[ a | ι ]ₙ-> n' 'with' O" (at level 50).
(** `n -[ a | ι ]ₙ-> n' with O`: the node `n` can take a step to `n'`, in
    which the process `ι` performs the action `a`. `O` is the set of observed
    PIDs - these can be assumed to have associated processes that consume
    the signals sent to these PIDs. This is exploited in the
    bisimulation-based program equivalence definitions which check the
    communication on these PIDs. *)
Inductive interProcessStep (O : gset PID) : Node -> Action -> PID -> Node -> Prop :=
(** sending any signal *)
| n_send p p' ether prs (ι ι' : PID) t :
  p -⌈ASend ι ι' t⌉-> p'
->
  (ether, ι ↦ p ∥ prs) -[ASend ι ι' t | ι]ₙ->  (etherAdd ι ι' t ether, ι ↦ p' ∥ prs) with O

(** This leads to the loss of determinism: *)
(** arrival of any signal *)
| n_arrive ι ι0 p p' ether ether' prs t:
  etherPop ι0 ι ether = Some (t, ether') ->
  p -⌈AArrive ι0 ι t⌉-> p' ->
  (ether, ι ↦ p ∥ prs) -[AArrive ι0 ι t | ι]ₙ-> (ether',
                                            ι ↦ p' ∥ prs) with O

(* NOTE: link sent to non-existing process triggers exit, messages should be discarded when sent to non-existing process? - Probably not to argue about the congruence of ∥ *)
(** internal actions *)
| n_other p p' a Π (ι : PID) ether:
  p -⌈a⌉-> p' ->
  (a = τ \/ a = ASelf ι \/ a = ε)
->
   (ether, ι ↦ p ∥ Π) -[a| ι]ₙ-> (ether, ι ↦ p' ∥ Π) with O

(** spawning processes *)
| n_spawn Π (p p' : Process) v1 v2 l ι ι' ether r eff link_flag:
  mk_list v2 = Some l ->
  ι' ∉ O -> (* can't spawn on outside interface/observable PIDs *)
  (* NOTE: these two are a bit restricted. We do not model systems that use
     PIDs before they are spawned. PIDs currently in use cannot be spawned
     (i.e., if they appear either as a source or target of a floating message,
     inside a floating message, process, or they are associated with a process).

     link_flag influences whether spawn_link was called or just spawn
   *)
  ~isUsedPool ι' (ι ↦ p ∥ Π) ->
  ~appearsEther ι' ether -> (* We can't model spawning such processes that receive
                         already floating messages from the ether. *)
  create_result (IApp v1) l = Some (r, eff) ->
  p -⌈ASpawn ι' v1 v2 link_flag⌉-> p'
->
  (ether, ι ↦ p ∥ Π) -[ASpawn ι' v1 v2 link_flag | ι]ₙ-> (ether, ι' ↦ inl ([], r, emptyBox, if link_flag then {[ι]} else ∅, false) ∥ ι ↦ p' ∥ Π) with O

where "n -[ a | ι ]ₙ-> n' 'with' O" := (interProcessStep O n a ι n').

Reserved Notation "n -[ l ]ₙ->* n' 'with' O" (at level 50).
(** Reflexive, transitive closure of the inter-process semantics, with the
    log of the actions and the acting processes. *)
Inductive closureNodeSem (O : gset PID) : Node -> list (Action * PID) -> Node -> Prop :=
| n_refl n : n -[ [] ]ₙ->* n with O
| n_trans n n' n'' l a ι:
  n -[a|ι]ₙ-> n' with O -> n' -[l]ₙ->* n'' with O
->
  n -[(a,ι)::l]ₙ->* n'' with O
where "n -[ l ]ₙ->* n' 'with' O" := (closureNodeSem O n l n').

(** * PIDs used in nodes *)

(** All PIDs of an ether: the sources, the destinations and the PIDs used in
    the signals. *)
Definition allPIDsEther (eth : Ether) : gset PID :=
  flat_union (fun '((ιs, ιd), sigs) => {[ιs; ιd]} ∪ flat_union usedPIDsSignal sigs) (map_to_list eth).

(** All PIDs of a process pool: the PIDs of the processes and the PIDs used
    in them. *)
Definition allPIDsPool (Π : ProcessPool) : gset PID :=
  flat_union (fun '(ι, proc) => {[ι]} ∪ usedPIDsProc proc) (map_to_list Π).

(** `allPIDsPool` contains exactly the PIDs used in the pool. *)
Lemma elem_of_allPIDsPool : forall ι Π,
  ι ∈ allPIDsPool Π <-> isUsedPool ι Π.
Proof.
  intros. unfold allPIDsPool. rewrite elem_of_flat_union. split.
  * intros ([ι' p] & Hp%elem_of_map_to_list & Hι).
    apply elem_of_union in Hι as [->%elem_of_singleton|Hι].
    - left. by setoid_rewrite Hp.
    - right. eauto.
  * intros [[p Hp]%not_eq_None_Some|(ι' & p & Hp & Hι)].
    - exists (ι, p). split; [by apply elem_of_map_to_list|]. set_solver.
    - exists (ι', p). split; [by apply elem_of_map_to_list|]. set_solver.
Qed.

(** `allPIDsEther` contains exactly the PIDs appearing in the ether. *)
Lemma elem_of_allPIDsEther : forall ι eth,
  ι ∈ allPIDsEther eth <-> appearsEther ι eth.
Proof.
  intros. unfold allPIDsEther. rewrite elem_of_flat_union, appearsEther_alt. split.
  * intros ([[ιs ιd] l] & Hl%elem_of_map_to_list & Hι). exists ιs, ιd, l. split; [exact Hl|]. set_solver.
  * intros (ιs & ιd & l & Hl & Hι). exists (ιs, ιd, l).
    split; [by apply elem_of_map_to_list|]. set_solver.
Qed.

(** A PID that is not in `allPIDsPool` is not used in the pool. *)
Lemma allPIDsPool_not_isUsedPool :
  forall ι Π,
    ι ∉ allPIDsPool Π -> ¬isUsedPool ι Π.
Proof.
  intros *. by rewrite elem_of_allPIDsPool.
Qed.

(** A PID that is not in `allPIDsEther` does not appear in the ether. *)
Lemma allPIDsEther_not_appearsEther :
  forall ι eth,
    ι ∉ allPIDsEther eth -> ¬appearsEther ι eth.
Proof.
  intros *. by rewrite elem_of_allPIDsEther.
Qed.

(** * PID renaming in nodes *)

(** PID renaming in process pools. Only the keys are swapped (`p` and `p'`
    are exchanged, to keep the keys injective); inside the processes, `p` is
    renamed to `p'` (with `renamePIDProc`), which is not a swap. *)
Definition renamePIDPool (p p' : PID) (Π : ProcessPool) : ProcessPool :=
  kmap (renamePIDPID_sym p p') (renamePIDProc p p' <$> Π).

(** Notation for PID renaming in process pools *)
Notation "e .[ x ⇔ y ]ₚₚ" := (renamePIDPool x y e) (at level 1, left associativity).

(** PID renaming in ethers. Only the keys (the source and destination PIDs)
    are swapped; inside the signals, `p` is renamed to `p'` (with
    `renamePIDSignal`), which is not a swap. *)
Definition renamePIDEther (p p' : PID) (eth : Ether) : Ether :=
  kmap (prod_map (renamePIDPID_sym p p') (renamePIDPID_sym p p'))
    ((map (renamePIDSignal p p')) <$> eth).

(** Notation for PID renaming in ethers *)
Notation "e .[ x ⇔ y ]ₑ" := (renamePIDEther x y e) (at level 1, left associativity).

(** * Properties of process pools and ethers *)

(** If inserting into two maps at the same key results in equal maps, then
    the inserted elements are equal. *)
Lemma insert_eq : forall {K T} {H : EqDecision K} {H0: Countable K} ι (p p' : T) (Π Π' : gmap K T),
  <[ι:=p]>Π = <[ι:=p']> Π' -> p = p'.
Proof.
  intros * Heq. apply (f_equal (lookup ι)) in Heq. rewrite !lookup_insert_eq in Heq. congruence.
Qed.

(** If inserting into two maps at the same key results in equal maps, then
    inserting any other element at that key also results in equal maps. *)
Lemma insert_eq_Π : forall {K T} {H : EqDecision K} {H0: Countable K} ι (p p' : T) (Π Π' : gmap K T),
  <[ι:=p]>Π = <[ι:=p']>Π' -> forall p'', <[ι:=p'']>Π = <[ι:=p'']>Π'.
Proof.
  intros * Heq p''. rewrite <- (insert_insert_eq Π ι p'' p), Heq. apply insert_insert_eq.
Qed.

(** Looking up a process after inserting one into a pool (`lookup_insert`, stated
    for `ProcessPool`, so that it can be used with `rewrite`). *)
Lemma lookup_insert_pool : forall ι p (Π : ProcessPool) ι',
  (ι ↦ p ∥ Π) !! ι' = if decide (ι = ι') then Some p else Π !! ι'.
Proof. intros. apply lookup_insert. Qed.

(** The PIDs used in a pool after inserting a process. *)
Lemma isUsedPool_insert : forall Π ι ι0 p,
  isUsedPool ι (ι0 ↦ p ∥ Π) <-> isUsedPool ι (Π -- ι0) \/ ι = ι0 \/ ι ∈ usedPIDsProc p.
Proof.
  intros. unfold isUsedPool. setoid_rewrite lookup_insert_pool. split.
  * intros [Hι|(ι' & q & Hq & Hι)].
    - case_decide; auto. left. left. by setoid_rewrite lookup_delete_ne.
    - case_decide; simplify_eq; auto. left. right. exists ι', q.
      split; [|assumption]. by apply lookup_delete_Some.
  * intros [[Hι|(ι' & q & [Hne Hq]%lookup_delete_Some & Hι)]|[->|Hι]].
    - left. case_decide; [done|]. by setoid_rewrite lookup_delete_ne in Hι.
    - right. exists ι', q. by rewrite decide_False.
    - left. by rewrite decide_True.
    - right. exists ι0, p. by rewrite decide_True.
Qed.

(** A PID used in a pool after inserting a process is either used in the
    rest of the pool, or it is the PID of the process, or it is used by the
    process. *)
Lemma isUsedPool_insert_1 :
  forall prs ι ι0 p,
    isUsedPool ι (ι0 ↦ p ∥ prs) ->
    isUsedPool ι (prs -- ι0) \/ ι = ι0 \/ ι ∈ (usedPIDsProc p).
Proof.
  intros. by apply isUsedPool_insert.
Qed.

(** The converse of `isUsedPool_insert_1`. *)
Lemma isUsedPool_insert_2 :
  forall prs ι ι0 p,
    (isUsedPool ι (prs -- ι0)) \/ ι = ι0 \/ ι ∈ (usedPIDsProc p) ->
    isUsedPool ι (ι0 ↦ p ∥ prs).
Proof.
  intros. by apply isUsedPool_insert.
Qed.

(** A PID which is not used in a pool after inserting a process is neither in
    the domain of the rest of the pool, nor the PID of the process. *)
Lemma not_isUsedPool_insert_1 :
  forall Π ι' ι p,
  ¬ isUsedPool ι' (ι ↦ p ∥ Π) ->
  (ι' ∉ dom Π) /\ ι' <> ι.
Proof.
  intros * Hι. rewrite isUsedPool_insert in Hι. split; [|auto].
  intros [q Hq]%elem_of_dom. destruct (decide (ι = ι')) as [->|Hne]; [auto|].
  apply Hι. left. left. setoid_rewrite lookup_delete_ne; auto. by setoid_rewrite Hq.
Qed.

(** Targetedness is decidable. *)
Proposition isTargetedEther_dec :
  forall ι ether, isTargetedEther ι ether \/ ~isTargetedEther ι ether.
Proof.
  intros. destruct (decide (ι ∈ (set_map snd (dom ether) : gset PID))) as [Hι|Hι];
    rewrite elem_of_map in Hι; [left|right].
  * destruct Hι as ([ιs ιd] & -> & [l Hl]%elem_of_dom). by exists ιs, l.
  * intros (ιs & l & Hl). apply Hι. exists (ιs, ι). split; [done|]. by apply elem_of_dom.
Qed.

(** Whether a PID appears in the ether is decidable. *)
Proposition appearsEther_dec :
  forall ι ether, appearsEther ι ether \/ ~appearsEther ι ether.
Proof.
  intros. rewrite <- elem_of_allPIDsEther. destruct (decide (ι ∈ allPIDsEther ether)); auto.
Qed.
