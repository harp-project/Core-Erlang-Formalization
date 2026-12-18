From CoreErlang.FrameStack Require Export Frames SubstSemantics SubstSemanticsLemmas.
From CoreErlang.Concurrent Require Export ProcessSemantics ClosednessLemmas.
From CoreErlang.Interpreter Require Export StepFunctions InterpreterAuxLemmas.
From CoreErlang Require Export StrictEqualities Equalities.
From stdpp Require Export option list.
Import Notations.

(** This file contains the equivalence proofs between the inductive and functional
    definitions of the semantics (see `StepFunctions.v`). The functional definitions
    do not model the observable PIDs of the inter-process semantics, thus the
    node-level equivalence is stated for `O = ∅`. The functional definitions do not
    check closedness either: at the bottom of the file it is proved that their
    reduction steps retain closedness.
*)

(** * Equivalences *)

(** `sequentialStepFunc` computes exactly the steps of the frame-stack
    semantics. *)
Theorem sequential_step_equiv: forall fs fs' e e',
    ⟨ fs , e ⟩ --> ⟨ fs' , e' ⟩ <-> sequentialStepFunc fs e = Some (fs', e').
Proof.
  intros fs fs' e e'. split; intro H.
  * inv H; unfold sequentialStepFunc; rewrite <- ?create_result_equiv; simpl;
      repeat (case_match; simplify_eq/=); try done.
    all: rewrite ?Nat.eqb_refl, ?String.eqb_eq in *; congruence.
  * unfold sequentialStepFunc in H.
    repeat (case_match; simplify_eq/=).
    all: rewrite <- ?not_true_iff_false in *.
    all: rewrite <- ?create_result_equiv, <- ?eval_equiv, ?String.eqb_eq, ?Nat.eqb_eq in *.
    all: subst; try (econstructor; by eauto).
    all: try (constructor; congruence).
    all: eapply eval_cool_params_0; [done|]; simpl; repeat case_match; simplify_eq/=; try done.
    all: rewrite ?Nat.eqb_eq, ?Nat.eqb_neq in *; done.
Qed.

(** `processLocalStepFunc` computes exactly the steps of the process-local
    semantics. *)
Theorem process_local_step_equiv: forall p p' a,
  p -⌈ a ⌉-> p' <-> processLocalStepFunc p a = Some p'.
Proof.
  intros p p' a. split; intro H.
  * destruct H as [fs e fs' e' mb links flag Hstep | ????????
      | fs e mb links flag dest source reason b Hcond
      | fs e mb links flag dest source reason reason' b Hcond
      | fs e mb links dest source reason b Hcond
      | ??????? | ??????? | ??????? | ??????? | ?????? | ??????
      | ι selfι links reason Hlookup | ?????
      | ι fs mb ext id vars e l flag links Hlen | ι fs mb ext id vars e l flag links Hlen
      | fs mb msg links flag Hpeek | fs mb links flag Hpeek | fs mb links flag mb' Hnext
      | fs mb mb' links flag Hrem | ?????? | ?????
      | fs scanned remaining links flag v Hzero Hinf | fs mb flag y v links Hy | fs mb flag v links Hy
      | ???? | ????]; simpl.
    + (* p_local *)
      apply sequential_step_equiv in Hstep. by rewrite Hstep.
    + (* p_arrive *)
      done.
    + (* p_exit_drop *)
      unfold pids_member, pids_set_to_map.
      destruct_or! Hcond; destruct_and! Hcond; subst; repeat (case_match; simplify_eq/=); try done.
      all: rewrite <- ?not_true_iff_false, ?Nat.eqb_eq, ?eqb_strict_eq_val in *; naive_solver.
    + (* p_exit_terminate *)
      unfold pids_member, pids_set_to_map.
      destruct_or! Hcond; destruct_and! Hcond; subst; repeat (case_match; simplify_eq/=); try done.
      all: rewrite <- ?not_true_iff_false, ?Nat.eqb_eq, ?eqb_strict_eq_val in *; naive_solver.
    + (* p_exit_convert *)
      unfold pids_member, pids_set_to_map.
      destruct_or! Hcond; destruct_and! Hcond; subst; repeat (case_match; simplify_eq/=); try done.
      all: rewrite <- ?not_true_iff_false, ?Nat.eqb_eq, ?eqb_strict_eq_val in *; naive_solver.
    + (* p_link_arrived *)
      unfold pids_insert. do 4 f_equal. set_solver.
    + (* p_unlink_arrived *)
      done.
    + (* p_send *)
      by rewrite eqb_strict_refl_val, Nat.eqb_refl.
    + (* p_exit *)
      by rewrite eqb_strict_refl_val, Nat.eqb_refl.
    + (* p_link *)
      rewrite Nat.eqb_refl. unfold pids_insert. do 4 f_equal. set_solver.
    + (* p_unlink *)
      by rewrite Nat.eqb_refl.
    + (* p_dead *)
      unfold dead_lookup. setoid_rewrite Hlookup. by rewrite eqb_strict_refl_val.
    + (* p_self *)
      done.
    + (* p_spawn *)
      unfold processLocalStepASpawn, plsASpawnSpawn. rewrite <- Hlen, Nat.eqb_refl.
      by rewrite !eqb_strict_refl_val.
    + (* p_spawn_link *)
      unfold processLocalStepASpawn, plsASpawnSpawnLink. rewrite <- Hlen, Nat.eqb_refl.
      rewrite !eqb_strict_refl_val. simpl. unfold pids_insert. do 4 f_equal. set_solver.
    + (* p_recv_peek_message_ok *)
      by rewrite Hpeek.
    + (* p_recv_peek_message_no_message *)
      by rewrite Hpeek.
    + (* p_recv_next *)
      by rewrite Hnext.
    + (* p_remove_message *)
      by rewrite Hrem.
    + (* p_recv_wait_timeout_new_message *)
      done.
    + (* p_recv_wait_timeout_0 *)
      done.
    + (* p_recv_wait_timeout_invalid *)
      destruct v as [|[s|z]| | | | | | | |]; try done.
      - by destruct (String.eqb_spec s "infinity"); [congruence|].
      - by destruct z.
    + (* p_set_flag *)
      by rewrite <- Hy.
    + (* p_set_flag_exc *)
      by rewrite <- Hy.
    + (* p_terminate *)
      done.
    + (* p_terminate_exc *)
      done.
  * destruct p as [[[[[fs r] [scanned remaining]] links] flag]|dead].
    all: destruct a as [ιs ιd [v|reason b| |] | ιs ιd [v|reason b| |] | ι | ι v1 v2 link | |].
    all: unfold processLocalStepFunc, processLocalStepASend, plsASendSExit,
      processLocalStepAArrive, plsAArriveSExit, processLocalStepASelf, processLocalStepASpawn,
      plsASpawnSpawn, plsASpawnSpawnLink, processLocalStepTau, processLocalStepEps,
      pids_member in H.
    all: simplify_eq/=; repeat (case_match; simplify_eq/=).
    all: rewrite <- ?not_true_iff_false in *.
    all: rewrite ?andb_true_iff, ?String.eqb_eq, ?Nat.eqb_eq, ?eqb_strict_eq_val in *.
    all: destruct_and?; subst.
    all: unfold pids_insert, pids_delete, dead_lookup, dead_delete, pids_set_to_map in *.
    all: try (econstructor; by eauto).
    all: try (apply p_local; by apply sequential_step_equiv).
    all: try (rewrite union_comm_L; econstructor; by eauto).
    all: try (apply p_exit_terminate; naive_solver).
    all: try (apply p_recv_wait_timeout_invalid; congruence).
    (* `AArrive ι ι (SExit reason false)` to a process not trapping exits *)
    apply p_exit_terminate. destruct (decide (reason = normal)); naive_solver.
Qed.

(** `interProcessStepFunc` computes exactly the steps of the inter-process
    semantics without observable PIDs (`O = ∅`). *)
Theorem inter_process_step_equiv: forall n n' a p,
  n -[ a | p ]ₙ-> n' with ∅ <-> interProcessStepFunc n a p = Some n'.
Proof.
  intros [eth Π] [eth' Π'] a p. split; intro H.
  * apply step_lookup in H as (q & q' & Hq & Hstep & Hact & Heths & Hspawn).
    apply process_local_step_equiv in Hstep.
    simpl. unfold pool_lookup, pool_insert. rewrite Hq.
    destruct a as [ιs ιd sig | ιs ιd sig | ι | ι v1 v2 link | |];
      simpl in Hact, Heths, Hspawn; subst; rewrite ?Nat.eqb_refl, ?Hstep; try done.
    + by rewrite <- etherPop_equiv, Heths, Signal_eqb_strict_refl.
    + destruct Hspawn as (_ & Hused & Happ & p0 & Hp0 & ->).
      apply usedInPool_false in Hused. apply usedInEther_false in Happ.
      rewrite <- usedInPool_equiv, <- usedInEther_equiv, Hused, Happ.
      unfold pids_singleton, pids_empty.
      destruct (mk_list v2) as [l|]; [|done]. simpl. by repeat (case_match; simplify_eq/=).
  * apply step_lookup. simpl in H. unfold pool_lookup, pool_insert in H.
    destruct (Π !! p) as [q|] eqn:Hq; [|done]. exists q.
    repeat (case_match; simplify_eq/=).
    all: rewrite ?Nat.eqb_eq, ?Signal_eqb_strict_eq, ?orb_false_iff in *; destruct_and?; subst.
    all: rewrite <- ?usedInPool_equiv, <- ?usedInEther_equiv in *.
    all: eexists; split_and!; try done; try by apply process_local_step_equiv.
    all: try by apply usedInPool_false.
    all: try by apply usedInEther_false.
    all: by eexists.
Qed.

(** * Closedness of the results of the step functions *)

(** A step of `sequentialStepFunc` preserves closedness. *)
Theorem sequential_step_func_closed: forall fs e, FSCLOSED fs -> REDCLOSED e -> forall fs' e',
    sequentialStepFunc fs e = Some (fs', e') -> FSCLOSED fs' /\ REDCLOSED e'.
Proof.
  intros fs e Hfs He fs' e' Hstep. apply sequential_step_equiv in Hstep.
  exact (step_closedness fs e fs' e' Hstep Hfs He).
Qed.

(** A step of `processLocalStepFunc` with a closed action preserves the
    closedness of the process. *)
Theorem process_local_step_func_closed: forall p p' a, PROCCLOSED p -> ACTIONCLOSED a ->
    processLocalStepFunc p a = Some p' -> PROCCLOSED p'.
Proof.
  intros p p' a Hp Ha Hstep. apply process_local_step_equiv in Hstep.
  exact (process_local_step_closed p p' a Hstep Hp Ha).
Qed.

(** A step of `interProcessStepFunc` preserves the closedness of the node. *)
Theorem inter_process_step_func_closed: forall n n' pid a, NODECLOSED n ->
    interProcessStepFunc n a pid = Some n' -> NODECLOSED n'.
Proof.
  intros n n' pid a Hn Hstep. apply inter_process_step_equiv in Hstep.
  exact (step_node_closed n n' pid a ∅ Hstep Hn).
Qed.
