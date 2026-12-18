From CoreErlang.FrameStack Require Import SubstSemantics SubstSemanticsLemmas.
From CoreErlang.Interpreter Require Import StepFunctions Equivalences.

Import ListNotations.

(** This file contains the definitions and theorems used in the tactics of
    `SymbTactics.v`. The executable step function `sequentialStepFunc` is
    iterated a bounded number of times, and the results are connected to the
    reflexive-transitive closure of the frame stack semantics.
 *)

(** * Iterated step functions *)

(** This function performs at most `k` reduction steps. If we cannot perform a
    reduction, the last configuration is returned. *)
Fixpoint sequentialStepMaxK (fs : FrameStack) (r : Redex) (k : nat) : FrameStack * Redex :=
  match sequentialStepFunc fs r with
  | None => (fs, r)
  | Some (fs', r') =>
    match k with
    | 0 => (fs, r)
    | S k' => sequentialStepMaxK fs' r' k'
    end
  end.

(** Partial function performing exactly `k` reduction steps. *)
Fixpoint sequentialStepK (fs : FrameStack) (r : Redex) (k : nat) : option (FrameStack * Redex) :=
  match k with
  | 0 => Some (fs, r)
  | S k' =>
    match sequentialStepFunc fs r with
    | Some (fs', r') => sequentialStepK fs' r' k'
    | None => None
    end
  end.

(** A configuration is potentially recursive if the top frame is a function
    application with a non-empty closure, and no more parameters need to be
    evaluated. *)
Definition canRec (fs : FrameStack) (r : Redex) : bool :=
  match fs with
  | FParams (IApp (VClos (_ :: _) _ _ _)) _ [] :: _ =>
    match r with
    | RValSeq _ => true
    | RBox => true
    | _ => false
    end
  | _ => false
  end.

(** In the semantics, `eval_cool_params` and `eval_cool_params_0` are
    responsible for the final step of function evaluation. For symbolic
    execution, it is better to split `eval_cool_params` into two steps, so the
    redex becomes an `RBox`, and we only need to care about the frame stack. *)
Definition lastParamRBox (fs : FrameStack) (r : Redex) : (FrameStack * Redex) :=
  match fs, r with
  | FParams ident vl ex :: fs', RValSeq [v] => (FParams ident (vl ++ [v]) ex :: fs', RBox)
  | FParams ident vl ex :: fs', RBox => (fs, r)
  | fs', r' => (fs', r')
  end.

(** This function performs at most `k` reduction steps, unless a potentially
    recursive configuration is found. If it is found, `lastParamRBox` is used to
    convert it to the `eval_cool_params_0` form. *)
Fixpoint sequentialStepCanRec (fs : FrameStack) (r : Redex) (k : nat) : FrameStack * Redex :=
  match canRec fs r with
  | true => lastParamRBox fs r
  | false =>
    match sequentialStepFunc fs r with
    | None => (fs, r)
    | Some (fs', r') =>
      match k with
      | 0 => (fs, r)
      | S k' => sequentialStepCanRec fs' r' k'
      end
    end
  end.

(* The 3 functions should only be computed if all parameters are constructors. *)
Arguments sequentialStepMaxK !_ !_ !_ /.
Arguments sequentialStepK !_ !_ !_ /.
Arguments sequentialStepCanRec !_ !_ !_ /.

(** * Properties of the iterated step functions *)

(** At most 0 steps do not change the configuration. *)
Lemma step_max_k_zero:
  forall (fs : FrameStack) (r : Redex),
  sequentialStepMaxK fs r 0 = (fs, r).
Proof.
  intros. unfold sequentialStepMaxK.
  destruct (sequentialStepFunc fs r).
  1:destruct p. all:reflexivity.
Qed.

(** If a step count exists to reach a final configuration with at most that
    many steps, one more step also works. *)
Lemma step_max_k_forward_one:
  forall (fs : FrameStack) (r r' : Redex),
  is_result r' ->
  (exists n, sequentialStepMaxK fs r (S n) = ([], r')) <->
  exists n, sequentialStepMaxK fs r n = ([], r').
Proof.
  intros. split; intro.
  * destruct H0. exists (S x). auto.
  * destruct H0. destruct x.
    + exists 0.
      rewrite step_max_k_zero in H0. inv H0.
      inv H. all:auto.
    + exists x. auto.
Qed.

(** If a step count exists to reach a final configuration with at most that
    many steps, more steps also work in general. *)
Lemma step_max_k_overflow:
  forall (fs : FrameStack) (r r' : Redex) (n m : nat),
  is_result r' ->
  n <= m ->
  sequentialStepMaxK fs r n = ([], r') ->
  sequentialStepMaxK fs r m = ([], r').
Proof.
  intros fs r r' n. revert fs r r'.
  induction n; intros.
  * destruct m.
    + auto.
    + rewrite step_max_k_zero in H1. inv H1.
      inv H. all:auto.
  * destruct m.
    + inv H0.
    + unfold sequentialStepMaxK in H1|-*.
      destruct (sequentialStepFunc fs r).
      1:destruct p; fold sequentialStepMaxK.
      all:fold sequentialStepMaxK in H1.
      - apply IHn; auto. lia.
      - auto.
Qed.

(** A specialised version of `step_max_k_overflow`, using 1000 extra steps. *)
Lemma step_max_k_forward_thousand:
  forall (fs : FrameStack) (r r' : Redex),
  is_result r' ->
  (exists n, sequentialStepMaxK fs r (1000 + n) = ([], r')) <->
  exists n, sequentialStepMaxK fs r n = ([], r').
Proof.
  intros. split; intro.
  * destruct H0. exists (1000 + x). auto.
  * destruct H0.
    exists x.
    apply (step_max_k_overflow _ _ _ x); auto. lia.
Qed.

(** The "at most `k` steps" function is equivalent to the "exactly `k` steps"
    function, but importantly, the step count needs to be existential. *)
Lemma step_max_k_equiv_k:
  forall (fs fs' : FrameStack) (r r' : Redex),
  (exists n, sequentialStepK fs r n = Some (fs', r')) <->
  (exists n, sequentialStepMaxK fs r n = (fs', r')).
Proof.
  intros. split;intro.
  * destruct H. exists x.
    revert H. revert fs r.
    induction x; intros.
    + unfold sequentialStepK in *. inv H.
      rewrite step_max_k_zero. auto.
    + unfold sequentialStepMaxK.
      unfold sequentialStepK in H.
      destruct (sequentialStepFunc fs r).
      1:destruct p.
      all:fold sequentialStepMaxK. all:fold sequentialStepK in H.
      all:auto. inv H.
  * destruct H. revert H. revert fs r.
    induction x; intros.
    + rewrite step_max_k_zero in H. inv H. exists 0.
      unfold sequentialStepK. reflexivity.
    + unfold sequentialStepMaxK in H.
      destruct (sequentialStepFunc fs r) eqn:Hssf; fold sequentialStepMaxK in H.
      - destruct p.
        apply IHx in H. destruct H. exists (S x0).
        unfold sequentialStepK. rewrite Hssf. fold sequentialStepK.
        auto.
      - inv H. exists 0. unfold sequentialStepK. reflexivity.
Qed.

(** The "exactly `k` steps" function is equivalent to the inductive definition
    of `k`-step reductions. *)
Lemma step_k_equiv:
  forall (fs fs' : FrameStack) (r r' : Redex) (k : nat),
  ⟨ fs, r ⟩ -[k]-> ⟨ fs', r' ⟩ <-> sequentialStepK fs r k = Some (fs', r').
Proof.
  intros. split;revert fs fs' r r'.
  * induction k; intros.
    + inv H. unfold sequentialStepK. auto.
    + inv H. unfold sequentialStepK.
      apply sequential_step_equiv in H1. rewrite H1.
      fold sequentialStepK. auto.
  * induction k; intros.
    + unfold sequentialStepK in H. inv H. constructor.
    + unfold sequentialStepK in H.
      destruct (sequentialStepFunc fs r) eqn:Hssf.
      - destruct p. fold sequentialStepK in H.
        apply sequential_step_equiv in Hssf.
        econstructor; eauto.
      - inv H.
Qed.

(** The "at most `k` steps" function with an existential step count is
    equivalent to the reflexive-transitive closure of the semantics. *)
Theorem rtc_equiv:
  forall (fs : FrameStack) (r r' : Redex),
  is_result r' ->
  ⟨ fs, r ⟩ -->* r' <-> exists n, sequentialStepMaxK fs r n = ([], r').
Proof.
  intros fs r r' Hres. split; intros.
  * inv H. destruct H0.
    apply step_k_equiv in H0.
    apply step_max_k_equiv_k.
    exists x. auto.
  * apply step_max_k_equiv_k in H.
    destruct H. econstructor. split;[auto|].
    apply step_k_equiv. eauto.
Qed.

(** If `canRec` gives `true` for a configuration, then the top frame is
    potentially recursive, and the redex is either an `RValSeq` or an `RBox`. *)
Lemma can_rec_unfold:
  forall (fs : FrameStack) (r : Redex),
  canRec fs r = true ->
    exists ext_top ext' id params e vl fs',
    (fs = FParams (IApp (VClos (ext_top :: ext') id params e)) vl [] :: fs') /\
    ((exists vseq, r = RValSeq vseq) \/ (r = RBox)).
Proof.
  intros. unfold canRec in H.
  destruct fs; try discriminate. destruct f; try discriminate. destruct ident; try discriminate.
  destruct v; try discriminate. destruct ext; try discriminate. destruct el; try discriminate.
  destruct r; try discriminate.
  * do 8 eexists. 1:reflexivity. left. eexists. reflexivity.
  * do 8 eexists. 1:reflexivity. right. reflexivity.
Qed.

(** If `sequentialStepMaxK` reaches a final configuration from the result of
    `sequentialStepCanRec`, then it reaches the same final configuration from
    the original configuration. *)
Lemma step_max_k_trans_can_rec:
  forall (fs fs': FrameStack) (r r' r'': Redex) (k : nat),
  is_result r'' ->
  sequentialStepCanRec fs r k = (fs', r') ->
  (exists n, sequentialStepMaxK fs' r' n = ([], r'')) ->
  (exists n, sequentialStepMaxK fs r n = ([], r'')).
Proof.
  intros.
  (* The potentially recursive case does not depend on the step count *)
  assert (Hrec : forall x fs fs' r r',
    canRec fs r = true ->
    lastParamRBox fs r = (fs', r') ->
    sequentialStepMaxK fs' r' x = ([], r'') ->
    exists n, sequentialStepMaxK fs r n = ([], r'')).
  {
    clear. intros x fs fs' r r' HCanRec H0 H1.
    apply can_rec_unfold in HCanRec.
    destruct HCanRec as [ext_top [ext' [id [params [e [vl [fs'' [Hcr1 [[vs Hcr2] | Hcr2]]]]]]]]].
    * subst. simpl in H0. destruct vs.
      + inv H0. exists x. auto.
      + destruct vs.
        - inv H0. destruct x.
          ** rewrite step_max_k_zero in H1. inv H1.
          ** exists (S x).
             simpl in H1. simpl.
             destruct (params =? length (vl ++ [v]));auto.
        - inv H0. exists x. auto.
    * subst. simpl in H0. inv H0. exists x. auto.
  }
  destruct H1. revert H0 H1. revert x fs fs' r r'.
  induction k; intros.
  + unfold sequentialStepCanRec in H0.
    destruct (canRec fs r) eqn:HCanRec.
    - eapply Hrec; eassumption.
    - destruct (sequentialStepFunc fs r) eqn:Hssf. 1:destruct p. all:inv H0. all:eexists;eauto.
  + simpl in H0.
    destruct (canRec fs r) eqn:HCanRec.
    - unfold sequentialStepCanRec in H0. rewrite HCanRec in H0.
      eapply Hrec; eassumption.
    - destruct (sequentialStepFunc fs r) eqn:Hssf.
      ** destruct p.
         unfold sequentialStepCanRec in H0. rewrite HCanRec in H0. rewrite Hssf in H0.
         fold sequentialStepCanRec in H0.
         specialize (IHk _ _ _ _ _ H0 H1).
         destruct IHk. exists (S x0). unfold sequentialStepMaxK. rewrite Hssf.
         fold sequentialStepMaxK. auto.
      ** inv H0.
         destruct x.
         ++ rewrite step_max_k_zero in H1. inv H1. exists 0.
            unfold sequentialStepCanRec in H3. rewrite HCanRec in H3. rewrite Hssf in H3. inv H3.
            apply step_max_k_zero.
         ++ unfold sequentialStepMaxK in H1.
            unfold sequentialStepCanRec in H3.
            rewrite HCanRec in H3. rewrite Hssf in H3.  inv H3.
            rewrite Hssf in H1. inv H1.
            exists 0. apply step_max_k_zero.
Qed.

(** Inserting `sequentialStepCanRec` before `sequentialStepMaxK` does not change
    the final configuration. One of the directions is essentially
    `step_max_k_trans_can_rec`; here, `let` is used instead of separating things
    with implications. *)
Lemma step_max_k_insert_can_rec_general:
  forall (fs : FrameStack) (r r'' : Redex) (k : nat),
  is_result r'' ->
  (exists n, (let (fs', r') := sequentialStepCanRec fs r k in sequentialStepMaxK fs' r' n) = ([], r'')) <->
  (exists n, sequentialStepMaxK fs r n = ([], r'')).
Proof.
  intros. split; intros.
  * destruct (sequentialStepCanRec fs r k) eqn:Hsscr.
    eapply step_max_k_trans_can_rec; eauto.
  * destruct H0.
    destruct (sequentialStepCanRec fs r k) eqn:Hsscr.
    revert H0 Hsscr. revert fs r f r0 k.
    induction x; intros.
    + rewrite step_max_k_zero in H0. inv H0. inv H.
      all:destruct k.
      all:inv Hsscr. all:exists 0; auto.
    + unfold sequentialStepMaxK in H0.
      destruct (sequentialStepFunc fs r) eqn:Hssf.
      - destruct p. fold sequentialStepMaxK in H0.
        destruct k.
        ** simpl in Hsscr.
           destruct (canRec fs r) eqn:HCanRec.
           ++ apply can_rec_unfold in HCanRec.
              destruct HCanRec as [ext_top [ext' [id [params [e [vl [fs'' [Hcr1 [[vs Hcr2] | Hcr2]]]]]]]]].
              -- subst. simpl in Hsscr. destruct vs.
                 *** inv Hsscr.
                 *** destruct vs.
                     +++ inv Hsscr.
                         exists (S x). simpl.
                         simpl in Hssf.
                         destruct (params =? length (vl ++ [v])); inv Hssf; auto.
                     +++ inv Hsscr.
              -- subst. simpl in Hsscr. inv Hsscr.
                 exists (S x). unfold sequentialStepMaxK.
                 rewrite Hssf. fold sequentialStepMaxK. auto.
           ++ unfold sequentialStepCanRec in Hsscr. rewrite HCanRec in Hsscr.
              rewrite Hssf in Hsscr. inv Hsscr. exists (S x).
              unfold sequentialStepMaxK. rewrite Hssf. fold sequentialStepMaxK. auto.
        ** simpl in Hsscr.
           destruct (canRec fs r) eqn:HCanRec.
           ++ apply can_rec_unfold in HCanRec.
              destruct HCanRec as [ext_top [ext' [id [params [e [vl [fs'' [Hcr1 [[vs Hcr2] | Hcr2]]]]]]]]].
              -- subst. simpl in Hsscr. destruct vs.
                 *** inv Hsscr.
                 *** destruct vs.
                     +++ inv Hsscr.
                         exists (S x). unfold sequentialStepMaxK. simpl. simpl in Hssf.
                         rewrite Hssf. fold sequentialStepMaxK. auto.
                     +++ inv Hsscr.
              -- subst. simpl in Hsscr. inv Hsscr. exists (S x).
                 unfold sequentialStepMaxK. rewrite Hssf. fold sequentialStepMaxK. auto.
           ++ unfold sequentialStepCanRec in Hsscr. rewrite HCanRec in Hsscr.
              rewrite Hssf in Hsscr.
              specialize (IHx _ _ _ _ _ H0 Hsscr). auto.
      - inv H0.
        destruct k.
        ** unfold sequentialStepCanRec in Hsscr.
           destruct (canRec [] r'') eqn:HCanRec.
           ++ simpl in HCanRec. discriminate.
           ++ rewrite Hssf in Hsscr. inv Hsscr. exists 0. apply step_max_k_zero.
        ** unfold sequentialStepCanRec in Hsscr. inv H; simpl in Hsscr; inv Hsscr.
           all:exists 0; auto.
Qed.

(** A specialisation of the previous lemma with 1000 steps. *)
Lemma step_max_k_insert_can_rec:
  forall (fs : FrameStack) (r r'' : Redex),
  is_result r'' ->
  (exists n, (let (fs', r') := sequentialStepCanRec fs r 1000 in sequentialStepMaxK fs' r' n) = ([], r'')) <->
  (exists n, sequentialStepMaxK fs r n = ([], r'')).
Proof.
  intros fs r r''.
  exact (step_max_k_insert_can_rec_general fs r r'' 1000).
Qed.

(** The `frame_indep_core` lemma, but for the executable semantics. *)
Theorem frame_indep_core_func:
  forall (fs fs' : FrameStack) (r r' : Redex),
  (exists n, sequentialStepMaxK fs r n = (fs', r')) ->
  forall (fsapp : FrameStack), (exists n, sequentialStepMaxK (fs ++ fsapp) r n = (fs' ++ fsapp, r')).
Proof.
  intros.
  apply step_max_k_equiv_k. apply step_max_k_equiv_k in H.
  destruct H. apply step_k_equiv in H.
  exists x. apply step_k_equiv. apply frame_indep_core. auto.
Qed.

(** The "at most `k` steps" function (with an existential step count) is
    transitive. *)
Theorem step_max_k_trans:
  forall (fs fs' fs'' : FrameStack) (r r' r'' : Redex),
  (exists n, sequentialStepMaxK fs r n = (fs', r')) ->
  (exists n, sequentialStepMaxK fs' r' n = (fs'', r'')) ->
  (exists n, sequentialStepMaxK fs r n = (fs'', r'')).
Proof.
  setoid_rewrite <- step_max_k_equiv_k. setoid_rewrite <- step_k_equiv. intros.
  destruct H, H0. exists (x + x0).
  eapply transitive_eval; eauto.
Qed.

(** The tactics require proving postconditions after termination. `P` is the
    postcondition; it's much easier to use transitivity with `P` still being
    present in the conjunction. *)
Theorem step_max_k_trans':
  forall (fs fs' fs'' : FrameStack) (r r' r'' : Redex) (P : Prop),
  (exists n, sequentialStepMaxK fs r n = (fs', r')) ->
  ((exists n, sequentialStepMaxK fs' r' n = (fs'', r'')) /\ P) ->
  ((exists n, sequentialStepMaxK fs r n = (fs'', r'')) /\ P).
Proof.
  setoid_rewrite <- step_max_k_equiv_k. setoid_rewrite <- step_k_equiv. intros.
  destruct H, H0, H0.
  split;auto.
  exists (x + x0).
  eapply transitive_eval; eauto.
Qed.

(** If we've reached a final configuration, but don't have enough steps to
    evaluate `sequentialStepMaxK` with `simpl`, we can rewrite with this lemma.
    This is a very niche lemma for a very niche case in the tactic `toRec`.
    The binder `n` on the left-hand side is unused on purpose: the tactic
    `solve_final_state` (`SymbTactics.v`) expects a goal of the shape
    `exists _, ([], r) = ([], ?r)`, and starts with `exists 0`. *)
Lemma step_max_k_done:
  forall (r r' : Redex),
  is_result r' ->
  (exists n : nat, ([] : FrameStack, r') = ([], r)) <->
  (exists n, sequentialStepMaxK [] r' n = ([], r)).
Proof.
  intros. split;intro.
  * destruct H0. inv H0. setoid_rewrite <- rtc_equiv;[|auto].
    econstructor. split. auto. constructor.
  * destruct H0. destruct x.
    + rewrite step_max_k_zero in H0. exists 0. auto.
    + inv H; simpl in H0; exists 0; auto.
Qed.

(** The tactic `nia` works better with `=` and `<>` instead of `=?`. These
    lemmas are stated here separately, because the standard library uses `<->`,
    and we don't want to accidentally rewrite backwards. *)
Lemma Z_eqb_eq_corr : forall (z1 z2 : Z), (z1 =? z2)%Z = true -> z1 = z2. Proof. lia. Qed.
Lemma Z_eqb_neq_corr: forall (z1 z2 : Z), (z1 =? z2)%Z = false-> z1 <>z2. Proof. lia. Qed.

