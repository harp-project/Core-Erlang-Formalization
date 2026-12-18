(**
  This file contains numerous semantic properties about the frame stack semantics
  (labelled version) of Core Erlang.
*)
From CoreErlang.FrameStack Require Export
    LabeledTermination
    SubstSemanticsLabeled.
From stdpp Require Export list option.
Import ListNotations.

(** The only BIFs that create atoms are `list_to_atom` and `binary_to_atom`,
    and both of them have a single atom as the side effect's argument *)
(** The atom creation side effects of `eval_convert`, `eval_conversion` and
    `eval` (and thus of a reduction step) contain a single atom. *)
Lemma eval_convert_ac : forall m f vl r l0,
  eval_convert m f vl = (r, Some ((AtomCreation, l0) : SideEffect)) ->
  exists av, l0 = [VLit (Atom av)].
Proof.
  intros m f vl r l0 Heval. unfold eval_convert in Heval.
  repeat break_match_hyp; inv Heval; try (by eexists).
Qed.

Lemma eval_conversion_ac : forall m f vl r l0,
  eval_conversion m f vl = (r, Some ((AtomCreation, l0) : SideEffect)) ->
  exists av, l0 = [VLit (Atom av)].
Proof.
  intros m f vl r l0 Heval. unfold eval_conversion in Heval.
  repeat break_match_hyp; inv Heval; try (by eexists).
Qed.

Lemma eval_ac : forall m f vl r l0,
  eval m f vl = Some (r, Some ((AtomCreation, l0) : SideEffect)) ->
  exists av, l0 = [VLit (Atom av)].
Proof.
  intros m f vl r l0 Heval. unfold eval in Heval.
  destruct (convert_string_to_code (m, f)); try (inv Heval; fail).
  all: first [ (unfold eval_io in Heval; repeat break_match_hyp; inv Heval; fail)
             | (inv Heval; eapply eval_convert_ac; eassumption)
             | (inv Heval; eapply eval_conversion_ac; eassumption) ].
Qed.

Lemma side_effect_ac_value : forall fs r fs' r' l0,
  ⟨ fs, r ⟩ -⌊ Some ((AtomCreation, l0):SideEffect) ⌋->ₗ ⟨ fs', r' ⟩ ->
  exists av, l0 = [VLit (Atom av)].
Proof.
  intros fs r fs' r' l0 Hstep. inversion Hstep;
  unfold create_result in *; simpl in *; subst.
  - destruct ident; try discriminate.
    + case_match; congruence.
    + destruct m; try discriminate.
      destruct l; try discriminate.
      destruct f; try discriminate.
      destruct l; try discriminate.
      eapply eval_ac. symmetry. eassumption.
    + unfold primop_eval in *.
      destruct (convert_primop_to_code f); try discriminate.
      all: destruct (eval_primop_error f vl); try discriminate.
    + destruct v; try discriminate.
      destruct (params =? (length vl))%nat; try discriminate.
  - destruct ident; try discriminate.
    + case_match; congruence.
    + destruct m; try discriminate.
      destruct l; try discriminate.
      destruct f; try discriminate.
      destruct l; try discriminate.
      eapply eval_ac. symmetry. eassumption.
    + unfold primop_eval in *.
      destruct (convert_primop_to_code f); try discriminate.
      all: destruct (eval_primop_error f (vl ++ [v])); try discriminate.
    + destruct v0; try discriminate.
      destruct (params =? (length (vl ++ [v])))%nat; try discriminate.
Qed.

(** Transitivity of the `k`-step relation: the traces are concatenated. *)
Theorem transitive_eval_labeled :
  forall {n e e'} l {fs fs'}, ⟨ fs, e ⟩ -[ n, l ]->ₗ ⟨ fs', e' ⟩ ->
  forall {n' e''} l' {fs''},  ⟨ fs', e' ⟩ -[ n', l' ]->ₗ ⟨ fs'', e'' ⟩
->
  ⟨ fs, e ⟩ -[ n + n', l ++ l' ]->ₗ ⟨ fs'', e'' ⟩.
Proof.
  intros n Fs Fs' l e e' IH.
  induction IH as [fs e | fs e fs' e' fs'' e'' k l l' s Hstep Hrest IHrest Hl];
    intros n' e''' l'' fs''' Hnext; auto using app_nil_l.
  simpl. econstructor. exact Hstep. apply IHrest. exact Hnext.
  destruct s; rewrite Hl; auto.
Qed.

(** Transitivity of the reflexive-transitive closure. *)
Corollary transitive_any_eval_labeled :
  forall {e e'} l {fs fs'}, ⟨ fs, e ⟩ -[ l ]->ₗ* ⟨ fs', e' ⟩ ->
  forall {e''} l' {fs''},  ⟨ fs', e' ⟩ -[ l' ]->ₗ* ⟨ fs'', e'' ⟩
->
  ⟨ fs, e ⟩ -[ l ++ l' ]->ₗ* ⟨ fs'', e'' ⟩.
Proof.
  intros e e' l fs fs' [k1 Hsteps1] e'' l' fs'' [k2 Hsteps2].
  exists (k1 + k2). exact (transitive_eval_labeled _ Hsteps1 _ Hsteps2).
Qed.

(** The labeled semantics is deterministic: the label and the next
    configuration are unique. *)
Theorem step_determinism_labeled {e e' l fs fs'} :
  ⟨ fs, e ⟩ -⌊ l ⌋->ₗ ⟨ fs', e' ⟩ ->
  (forall {l' fs'' e''}, ⟨ fs, e ⟩ -⌊ l' ⌋->ₗ ⟨ fs'', e'' ⟩
  -> l = l' /\ fs'' = fs' /\ e'' = e').
Proof.
  intro Hstep. inv Hstep; intros l' fs'' e'' Hstep'; inv Hstep'; auto; try congruence.
  1-2: rename select (Some (e', _) = _) into Hres; rewrite <- Hres in *; invSome; auto.
  rename select (match_pattern_list _ _ = Matches vs') into Hm. rewrite Hm in *. invMatch. auto.
Qed.

(** Results in the empty frame stack cannot be reduced further. *)
Lemma value_nostep_labeled v :
  is_result v ->
  forall fs' v' l, ⟨[], v⟩ -⌊l⌋->ₗ ⟨fs' , v'⟩ -> False.
Proof.
  intros Hres fs' v' l' HD. inversion Hres; subst; inversion HD.
Qed.

(** Determinism of the `k`-step relation (including the traces). *)
Theorem step_rt_determinism_labeled {r r' fs fs' l k} :
  ⟨fs, r⟩ -[k, l]->ₗ ⟨fs', r'⟩
->
  (forall {fs'' r'' l''}, ⟨fs, r⟩ -[k, l'']->ₗ ⟨fs'', r''⟩ -> l = l'' /\ fs' = fs'' /\ r' = r'').
Proof.
  intro Hsteps. induction Hsteps as [fs e | fs e fs' e' fs''' e''' k l l' s Hstep Hrest IHrest Hl];
    intros fs'' r'' l'' Hsteps'.
  * inv Hsteps'. firstorder.
  * inv Hsteps'.
    rename select (⟨ fs, e ⟩ -⌊ _ ⌋->ₗ ⟨ _, _ ⟩) into Hstep'.
    pose proof (step_determinism_labeled Hstep Hstep') as [Hs [Hfs He]]. subst.
    rename select (⟨ fs', e' ⟩ -[ k, _ ]->ₗ ⟨ _, _ ⟩) into Hrest'.
    specialize (IHrest _ _ _ Hrest') as [Hl' [Hfs' He']]. subst.
    firstorder.
Qed.

(** The result of a parameter list frame with closed values is closed. *)
Lemma create_result_closed :
  forall vl ident r eff,
    Forall (fun v => VALCLOSED v) vl ->
    ICLOSED ident ->
    Some (r, eff) = (create_result ident vl) ->
    REDCLOSED r.
Proof.
  intros vl ident r eff Hall Hi Heq.
  destruct ident; simpl in *; try invSome.
  1-3: constructor; auto.
  1-2: do 2 constructor; auto.
  * now apply (indexed_to_forall _ (fun v => VALCLOSED v) VNil).
  * apply deflatten_keeps_prop in Hall.
    apply make_val_map_keeps_prop in Hall.
    rewrite indexed_to_forall in Hall. Unshelve. 2: exact (VNil, VNil).
    intros i Hi'. specialize (Hall i Hi').
    replace VNil with (fst (VNil, VNil)) by auto. rewrite map_nth.
    destruct nth. apply Hall.
  * apply deflatten_keeps_prop in Hall.
    apply make_val_map_keeps_prop in Hall.
    rewrite indexed_to_forall in Hall. Unshelve. 2: exact (VNil, VNil).
    intros i Hi'. specialize (Hall i Hi').
    replace VNil with (snd (VNil, VNil)) by auto. rewrite map_nth.
    destruct nth. apply Hall.
  * case_match; inv Heq.
    scope_solver.
    unfold badarg. do 4 scope_solver_step.
    constructor. by apply indexed_to_forall.
    by scope_solver_step.
  * inv Hi. destruct m, f; try destruct l; try destruct l0; try invSome.
    all: try (eapply eval_is_closed_result; [eassumption | symmetry; eassumption]).
    all: apply badarg_closed; repeat (apply Forall_cons; auto).
    all: apply meta_to_cons_closed; auto.
  * destruct (primop_eval f vl) eqn: p.
    - inv Heq.
      eapply (closed_primop_eval f vl r eff Hall).
      assumption.
    - inv Heq.
  * inversion Hi; subst; clear Hi. destruct v; unfold badfun; try invSome.
    1-8, 10: scope_solver.
    break_match_hyp; invSome.
    - rename select ((_ =? _) = true) into Hlen.
      constructor. destruct_scopes.
      apply -> subst_preserves_scope_exp. eassumption.
      apply Nat.eqb_eq in Hlen. rewrite Hlen.
      replace (Datatypes.length ext + Datatypes.length vl + 0) with
              (length (convert_to_closlist ext ++ vl)).
      2: { unfold convert_to_closlist.
           rewrite length_app, length_map. lia.
      }
      apply scoped_list_idsubst. apply Forall_app; split; auto.
      now apply closlist_scope.
    - unfold badarity. constructor. scope_solver.
      by apply meta_to_cons_closed. scope_solver.
Qed.

(** The result of a segment evaluation is scoped in the context of its
    value and size. *)
Lemma segment_to_bitstring_scope Γ v vsize unit type endian r:
  VAL Γ ⊢ v ->
  VAL Γ ⊢ vsize ->
  segment_to_bitstring v vsize unit type endian = Some r ->
  RED Γ ⊢ r.
Proof.
  intros Hv Hsize Hseg. unfold segment_to_bitstring in Hseg; repeat case_match; invSome.
  all: by scope_solver.
Qed.

(** Reduction steps preserve the closedness of the frame stack and the
    redex. *)
Theorem step_closedness_labeled : forall F e F' e' l,
   ⟨ F, e ⟩ -⌊l⌋->ₗ ⟨ F', e' ⟩ -> FSCLOSED F -> REDCLOSED e
->
  FSCLOSED F' /\ REDCLOSED e'.
Proof.
  intros F e F' e' l Hstep. induction Hstep; intros Hcl1 Hcl2;
  destruct_scopes; destruct_foralls; split; auto.
  all: cbn; try (repeat constructor; now auto).
  all: try now (foralls_to_Foralls; do 2 (constructor; auto)).
  * do 2 (constructor; auto).
    apply Forall_app; auto.
  * eapply create_result_closed; eauto.
  * eapply create_result_closed. 3: eassumption. apply Forall_app; auto. auto.
  * do 2 (constructor; auto).
    rename select (forall i, _ -> EXPCLOSED (nth i (map fst _) _)) into Hfst.
    rename select (forall i, _ -> EXPCLOSED (nth i (map snd _) _)) into Hsnd.
    epose proof (Forall_pair _ _ _ _ _ Hfst Hsnd) as Hpairs.
    apply Forall_cons_iff in Hpairs as [[He1 He2] Hel].
    constructor; auto. now apply flatten_keeps_prop.
  * constructor.
    rename select (forall i, _ -> EXPCLOSED (nth i (map fst _) _)) into Hfst.
    apply (Hfst 0). slia.
  * constructor. apply -> subst_preserves_scope_exp.
    eassumption.
    now apply scoped_list_idsubst.
  * constructor; auto. constructor.
    now rewrite Nat.add_0_r in *.
  * rename select (forall i, _ -> EXP _ ⊢ nth i (map (snd ∘ fst) _) _) into Hguard.
    rename select (forall i, _ -> EXP _ ⊢ nth i (map snd _) _) into Hbody.
    setoid_rewrite Nat.add_0_r in Hguard.
    setoid_rewrite Nat.add_0_r in Hbody.
    do 2 (constructor; auto).
    now apply clause_scope.
  * do 2 (constructor; auto).
    rename select (match_pattern_list _ _ = Matches _) into Hm.
    rename select (_ /\ EXP _ ⊢ e1 /\ EXP _ ⊢ e2) into Hclause.
    destruct Hclause as [_ [_ He2]].
    apply -> subst_preserves_scope_exp. exact He2.
    eapply match_pattern_list_scope in Hm as Hmatch. 2: eassumption.
    apply match_pattern_list_length in Hm. rewrite Hm.
    now apply scoped_list_idsubst.
  * constructor.
    rename select (match_pattern_list _ _ = Matches _) into Hm.
    rename select (_ /\ EXP _ ⊢ e1 /\ EXP _ ⊢ e2) into Hclause.
    destruct Hclause as [_ [He1 _]].
    apply -> subst_preserves_scope_exp. exact He1.
    erewrite match_pattern_list_length. 2: exact Hm.
    apply scoped_list_idsubst.
    eapply match_pattern_list_scope; eassumption.
  * rename select (segment_to_bitstring _ _ _ _ _ = Some _) into Hseg.
    by eapply segment_to_bitstring_scope in Hseg.
  * constructor. apply -> subst_preserves_scope_exp.
    eassumption.
    rewrite Nat.add_0_r.
    rename select (forall i, _ -> EXP _ ⊢ nth i (map snd _) _) into Hl.
    replace (length l) with
            (length (convert_to_closlist (map (fun '(x, y) => (0, x, y)) l))).
    2: {
      unfold convert_to_closlist. now do 2 rewrite length_map.
    }
    apply scoped_list_idsubst.
    apply closlist_scope. rewrite length_map. intros i Hi.
    specialize (Hl i Hi). rewrite Nat.add_0_r in *.
    do 2 rewrite map_map.
    remember (fun x : nat * Exp => (snd ∘ fst) (let '(x0, y) := x in (0, x0, y)))
    as F.
    remember (fun x : nat * Exp => snd (let '(x0, y) := x in (0, x0, y)))
    as G.
    replace 0 with (F (0, ˝VNil)) by (subst;auto).
    replace (˝VNil) with (G (0, ˝VNil)) by (subst;auto).
    do 2 rewrite map_nth.
    replace 0 with (fst (0, ˝VNil)) in Hl by (subst;auto).
    replace (˝VNil) with (snd (0, ˝VNil)) in Hl by (subst;auto).
    do 2 rewrite map_nth in Hl.
    subst; cbn in *. destruct (nth i l (0, ˝ VNil)). auto.
  * constructor. apply -> subst_preserves_scope_exp.
    eassumption.
    now apply scoped_list_idsubst.
  * constructor. apply -> subst_preserves_scope_exp.
    eassumption.
    repeat apply cons_scope; auto. destruct class; constructor.
  * rewrite Nat.add_0_r in *. do 2 (constructor; auto).
Qed.

(** The same for multiple steps. *)
Theorem step_any_closedness_labeled : forall Fs Fs' e v k l,
   ⟨ Fs, e ⟩ -[k , l]->ₗ ⟨Fs', v⟩ -> FSCLOSED Fs -> REDCLOSED e
->
  REDCLOSED v /\ FSCLOSED Fs'.
Proof.
  intros Fs Fs' e v k l Hsteps.
  induction Hsteps as [fs e | fs e fs' e' fs'' e'' k l l' s Hstep Hrest IHrest Hl];
    intros Hfs He; auto.
  apply step_closedness_labeled in Hstep as [Hfs' He']; auto.
Qed.

(** The same for the reflexive-transitive closure. *)
Corollary step_any_non_terminal_closedness : forall F e l F' e',
   ⟨ F, e ⟩ -[ l ]->ₗ* ⟨ F', e' ⟩ -> FSCLOSED F -> REDCLOSED e
-> REDCLOSED e' /\ FSCLOSED F'.
Proof.
  intros F e l F' e' [k Hsteps] HF He.
  eapply step_any_closedness_labeled; eassumption.
Qed.

(** Reverse transitivity: by determinism, the remaining part of a longer
    evaluation starts from the configuration reached by a shorter one. *)
Lemma transitive_eval_rev_labeled : forall Fs Fs' e e' k1 l1,
  ⟨ Fs, e ⟩ -[k1 , l1]->ₗ ⟨ Fs', e' ⟩->
  forall Fs'' e'' k2 l2,
  ⟨ Fs, e ⟩ -[k1 + k2 , l1 ++ l2]->ₗ ⟨ Fs'', e'' ⟩
->
  ⟨ Fs', e' ⟩ -[k2 , l2]->ₗ ⟨ Fs'', e'' ⟩.
Proof.
  intros Fs Fs' e e' k1 l1 Hsteps.
  induction Hsteps as [fs e | fs e fs' e' fs'' e'' k l l' s Hstep Hrest IHrest Hl].
  - intros Fs'' e'' k2 l2 Hsteps'. simpl in Hsteps'. apply Hsteps'.
  - intros Fs''' e''' k2 l2 Hsteps'. rewrite Nat.add_succ_l in Hsteps'.
    inversion Hsteps' as [|? ? ? ? ? ? ? ? ? s' Hst Hrt Heq]; subst.
    destruct (step_determinism_labeled Hstep Hst) as [Hs [Hfs He]]. subst.
    eapply IHrest.
    destruct s'; simpl in Heq; [inv Heq|subst]; assumption.
Qed.

(** Frame independence: reduction steps (and evaluations) do not depend on the
    bottom of the frame stack, which can be replaced or extended. *)
Lemma frame_indep_step_labeled : forall e F F' Fs e' l,
  ⟨ F :: Fs, e ⟩ -⌊l⌋->ₗ ⟨ F' :: Fs, e' ⟩
->
  forall Fs', ⟨ F :: Fs', e ⟩ -⌊l⌋->ₗ ⟨ F' :: Fs', e' ⟩.
Proof.
  intros e F F' Fs e' l Hstep Fs'. inv Hstep.
  all: try constructor; auto; subst.
  all: try (exfalso; eapply cons_neq; eassumption).
  all: try (exfalso; eapply cons_neq; symmetry; eassumption).
Qed.

Lemma frame_indep_red_labeled : forall e F Fs e' l,
  ⟨ F :: Fs, e ⟩ -⌊l⌋->ₗ ⟨ Fs, e' ⟩
->
  forall Fs', ⟨ F :: Fs', e ⟩ -⌊l⌋->ₗ ⟨ Fs', e' ⟩.
Proof.
  intros e F Fs e' l Hstep Fs'. inv Hstep.
  all: try constructor; auto.
  all: try (exfalso; eapply cons_neq; eassumption).
  all: put (@length Frame : FrameStack -> nat) on H2 as H2L; simpl in H2L; lia.
Qed.

Theorem frame_indep_core_labeled : forall k e Fs Fs' v l,
  ⟨ Fs, e ⟩ -[k , l]->ₗ ⟨ Fs', v ⟩
->
  forall Fs'', ⟨ Fs ++ Fs'', e ⟩ -[k , l]->ₗ ⟨ Fs' ++ Fs'', v ⟩.
Proof.
  induction k as [|k IHk]; intros e Fs Fs' v l Hsteps Fs''.
  * inv Hsteps. constructor.
  * inv Hsteps; inv H0.
    all: try now (simpl; econstructor; try constructor; auto).
    21: { eapply IHk in H1; simpl in *. econstructor.
      apply eval_step_case_not_match. auto. eassumption. reflexivity. }
    all: try (eapply IHk in H1; simpl in *; econstructor).
    all: try constructor.
    all: try apply H1; auto.
Qed.

Corollary frame_indep_nil_labeled : forall k e Fs v l,
  ⟨ Fs, e ⟩ -[k , l]->ₗ ⟨ [], v ⟩
->
  forall Fs', ⟨ Fs ++ Fs', e ⟩ -[k , l]->ₗ ⟨ Fs', v ⟩.
Proof.
  intros k e Fs v l Hsteps Fs'. eapply frame_indep_core_labeled in Hsteps. exact Hsteps.
Qed.

(** Evaluating the already evaluated (value) parameters of a parameter list
    frame takes `2` steps per value, and produces no side effects. *)
Lemma params_eval_labeled :
  forall vals ident vl exps e Fs (v : Val),
  ⟨ FParams ident vl ((map VVal vals) ++ e :: exps) :: Fs, RValSeq [v]⟩ -[1 + 2 * length vals , []]->ₗ
  ⟨ FParams ident (vl ++ v :: vals) exps :: Fs, e⟩.
Proof.
  induction vals as [|v' vals IHvals]; simpl; intros ident vl exps e Fs v.
  * econstructor. econstructor. constructor. simpl. auto.
  * specialize (IHvals ident (vl ++ [v]) exps e Fs v').
    econstructor. constructor.
    econstructor. constructor.
    rewrite <- app_assoc in IHvals.
    replace (length vals + S (length vals + 0)) with
            (1 + 2*length vals) by lia. apply IHvals.
    all: simpl; auto.
Qed.

(** After evaluating the last value parameters, the result of the frame is
    created (with its side effect). *)
Lemma params_eval_create_labeled :
  forall vals ident vl Fs (v : Val) r eff',
  Some (r, eff') = create_result ident (vl ++ v :: vals) ->
  ⟨ FParams ident vl (map VVal vals) :: Fs, RValSeq [v]⟩ -[1 + 2 * length vals, option_cons eff' [] ]->ₗ
  ⟨ Fs, r ⟩.
Proof.
  induction vals as [|v' vals IHvals]; simpl; intros ident vl Fs v r eff' Hres.
  * econstructor. econstructor. exact Hres. constructor.
    reflexivity.
  * specialize (IHvals ident (vl ++ [v]) Fs v'). inv Hres.
    econstructor. constructor.
    econstructor. constructor; auto.
    rewrite <- app_assoc in IHvals.
    replace (length vals + S (length vals + 0)) with
            (1 + 2*length vals) by lia. eapply IHvals; eauto.
    reflexivity. reflexivity.
Qed.

(** A step followed by termination in `k` steps is termination in `k + 1`
    steps (with the label of the step at the front of the trace). *)
Lemma terminates_in_k_step_labeled :
  forall fs e fs' e' k sl l, ⟨ fs, e ⟩ -⌊ l ⌋->ₗ ⟨ fs', e' ⟩ ->
  ⟨ fs', e' ⟩ sl – k ↓ ->
  ⟨ fs, e ⟩ (option_cons l sl) – S k ↓.
Proof.
  intros fs e fs' e' k sl l Hstep. induction Hstep.
  all: econstructor; eassumption.
Qed.

(** The inductive termination relation (`LabeledTermination.v`) is
    equivalent to termination expressed with the labeled semantics. *)
Theorem semantic_iff_termination_labeled :
  forall k e fs l, terminates_in_k_sem_labeled fs e k l <-> ⟨ fs, e ⟩ l – k ↓.
Proof.
  split.
  {
    revert e fs l. induction k as [|k IHk]; intros e fs l Hsem.
    * destruct Hsem as [res [Hres HD]].
      inversion HD; subst. now constructor.
    * destruct Hsem as [res [Hres HD]].
      inversion HD; subst.
      assert (terminates_in_k_sem_labeled fs' e' k l0) as Hsem'. {
        eexists. split; eassumption.
      }
      apply IHk in Hsem'.
      eapply terminates_in_k_step_labeled.
      apply H0. apply Hsem'.
  }
  {
    intros Hterm. induction Hterm.
    all: try destruct IHHterm as [res0 [Hres0 HD]].
    all: try (now eexists; split;
                  [eassumption | econstructor;
                      [now constructor | eassumption | reflexivity]]).
    * eexists. split.
      - eassumption.
      - econstructor. econstructor; try eassumption.
        eassumption.
        destruct l; reflexivity.
    * eexists. split.
      - exact Hres0.
      - econstructor. econstructor; eassumption.
        eassumption.
        destruct l; reflexivity.
    * eexists. split.
      - eassumption.
      - econstructor. constructor; eassumption.
        eassumption.
        reflexivity.
    * eexists. split.
      - eassumption.
      - econstructor. constructor; eassumption.
        eassumption.
        reflexivity.
    * eexists. split.
      - eassumption.
      - econstructor. constructor; eassumption.
        eassumption.
        reflexivity.
    * eexists. split.
      - eassumption.
      - econstructor.
  }
Qed.

(** Termination is preserved by reduction steps: the step count decreases,
    and the label of the step is removed from the trace. *)
Lemma terminates_step_labeled :
  forall n fs e l, ⟨ fs, e ⟩ l – n ↓ -> forall fs' e' l', ⟨fs, e⟩ -⌊l'⌋->ₗ ⟨fs', e'⟩
->
  ⟨ fs', e' ⟩ (option_tail l' l) – n - 1↓.
Proof.
  intros n fs e l Hterm fs' e' l' Hstep.
  apply semantic_iff_termination_labeled in Hterm as [res [Hres Hsteps]]. destruct n.
  * inv Hsteps. inversion Hres; subst; inversion Hstep.
  * inv Hsteps.
    pose proof (step_determinism_labeled Hstep H0) as [Hs [Hfs He]]. subst.
    apply semantic_iff_termination_labeled.
    destruct s; simpl; rewrite Nat.sub_0_r; eexists; eauto.
Qed.

(** The same for multiple steps (`term_step_term_labeled` states it with
    `skipn` instead of an explicit trace decomposition). *)
Lemma term_step_term_no_skip :
  forall k n fs e l1 l2, ⟨ fs, e ⟩ l1 ++ l2 – n ↓ 
  -> forall fs' e' , ⟨fs, e⟩ -[k , l1]->ₗ ⟨fs', e'⟩
->
  ⟨ fs', e' ⟩ l2 – n - k ↓.
Proof.
  induction k as [|k IHk]; intros n fs e l1 l2 Hterm fs' e' Hsteps;
    inversion Hsteps; subst; auto.
  * rewrite Nat.sub_0_r. auto.
  * replace (n - S k) with ((n - 1) - k) by lia.
    eapply terminates_step_labeled in H0; [|exact Hterm].
    eapply IHk; [|exact H1]. destruct s; exact H0.
Qed.

Lemma term_step_term_labeled :
  forall k n fs e l l1, ⟨ fs, e ⟩ l – n ↓ 
  -> forall fs' e' , ⟨fs, e⟩ -[k , l1]->ₗ ⟨fs', e'⟩
->
  ⟨ fs', e' ⟩ skipn (length l1) l – n - k ↓.
Proof.
  induction k as [|k IHk]; intros n fs e l l1 Hterm fs' e' Hsteps;
    inversion Hsteps; subst; auto.
  * rewrite Nat.sub_0_r. auto.
  * replace (n - S k) with ((n - 1) - k) by lia.
    eapply terminates_step_labeled in H0; [|exact Hterm].
    eapply IHk in H1; [|exact H0].
    destruct s; simpl in *.
    - destruct l; simpl in *.
      + by rewrite drop_nil in H1.
      + exact H1.
    - exact H1.
Qed.

(** Conversely, an evaluation followed by termination is termination (with the
    concatenated traces). *)
Lemma step_term_term_labeled :
  forall k n fs e fs' e' l1 l2,
  ⟨fs, e⟩ -[k , l1]->ₗ ⟨fs', e'⟩ -> ⟨ fs', e' ⟩ l2 – n - k ↓ -> n >= k 
->
  ⟨ fs, e ⟩ l1 ++ l2 – n ↓.
Proof.
  intros k n fs e fs' e' l1 l2 Hsteps Hterm Hle. apply semantic_iff_termination_labeled.
  apply semantic_iff_termination_labeled in Hterm as [res [Hres Hsteps']].
  pose proof (transitive_eval_labeled _ Hsteps _ Hsteps') as Hall.
  replace (k + (n - k)) with n in Hall by lia.
  eexists. eauto.
Qed.

Lemma step_term_term_plus_labeled :
  forall k k2 fs e fs' e' l1 l2, 
  ⟨fs, e⟩ -[k , l1]->ₗ ⟨fs', e'⟩ -> ⟨ fs', e' ⟩ l2 – k2 ↓
->
  ⟨ fs, e ⟩ l1 ++ l2 – k + k2 ↓.
Proof.
  intros k k2 fs e fs' e' l1 l2 Hsteps Hterm. apply semantic_iff_termination_labeled.
  apply semantic_iff_termination_labeled in Hterm as [res [Hres Hsteps']].
  pose proof (transitive_eval_labeled _ Hsteps _ Hsteps') as Hall.
  eexists. eauto.
Qed.

(** The result of a parameter list frame is a result or an expression (i.e.,
    never `RBox`). *)
Lemma create_result_is_not_box :
  forall ident vl r eff',
  Some (r, eff') = create_result ident vl ->
  is_result r \/
  (exists e, r = RExp e).
Proof.
  destruct ident; intros vl r eff' Hres; simpl in *; try invSome; auto.
  1: destruct construct_bitstring; invSome.
  3: destruct m, f; try destruct l; try destruct l0; try invSome.
  all: try now (do 2 constructor).
  * symmetry in Hres; eapply eval_is_result in Hres; auto.
  * symmetry in Hres. apply primop_eval_is_exception in Hres as [exc ->].
    left. destruct exc as [[? ?] ?]; auto.
  * inv Hres. destruct v; try invSome; try now (do 2 constructor).
    break_match_hyp; invSome.
    - right. eexists. reflexivity.
    - left. constructor.
Qed.

(** Auxiliary lemmas for `term_empty_labeled`: the evaluation of a parameter
    list frame (and of a `case` frame) terminates independently of the rest of
    the frame stack, if its subexpressions do (given as an induction
    hypothesis). *)
Lemma Private_params_exp_eval :
  forall exps ident vl Fs (e : Exp) n (l : SideEffectList),
  ⟨ FParams ident vl exps :: Fs, e ⟩ l – n ↓ ->
  (forall m : nat,
  m < S n ->
  forall (Fs : FrameStack) (e : Exp) (ll : SideEffectList),
  ⟨ Fs, e ⟩ ll – m ↓ ->
  exists (res : Redex) (k : nat) (l : SideEffectList),
    is_result res /\ ⟨ [], e ⟩ -[ k , l ]->ₗ ⟨ [], res ⟩ /\ k <= m) ->
  exists res k l, is_result res /\
  ⟨ FParams ident vl exps :: Fs, e⟩ -[k , l]->ₗ
  ⟨ Fs, res ⟩ /\ k <= n.
Proof.
  induction exps as [|e' exps IHexps]; intros ident vl Fs e n l Hterm IH.
  * apply IH in Hterm as H'. 2: lia.
    destruct H' as [res [k [ll [Hres [Hd Hlt]]]]].
    eapply frame_indep_nil_labeled in Hd.
(*    specialize (H1 _ _ _ _ _ Hd).
    eapply H1 in H. *)
    eapply term_step_term_labeled in Hterm. 2: exact Hd. simpl in *.
    inv Hres.
    - do 3 eexists. split. 2: split.
      2: {
        eapply transitive_eval_labeled. exact Hd.
        eapply step_trans. constructor. reflexivity. apply step_refl.
        reflexivity.
      }
      auto.
      inv Hterm. lia.
    - destruct vs. 2: destruct vs. 1, 3: inv Hterm. (* vs is a singleton *)
      inv Hterm.
      destruct (create_result_is_not_box ident (vl ++ [v]) res l0) as [Hres' | [e'' ->]]; auto.
      + do 3 eexists. split. 2: split.
        2: {
          eapply transitive_eval_labeled. exact Hd.
          eapply step_trans. econstructor. eassumption. apply step_refl.
          reflexivity.
        }
        auto.
        lia.
      (* if create_result was a function application: *)
      + apply IH in H6 as H6'.
        destruct H6' as [res2 [k2 [l2 [Hres2 [Hd2 Hlt2]]]]]. 2: lia.
        eapply frame_indep_nil_labeled in Hd2.
        eapply term_step_term_labeled in H6. 2: exact Hd2.
        do 3 eexists. split. 2: split.
        2: {
          eapply transitive_eval_labeled. exact Hd.
          eapply step_trans. econstructor. eassumption.
          exact Hd2. reflexivity.
        }
        auto.
        lia.
  * (* same as above *)
    apply IH in Hterm as H'. 2: lia.
    destruct H' as [res [k [ll [Hres [Hd Hlt]]]]].
    eapply frame_indep_nil_labeled in Hd.
    eapply term_step_term_labeled in Hterm. 2: exact Hd. simpl in *.
    inv Hres.
    - do 3 eexists. split. 2: split.
      2: {
        eapply transitive_eval_labeled. exact Hd.
        eapply step_trans. constructor. reflexivity. apply step_refl.
        reflexivity.
      }
      auto.
      inv Hterm. lia.
    (* up to this point*)
    - destruct vs. 2: destruct vs. 1, 3: inv Hterm.
      inv Hterm. apply IHexps in H6 as [res2 [k2 [l2 [Hres2 [Hd2 Hlt2]]]]].
      2: {
        intros m Hm Fs' e0 ll0 Hterm'. eapply IH. lia. eassumption.
      }
      do 3 eexists. split. 2: split.
      2: {
        eapply transitive_eval_labeled. exact Hd.
        eapply step_trans. constructor. exact Hd2.
        reflexivity.
      }
      auto.
      lia.
Qed.

(** If `l0` is a prefix of `l1`, then `l1` is `l0` followed by the rest of
    `l1`.
    NOTE: this could be in `Basics.v`, but it depends on stdpp's `prefix_of`,
    which is not imported there. *)
Proposition prefix_drop : forall {A} (l0 l1 : list A) ,
            l0 `prefix_of` l1 -> 
            forall l2,
              l2 = drop (length l0) l1 ->
              l1 = l0 ++ l2 .
Proof.
  induction l0 as [|x l0 IHl0]; intros l1 Hpref l2 ->.
  - simpl. rewrite drop_0. reflexivity.
  - inv Hpref. simpl. rewrite drop_app_length.
    reflexivity.
Qed.

Lemma Private_params_exp_eval_empty :
  forall exps ident vl Fs (e : Exp) n l,
  ⟨ FParams ident vl exps :: Fs, e ⟩ l – n ↓ ->
  (forall m : nat,
  m < S n ->
  forall (Fs : FrameStack) (e : Exp) (l : SideEffectList),
  ⟨ Fs, e ⟩ l – m ↓ ->
  exists (res : Redex) (k : nat) (l' : SideEffectList),
    is_result res /\ ⟨ [], e ⟩ -[ k , l' ]->ₗ ⟨ [], res ⟩ /\ k <= m /\ l' `prefix_of` l) ->
  exists res k l', is_result res /\
  ⟨ [FParams ident vl exps], e⟩ -[k , l']->ₗ
  ⟨ [], res ⟩ /\ k <= n /\ l' `prefix_of` l.
Proof.
  induction exps as [|e' exps IHexps]; intros ident vl Fs e n l Hterm IH.
  * apply IH in Hterm as H'. 2: lia.
    destruct H' as [res [k [l' [Hres [Hd [Hlt Hpref]]]]]].
    eapply frame_indep_nil_labeled in Hd as Hlia.
    eapply frame_indep_nil_labeled in Hd.
    eapply term_step_term_labeled in Hterm as Hlia2. 2: exact Hlia. simpl in *.
    inv Hres.
    - do 3 eexists. split. 2: split. 3: split.
      2: {
        eapply transitive_eval_labeled. exact Hd.
        eapply step_trans. constructor. reflexivity. apply step_refl.
        reflexivity.
      }
      auto.
      inv Hlia2. lia.
      rewrite app_nil_r. assumption.
    - destruct vs. 2: destruct vs. 1, 3: inv Hlia2. (* vs is a singleton *)
      inv Hlia2.
      destruct (create_result_is_not_box ident (vl ++ [v]) res l0) as [Hres' | [e'' ->]].
      + auto.
      + do 3 eexists. split. 2: split. 3: split.
        2: {
          eapply transitive_eval_labeled. exact Hd.
          eapply step_trans. econstructor. eassumption. apply step_refl.
          reflexivity.
        }
        auto.
        lia.
        unfold option_cons in *.
        destruct l0. 2: rewrite app_nil_r; assumption.
        rewrite (prefix_drop _ _ Hpref _ H4).
        rewrite (cons_middle s l' ls). rewrite app_assoc.
        apply prefix_app_r. auto.
      (* if create_result was a function application: *)
      + apply IH in H6 as H6'. 2: lia.
        destruct H6' as [res2 [k2 [l2 [Hres2 [Hd2 [Hlt2 Hpref2]]]]]].
        eapply frame_indep_nil_labeled in Hd2 as Hlia3.
        eapply frame_indep_nil_labeled in Hd2.
        eapply term_step_term_labeled in H6. 2: exact Hlia3.
        do 3 eexists. split. 2: split. 3: split.
        2: {
          eapply transitive_eval_labeled. exact Hd.
          eapply step_trans. econstructor. eassumption.
          exact Hd2. reflexivity.
        }
        auto.
        lia. subst.
        unfold option_cons in *.
        destruct l0; rewrite (prefix_drop _ _ Hpref _ H4).
        ** do 2 rewrite cons_middle.
           apply prefix_app.
           apply prefix_app.
           assumption.
        ** apply prefix_app.
           assumption.
  * (* same as above *)
    apply IH in Hterm as H'. 2: lia.
    destruct H' as [res [k [l' [Hres [Hd Hlt]]]]].
    eapply frame_indep_nil_labeled in Hd as Hlia.
    eapply frame_indep_nil_labeled in Hd.
    eapply term_step_term_labeled in Hterm as Hlia2. 2: exact Hlia. simpl in *.
    inv Hres.
    - do 3 eexists. split. 2: split. 3: split.
      2: {
        eapply transitive_eval_labeled. exact Hd.
        eapply step_trans. constructor. reflexivity. apply step_refl.
        reflexivity.
      }
      auto.
      inv Hlia2. lia.
      destruct Hlt.
      rewrite app_nil_r.
      assumption.
    (* up to this point*)
    - destruct vs. 2: destruct vs. 1, 3: inv Hlia2.
      inv Hlia2.
      apply IHexps in H6 as [res2 [k2 [l2 [Hres2 [Hd2 Hlt2]]]]]; auto.
      2: {
        intros m Hm Fs' e0 l0 Hterm'. eapply IH. lia. eassumption.
      }
      do 3 eexists. split. 2: split. 3: split.
      2: {
        eapply transitive_eval_labeled. exact Hd.
        eapply step_trans. constructor.
        exact Hd2.
        reflexivity.
      }
      auto.
      lia.
      auto.
      destruct Hlt2 as [Hk2 Hpref2]. destruct Hlt as [Hk Hpref].
      rewrite (prefix_drop _ _ Hpref _ eq_refl).
      apply prefix_app.
      rewrite (prefix_drop _ _ Hpref2 _ eq_refl).
      apply prefix_app_r.
      by auto.
Qed.

Lemma Private_term_empty_case l:
  forall Fs (vs : ValSeq) n (ls : SideEffectList),
  (forall (m : nat) ,
  m < n ->
  forall (Fs : FrameStack) (e : Exp) (lss : SideEffectList),
  ⟨ Fs, e ⟩ lss – m ↓ -> exists (k : nat) (lsss : SideEffectList) , (⟨ [], e ⟩ lsss – k ↓) /\ k <= m 
      /\ lsss `prefix_of` lss )-> 
  ⟨ FCase1 l :: Fs, vs ⟩ ls – n ↓ -> (* this has to be value sequence, because 
                                   in case of not matching patterns, only
                                   this is usable *)
  exists res k l1, is_result res /\
  ⟨ [FCase1 l ], vs⟩ -[k , l1]->ₗ
  ⟨ [], res ⟩ /\ k <= n /\
  l1 `prefix_of` ls.
Proof.
  induction l; intros Fs vs n ls IH HD.
  * (* empty case *) inv HD. eexists. exists 1. eexists.
    split. 2: split. 2: econstructor; constructor.
    constructor; constructor. split. lia. apply prefix_nil.
  * inv HD.
    - (* matching first pattern *)
      apply IH in H6 as HH. 2: lia. destruct HH as [i [li [Hdgr [Hlt Hprefi]]]].
      apply semantic_iff_termination_labeled in Hdgr as [gr [Hgr Hdgr]]. (* guard result *)
      eapply frame_indep_nil_labeled in Hdgr as Hlia.
      eapply frame_indep_nil_labeled in Hdgr.
      eapply term_step_term_labeled in H6.
      2: exact Hlia. simpl in *. inv Hgr.
      + (* guard is an exception *) inv H6.
        exists (RExc (cl, v1, v2)), (1 + (i + 1)). eexists. split; auto. split.
        2: split. 2: lia.
        econstructor. constructor. exact H5. eapply transitive_eval_labeled.
        exact Hdgr. econstructor. constructor. congruence. constructor.
        1-2: reflexivity. rewrite <- app_nil_r. do 2 rewrite app_nil_r. assumption.
      + inv H6.
        ** (* guard is true *)
           apply IH in H7 as HH. 2: lia.
           destruct HH as [j [lj [Hdcl [Hlt2 Hprefj]]]].
           apply semantic_iff_termination_labeled in Hdcl as [clr [Hclr Hdcl]]. (* clause result *)
           eapply frame_indep_nil_labeled in Hdcl. simpl in *.
           assert (⟨ [FCase2 vs e2.[list_subst vs' idsubst] l], RValSeq [VLit "true"%string] ⟩ -[1 , []]->ₗ
           ⟨ [], e2.[list_subst vs' idsubst] ⟩) as Htrue. {
             econstructor. constructor. constructor.
             reflexivity.
           }
           epose proof (transitive_eval_labeled _ Hdgr _ Htrue) as Hguard.
           epose proof (transitive_eval_labeled _ Hguard _ Hdcl) as Hclause.
           exists clr, (1 + (i + 1 + j)). eexists. split; auto.
           split. 2: split. 2: lia.
           econstructor. apply eval_step_case_match; eassumption.
           eassumption. reflexivity. rewrite app_nil_r. destruct Hprefi. subst.
           apply prefix_app. rewrite drop_app_length in Hprefj. assumption.
        ** (* guard is not true *)
           edestruct IHl as [res [j [ls2 [Hres [HD [Htl Hpref]]]]]].
           2: eassumption.
           { intros. eapply IH. lia. eassumption. }
           exists res, (1 + (i + S j)). eexists. split. 2: split. auto. 2: split. 2: lia.
           econstructor. apply eval_step_case_match. eassumption.
           eapply transitive_eval_labeled. exact Hdgr.
           econstructor. apply eval_step_case_false. assumption. exact HD. reflexivity. reflexivity.
           destruct Hprefi. subst.
           apply prefix_app. rewrite drop_app_length in Hpref. assumption.
    - (* not matching first pattern *)
      apply IHl in H6 as [res [j [Hres [HD [Htl [Hlt Hpref]]]]]]; auto.
      2: {
        intros m Hm Fs' e lss Hterm'. eapply IH. lia. exact Hterm'.
      }
      exists res, (1 + j). eexists. split. 2: split. auto. 2: split. 2: lia.
      econstructor. now apply eval_step_case_not_match. exact Htl.
      reflexivity. assumption.
Qed.

(** If an expression terminates in a frame stack, then it also terminates in
    the empty frame stack, in at most as many steps, with a prefix of the
    trace. *)
Theorem term_empty_labeled : forall x Fs (e : Exp) (l : SideEffectList),
  ⟨ Fs, e ⟩ l – x ↓ ->
  exists k l', ⟨ [], e ⟩ l' – k ↓ /\ k <= x /\ l' `prefix_of` l.
Proof.
  induction x as [x IH] using Wf_nat.lt_wf_ind; intros Fs e l Hterm.
  (* the induction hypothesis in the form required by
     Private_params_exp_eval_empty *)
  assert (IHres : forall m, m < x -> forall Fs' (e' : Exp) l', ⟨ Fs', e' ⟩ l' – m ↓ ->
    exists res k l'', is_result res /\ ⟨ [], e' ⟩ -[ k , l'' ]->ₗ ⟨ [], res ⟩ /\
      k <= m /\ l'' `prefix_of` l'). {
    intros m Hm Fs' e' l' Hterm'.
    apply IH in Hterm' as [j [l'' [HD [Hj Hpref]]]]; auto.
    apply semantic_iff_termination_labeled in HD as [res [Hres Hr]].
    by do 3 eexists.
  }
  inv Hterm; try rename select (⟨ _, _ ⟩ _ – _ ↓) into Hrest.
  * do 2 eexists. split. constructor; auto. constructor. auto. split.
    lia. apply prefix_nil.
  * destruct el. (* tricks to avoid RBox *)
    - do 2 eexists. split. constructor.
      epose proof (cool_params_0 [] IValues [] _ None []) as Hcool. simpl in Hcool.
      eapply Hcool.
      congruence. reflexivity. do 2 constructor. auto. inv Hrest. split. lia.
      apply prefix_nil.
    - inv Hrest. destruct_scopes.
      eapply Private_params_exp_eval_empty in H7 as HH2; auto.
      2: { intros m Hm. apply IHres. lia. }
      destruct HH2 as [res [k [l' [Hres [Hd [Hlt Hpref]]]]]].
      do 2 eexists. split. do 2 constructor. congruence.
      eapply semantic_iff_termination_labeled. eexists.
      split. 2: exact Hd. auto. split. lia. assumption.
  * destruct el. (* proof is same as above, tricks to avoid RBox *)
    - do 2 eexists. split. constructor.
      epose proof (cool_params_0 [] ITuple [] _ None []) as Hcool. simpl in Hcool.
      eapply Hcool.
      congruence. reflexivity. do 4 constructor; auto. intros. inv Hrest.
      split. lia. apply prefix_nil.
    - inv Hrest. destruct_scopes.
      eapply Private_params_exp_eval_empty in H7 as HH2; auto.
      2: { intros m Hm. apply IHres. lia. }
      destruct HH2 as [res [k [l' [Hres [Hd [Hlt Hpref]]]]]].
      do 2 eexists. split. do 2 constructor. congruence.
      eapply semantic_iff_termination_labeled. eexists.
      split. 2: exact Hd. auto. split. lia. assumption.
  * destruct el. (* proof is same as above, tricks to avoid RBox *)
    - do 2 eexists. split. constructor.
      epose proof (cool_params_0 [] IBin [] _ None []) as Hcool. simpl in Hcool.
      eapply Hcool.
      congruence. reflexivity. do 4 constructor; auto. intros. inv Hrest.
      split. lia. apply prefix_nil.
    - inv Hrest. destruct_scopes.
      eapply Private_params_exp_eval_empty in H7 as HH2; auto.
      2: { intros m Hm. apply IHres. lia. }
      destruct HH2 as [res [k [l' [Hres [Hd [Hlt Hpref]]]]]].
      do 2 eexists. split. do 2 constructor. congruence.
      eapply semantic_iff_termination_labeled. eexists.
      split. 2: exact Hd. auto. split. lia. assumption.
  * do 2 eexists. split. do 5 constructor; slia. split. lia. apply prefix_nil.
  * destruct_scopes.
    eapply Private_params_exp_eval_empty in Hrest as HH2; auto.
    destruct HH2 as [res [k0 [l' [Hres [Hd [Hlt Hpref]]]]]].
    do 2 eexists. split. constructor.
    eapply semantic_iff_termination_labeled. eexists.
    split. 2: exact Hd. auto. split. lia. assumption.
  * (* Call is trickier, because first the module, then the function
       expression has to be evaluated *)
    destruct_scopes. apply IH in Hrest as HD1; auto.
    destruct HD1 as [k1 [l1 [D1 [Hlia1 Hpref]]]].
    apply semantic_iff_termination_labeled in D1 as [res1 [Hres1 Hr1]].
    eapply frame_indep_nil_labeled in Hr1 as Hr1'.
    eapply frame_indep_nil_labeled in Hr1.
    eapply term_step_term_labeled in Hrest.
    2: exact Hr1. simpl in *.
    inv Hres1.
    (* moduleexp Exception *)
    - inv Hrest. do 2 eexists. split. constructor.
      eapply step_term_term_plus_labeled. exact Hr1'. constructor.
      congruence. constructor. constructor; auto. split. lia.
      rewrite app_nil_r. assumption.
    (* moduleexp Value *)
    - inv Hrest.
      apply IH in H4 as HD2; auto. 2: lia.
      destruct HD2 as [k2 [l2 [D2 [Hlia2 Hpref2]]]].
      apply semantic_iff_termination_labeled in D2 as [res2 [Hres2 Hr2]].
      eapply frame_indep_nil_labeled in Hr2 as Hr2'.
      eapply frame_indep_nil_labeled in Hr2.
      eapply term_step_term_labeled in H4.
      2: exact Hr2. simpl in *.
      inv Hres2.
      (* funexp exception *)
      + inv H4. do 2 eexists. split. constructor.
        eapply step_term_term_plus_labeled. exact Hr1'. constructor.
        eapply step_term_term_plus_labeled. exact Hr2'. constructor.
        congruence. constructor. constructor; auto. split. lia.
        rewrite app_nil_r. destruct Hpref2 as [l3 Heq2]. symmetry in Heq2.
        epose proof (prefix_drop l1 l Hpref (l2 ++ l3) Heq2) as Hl.
        rewrite Hl. apply prefix_app. rewrite <- app_nil_r at 1.
        apply prefix_app. apply prefix_nil.
      (* moduleexp value *)
      + inv H4. destruct el. (* tricks to avoid RBox *)
        ** inv H6. rename H4 into Hcreate, H2 into Htrace.
           do 2 eexists. split.
           constructor.
           eapply step_term_term_plus_labeled. exact Hr1'. constructor.
           eapply step_term_term_plus_labeled. exact Hr2'. constructor.
           epose proof (cool_params_0 [] (ICall v f0) [] _ l0 []) as Hcool. simpl in Hcool.
           apply Hcool.
           congruence. exact Hcreate.
           (* here is this different from the previous *)
           simpl in Hcreate.
           destruct v, f0; try destruct l; try destruct l0; try destruct l3; try invSome; try constructor; auto.
           all: try (constructor; constructor; apply indexed_to_forall);
             try (constructor; [|constructor]; auto).
           -- destruct l4.
              ++ eapply eval_is_result; eauto.
              ++ invSome.
           -- destruct l4 eqn: a.
              ++ eapply eval_is_result; eauto.
              ++ invSome. unfold badfun.
                 eapply exception_is_result.
           -- destruct l4.
              ++ eapply eval_is_result; eauto.
              ++ invSome.
           -- destruct l4.
              ++ eapply eval_is_result; eauto.
              ++ invSome.
                 eapply exception_is_result.
           -- split. lia. destruct l0; simpl in Htrace; simpl.
              ++ destruct Hpref2 as [l3 Heq2]. rewrite Heq2 in Htrace.
                 symmetry in Heq2.
                 epose proof (prefix_drop _ _ Hpref _ Heq2) as Hl. rewrite Hl.
                 apply prefix_app. apply prefix_app.
                 rewrite drop_app_length in Htrace.
                 rewrite <- Htrace.
                 apply prefix_cons. apply prefix_nil.
              ++ destruct Hpref2 as [l3 Heq2]. rewrite Heq2 in Htrace.
                 symmetry in Heq2.
                 epose proof (prefix_drop _ _ Hpref _ Heq2) as Hl. rewrite Hl.
                 apply prefix_app. apply prefix_app. apply prefix_nil.
        ** inv H6.
           eapply Private_params_exp_eval_empty in H10 as HD3; auto.
           2: { intros m' Hm. apply IHres. lia. }
           destruct HD3 as [res3 [k3 [l3 [Hres3 [Hd3 [Hlt3 Hpref3]]]]]].
           do 2 eexists. split. 2: split.
           constructor.
           eapply step_term_term_plus_labeled. exact Hr1'. constructor.
           eapply step_term_term_plus_labeled. exact Hr2'. constructor.
           constructor. congruence.
           eapply semantic_iff_termination_labeled. eexists.
           split. 2: exact Hd3. auto. lia.
           destruct Hpref. subst.
           apply prefix_app. rewrite drop_app_length in *.
           destruct Hpref2. subst.
           apply prefix_app. rewrite drop_app_length in *.
           destruct Hpref3. subst.
           rewrite app_nil_end_deprecated at 1.
           apply prefix_app. apply prefix_nil.
  * destruct el. (* tricks to avoid RBox *)
    - inv Hrest. do 2 eexists. split. constructor. eapply cool_params_0.
      congruence. eassumption.
      (* here is this different from the previous *)
      simpl. constructor. 2: split. 2: lia. cbn in H3.
      destruct (primop_eval f []) eqn: pe. 2: invSome.
      destruct p. inv H3. eapply primop_eval_is_exception with (f:=f) in pe as []. subst. destruct x as [[] ?]. eauto.
      destruct l0; simpl.
      + assert (s :: ls = [s] ++ ls) as Hcons. {
                simpl. reflexivity.
               }
        rewrite Hcons.
        rewrite app_nil_end_deprecated at 1.
        apply prefix_app. apply prefix_nil.
      + apply prefix_nil.
    - inv Hrest. destruct_scopes.
      eapply Private_params_exp_eval_empty in H7 as HH2; auto.
      2: { intros m Hm. apply IHres. lia. }
      destruct HH2 as [res [k [l1 [Hres [Hd [Hlt Hpref]]]]]].
      do 2 eexists. split. do 2 constructor. congruence.
      eapply semantic_iff_termination_labeled. eexists.
      split. 2: exact Hd. auto. split. lia. assumption.
  (* application is harder, because first, the function parameter needs
     to be evaluated, then we do a case separation, whether l = [].
     Everytime an exception occurs, that needs to be propagated -> hence
     the number of case separations. *)
  * apply IH in Hrest as Hrest'. destruct Hrest' as [j [l1 [Hj [Hlt1 Hpref]]]]. 2: lia.
    apply semantic_iff_termination_labeled in Hj as [res [Hres Hr]].
    eapply frame_indep_nil_labeled in Hr as Hlia1.
    eapply frame_indep_nil_labeled in Hr. eapply term_step_term_labeled in Hrest.
    2: exact Hlia1. simpl in *.
    destruct l0. (* tricks to avoid RBox *)
    - inv Hres. (* exception result? *)
      + exists (2 + j). eexists. split. constructor.
        eapply step_term_term_labeled. simpl. exact Hr. 2: lia.
        replace (S j - j) with 1 by lia.
        constructor. reflexivity. constructor. auto.
        inv Hrest. split. lia.
        rewrite app_nil_r. assumption.
      + inv Hrest. inv H3. rename H2 into Htrace.
        destruct (create_result_is_not_box (IApp v) [] res l0) as [Hres | [e' ->]].
        ** assumption.
        ** exists (3 + j). eexists. split. constructor.
           eapply step_term_term_labeled. exact Hr. 2: lia.
           replace (S (S j) - j) with 2 by lia.
           constructor. econstructor. congruence. eassumption.
           now constructor.
           split. lia.
           destruct Hpref. subst. apply prefix_app.
           rewrite drop_app_length in Htrace. rewrite <- Htrace.
           destruct l0; simpl.
           assert (s :: ls = [s] ++ ls) as Hcons. {
             simpl. reflexivity.
           } rewrite Hcons. rewrite <- app_nil_r at 1.
           apply prefix_app. apply prefix_nil.
           apply prefix_nil.
        ** apply IH in H8 as H8'. 2: lia.
           destruct H8' as [i [l2 [Hd2 [Hlt2 Hpref2]]]].
           exists (1 + (j + 2 + i)). eexists. split. constructor.
           eapply step_term_term_labeled. exact Hr. 2: lia.
           replace (j + 2 + i - j) with (2 + i) by lia.
           constructor. econstructor. congruence. eassumption. exact Hd2.
           split. lia. destruct Hpref. subst. rewrite drop_app_length in Htrace.
           apply prefix_app. destruct Hpref2 as [l3 Heq2]. destruct l0; simpl in *.
           assert (s :: l2 = [s] ++ l2) as Hcons. {
             simpl. reflexivity.
           } rewrite <- Htrace. rewrite Heq2. rewrite app_comm_cons. repeat rewrite Hcons.
           rewrite <- app_nil_r at 1. apply prefix_app. apply prefix_nil.
           rewrite <- Htrace. rewrite Heq2.
           rewrite <- app_nil_r at 1. apply prefix_app. apply prefix_nil.
    - inv Hres.
      + exists (2 + j). eexists. split. constructor.
        eapply step_term_term_labeled. exact Hr. 2: lia.
        replace (S j - j) with 1 by lia.
        constructor. reflexivity. constructor. auto.
        inv Hrest. split. lia. rewrite app_nil_r. assumption.
      + inv Hrest. inv H3. destruct_scopes.
        eapply Private_params_exp_eval_empty in H9 as HH2; auto.
        2: { intros m Hm. apply IHres. lia. }
        destruct HH2 as [res2 [i [l2 [Hres2 [Hd2 [Hlt2 Hpref2]]]]]].
        assert (⟨ [FApp1 (e :: l0)], RValSeq [v]⟩ -[2 , []]->ₗ ⟨ [FParams (IApp v) [] l0], e ⟩) as Hsteps. {
          repeat econstructor. congruence.
        }
        eapply (transitive_eval_labeled _ Hr) in Hsteps.
        eapply (transitive_eval_labeled _ Hsteps) in Hd2.
        do 2 eexists. split.
        constructor. apply semantic_iff_termination_labeled.
        eexists. split. 2: exact Hd2. assumption. split. lia.
        rewrite app_nil_r in *.
        destruct Hpref. subst. apply prefix_app.
        rewrite drop_app_length in Hpref2. assumption.
  * apply IH in Hrest as HH. 2: lia.
    destruct HH as [i [li [Hi [Hlt Hprefi]]]].
    apply semantic_iff_termination_labeled in Hi as [res [Hres Hr]].
    eapply frame_indep_nil_labeled in Hr as Hlia1.
    eapply frame_indep_nil_labeled in Hr.
    eapply term_step_term_labeled in Hrest. 2: exact Hlia1.
    inv Hres. (* tail exception or not *)
    - exists (S i + 1). eexists.
      split. 2: split. 2: inv Hrest; lia.
      simpl. constructor. apply semantic_iff_termination_labeled.
      exists (RExc (cl, v1, v2)). split; auto. eapply transitive_eval_labeled.
      exact Hr. do 2 econstructor. reflexivity.
      rewrite app_nil_r. assumption.
    - inv Hrest. rename H3 into Hhd. apply IH in Hhd as HH. 2: lia.
      destruct HH as [j [lj [Hj [Hltj Hprefj]]]].
      simpl in *. apply semantic_iff_termination_labeled in Hj as [hdres [Hr2 Hd2]].
      eapply frame_indep_nil_labeled in Hd2 as Hlia2.
      eapply frame_indep_nil_labeled in Hd2.
      eapply term_step_term_labeled in Hhd. 2: exact Hlia2.
      assert (⟨ [FCons1 hd], RValSeq [tl0] ⟩ -[1 , []]->ₗ ⟨[FCons2 tl0], hd⟩) as Hstep. {
        repeat econstructor.
      }
      eapply (transitive_eval_labeled _ Hr) in Hstep.
      eapply (transitive_eval_labeled _ Hstep) in Hd2.
      inv Hr2. (* head exception or not *)
      + exists (1 + (i + (1 + (j + 1) ))). eexists. split.
        simpl. constructor. eapply step_term_term_labeled.
        exact Hd2.
        replace (i + S (j + 1) - (i + 1 + j)) with 1 by lia.
        constructor. reflexivity. do 2 constructor; auto.
        lia. split.
        inv Hhd. simpl. lia.
        repeat (rewrite app_nil_r).
        destruct Hprefi as [l1 Heq1]. rewrite Heq1 in *. apply prefix_app.
        destruct Hprefj as [l2 Heq2]. rewrite drop_app_length in Heq2. rewrite Heq2.
        rewrite <- app_nil_r at 1. apply prefix_app. apply prefix_nil.
      + exists (1 + (i + (1 + (j + 1) ))). eexists. split.
        simpl. constructor. eapply step_term_term_labeled.
        exact Hd2. inv Hhd.
        replace (i + S (j + 1) - (i + 1 + j)) with 1 by lia.
        destruct_foralls.
        constructor. do 4 constructor.
        lia. split. inv Hhd. lia. do 2 rewrite app_nil_r.
        destruct Hprefi. subst. apply prefix_app. rewrite drop_app_length in Hprefj.
        assumption.
  * apply IH in Hrest as HH. 2: lia.
    destruct HH as [i [li [Hi [Hlt Hprefi]]]].
    apply semantic_iff_termination_labeled in Hi as [res [Hres Hr]].
    eapply frame_indep_nil_labeled in Hr as Hlia1.
    eapply frame_indep_nil_labeled in Hr.
    eapply term_step_term_labeled in Hrest. 2: exact Hlia1.
    inv Hres. (* tail exception or not *)
    - exists (S i + 1). eexists.
      split. 2: split. 2: inv Hrest; lia.
      simpl. constructor. apply semantic_iff_termination_labeled.
      exists (RExc (cl, v1, v2)). split; auto. eapply transitive_eval_labeled.
      exact Hr. do 2 econstructor. reflexivity.
      rewrite app_nil_r. assumption.
    - inv Hrest. apply IH in H6 as HH. 2: lia.
      destruct HH as [j [lj [Hj [Hltj Hprefj]]]].
      simpl in *. apply semantic_iff_termination_labeled in Hj as [hdres [Hr2 Hd2]].
      eapply frame_indep_nil_labeled in Hd2 as Hlia2.
      eapply term_step_term_labeled in H6. 2: exact Hlia2.
      assert (⟨ [FLet (Datatypes.length vs) e2], RValSeq vs ⟩ -[1, []]->ₗ
      ⟨ [], e2.[list_subst vs idsubst] ⟩) as Hstep. {
        repeat econstructor.
      }
      eapply (transitive_eval_labeled _ Hr) in Hstep.
      eapply (transitive_eval_labeled _ Hstep) in Hd2.
      exists (1 + (i + (1 + j))). eexists. split. 2: split. 2: inv Hr2; inv Hstep; lia.
      constructor. eapply step_term_term_labeled. exact Hd2.
      replace (i + (1 + j) - (i + 1 + j)) with 0 by lia.
      now constructor.
      lia.
      repeat (rewrite app_nil_r).
      destruct Hprefi as [l1 Heq1]. rewrite Heq1 in *. apply prefix_app.
      destruct Hprefj as [l2 Heq2]. rewrite drop_app_length in Heq2. rewrite Heq2.
      rewrite <- app_nil_r at 1. apply prefix_app. apply prefix_nil.
  (* Sequencing is basically same as let *)
  * apply IH in Hrest as HH. 2: lia.
    destruct HH as [i [li [Hi [Hlt Hprefi]]]].
    apply semantic_iff_termination_labeled in Hi as [res [Hres Hr]].
    eapply frame_indep_nil_labeled in Hr as Hlia1.
    eapply frame_indep_nil_labeled in Hr.
    eapply term_step_term_labeled in Hrest. 2: exact Hlia1.
    inv Hres. (* tail exception or not *)
    - exists (S i + 1). eexists.
      split. 2: split. 2: inv Hrest; lia.
      simpl. constructor. apply semantic_iff_termination_labeled.
      exists (RExc (cl, v1, v2)). split; auto. eapply transitive_eval_labeled.
      exact Hr. do 2 econstructor. reflexivity.
      rewrite app_nil_r. assumption.
    - inv Hrest. apply IH in H3 as HH. 2: lia.
      destruct HH as [j [lj [Hj [Hltj Hprefj]]]].
      simpl in *. apply semantic_iff_termination_labeled in Hj as [hdres [Hr2 Hd2]].
      eapply frame_indep_nil_labeled in Hd2 as Hlia2.
      eapply term_step_term_labeled in H3. 2: exact Hlia2.
      assert (⟨ [FSeq e2], RValSeq [v] ⟩ -[1 , []]->ₗ
      ⟨ [], e2 ⟩) as Hstep. {
        repeat econstructor.
      }
      eapply (transitive_eval_labeled _ Hr) in Hstep.
      eapply (transitive_eval_labeled _ Hstep) in Hd2.
      exists (1 + (i + (1 + j))). eexists. split. 2: split. 2: inv Hr2; inv Hstep; lia.
      constructor. eapply step_term_term_labeled. exact Hd2.
      replace (i + (1 + j) - (i + 1 + j)) with 0 by lia.
      now constructor.
      lia.
      repeat (rewrite app_nil_r).
      destruct Hprefi as [l1 Heq1]. rewrite Heq1 in *. apply prefix_app.
      destruct Hprefj as [l2 Heq2]. rewrite drop_app_length in Heq2. rewrite Heq2.
      rewrite <- app_nil_r at 1. apply prefix_app. apply prefix_nil.
  * do 2 eexists. split. constructor. do 3 constructor; auto.
    destruct_scopes. constructor; intros. lia.
    apply prefix_nil.
  (* for case: list_length_ind on Hrest (or structural could also be enough) *)
  * apply IH in Hrest as HH. 2: lia. destruct HH as [k1 [l1 [Hd1 [Hlt1 Hpref1]]]].
    apply semantic_iff_termination_labeled in Hd1 as [r1 [Hr Hd]].
    eapply frame_indep_nil_labeled in Hd as Hlia1.
    eapply frame_indep_nil_labeled in Hd.
    eapply term_step_term_labeled in Hrest. 2: exact Hlia1.
    simpl in *.
    inv Hr. (* exception? *)
    + exists (1 + k1 + 1). eexists. split. 2: split. 2: inv Hrest; lia.
      simpl. constructor. eapply step_term_term_labeled. exact Hd.
      replace (k1 + 1 - k1) with 1 by lia.
      constructor. reflexivity. do 2 constructor; auto. lia.
      rewrite app_nil_r. assumption.
    + epose proof (Private_term_empty_case _ _ _ _ _ _ Hrest) as
        [res [k2 [l2 [Hres [Hd2 [Hlt2 Hpref2]]]]]].
      Unshelve. 2: {
        intros. eapply IH. lia. eassumption.
      }
      pose proof (transitive_eval_labeled _ Hd _ Hd2) as Hd'.
      exists (S (k1 + k2)). eexists. split. 2: split. 2: lia.
      constructor.
      apply semantic_iff_termination_labeled. exists res. split. 2: exact Hd'.
      all: auto.
      destruct Hpref1. subst. apply prefix_app. rewrite drop_app_length in *. assumption.
  * apply IH in Hrest as HH. 2: lia.
    destruct HH as [i [li [Hi [Hlt Hprefi]]]].
    apply semantic_iff_termination_labeled in Hi as [res [Hres Hr]].
    eapply frame_indep_nil_labeled in Hr as Hlia1.
    eapply frame_indep_nil_labeled in Hr.
    eapply term_step_term_labeled in Hrest. 2: exact Hlia1.
    inv Hres. (* tail exception or not *)
    - exists (S i + 1). eexists.
      split. 2: split. 2: inv Hrest; lia.
      simpl. constructor. apply semantic_iff_termination_labeled.
      exists (RExc (cl, v1, v2)). split; auto. eapply transitive_eval_labeled.
      exact Hr. do 2 econstructor. reflexivity.
      rewrite app_nil_r. assumption.
    - inv Hrest. rename H7 into Hsize. apply IH in Hsize as HH. 2: lia.
      destruct HH as [j [lj [Hj [Hltj Hprefj]]]].
      simpl in *. apply semantic_iff_termination_labeled in Hj as [sizeres [Hr2 Hd2]].
      eapply frame_indep_nil_labeled in Hd2 as Hlia2.
      eapply frame_indep_nil_labeled in Hd2.
      eapply term_step_term_labeled in Hsize. 2: exact Hlia2.
      inv Hr2. (* head exception or not *)
      + exists (1 + (i + (1 + (j + 1) ))). eexists. split.
        simpl. constructor. eapply step_term_term_labeled.
        eapply transitive_eval_labeled.
        exact Hr. constructor.
        replace (i + S (j + 1) - (i + 0)) with (S (j + 1)) by lia.
        constructor.
        eapply step_term_term_labeled. exact Hd2.
        replace (j + 1 - j) with 1 by lia.
        constructor.
        reflexivity. by constructor; auto.
        lia.
        lia.
        split.
        inv Hsize. simpl. lia.
        repeat (rewrite app_nil_r).
        destruct Hprefi as [l1 Heq1]. rewrite Heq1 in *. apply prefix_app.
        destruct Hprefj as [l2 Heq2]. rewrite drop_app_length in Heq2. rewrite Heq2.
        rewrite <- app_nil_r at 1. apply prefix_app. apply prefix_nil.
      + inv Hsize. rename H7 into Hseg. apply segment_to_bitstring_final in Hseg as Hfinal.
        destruct Hfinal as [[exc Hr']|[bvn Hr']]; subst.
        ** exists (1 + (i + (1 + (j + 1)))). eexists. split.
           simpl. constructor. eapply step_term_term_labeled.
           exact Hr.
           replace (i + S (j + 1) - i) with (S (j + (1))) by lia.
           constructor.
           eapply step_term_term_labeled. exact Hd2.
           replace (j + 1 - j) with 1 by lia.
           econstructor.
           { exact Hseg. }
           { constructor. by destruct exc as [[? ?] ?]. }
           { lia. }
           { lia. }
           split.
           { lia. }
           { rewrite app_nil_r.
             destruct Hprefi. subst. apply prefix_app. rewrite drop_app_length in Hprefj.
             assumption.
           }
        ** exists (1 + (i + (1 + (j + 1)))). eexists. split.
           simpl. constructor. eapply step_term_term_labeled.
           exact Hr.
           replace (i + S (j + 1) - i) with (S (j + (1))) by lia.
           constructor.
           eapply step_term_term_labeled. exact Hd2.
           replace (j + 1 - j) with 1 by lia.
           econstructor.
           { exact Hseg. }
           { by constructor. }
           { lia. }
           { lia. }
           split.
           { lia. }
           { rewrite app_nil_r.
             destruct Hprefi. subst. apply prefix_app. rewrite drop_app_length in Hprefj.
             assumption.
           }
  * apply IH in Hrest as [i [li [Hd [Hlt Hpref]]]].
    do 2 eexists. split. econstructor. reflexivity. exact Hd. split. lia. assumption. lia.
  * apply IH in Hrest as HH. 2: lia.
    destruct HH as [i [li [Hd [Hlt Hpref]]]].
    apply semantic_iff_termination_labeled in Hd as [r [Hres Hd]].
    eapply frame_indep_nil_labeled in Hd as Hlia.
    eapply frame_indep_nil_labeled in Hd.
    eapply term_step_term_labeled in Hrest. 2: exact Hlia.
    simpl in *.
    inv Hres. (* exception or not *)
    - inv Hrest. (* 2: { inv H7. } *)
      apply IH in H8 as [j [l2 [Hd2 [Hlt2 Hpref2]]]]. 2: lia.
      exists (1 + (i + (1 + j))). eexists. split. 2: split. 2: lia.
      constructor. eapply step_term_term_labeled. exact Hd. 2: lia.
      replace (i + (1 + j) - i) with (S j) by lia.
      2: { destruct Hpref. subst. rewrite drop_app_length in Hpref2.
           apply prefix_app. exact Hpref2.
      }
      now constructor.
    - inv Hrest.
      apply IH in H8 as [j [l2 [Hd2 [Hlt2 Hpref2]]]]. 2: lia.
      exists (1 + (i + (1 + j))). eexists. split. 2: split. 2: lia.
      constructor. eapply step_term_term_labeled. exact Hd. 2: lia.
      replace (i + (1 + j) - i) with (S j) by lia.
      2: { destruct Hpref. subst. rewrite drop_app_length in Hpref2.
           apply prefix_app. exact Hpref2.
      }
      now constructor.
  * do 2 eexists. split. now constructor. split. lia. apply prefix_nil.
Qed.

(* NOTE: This is not a duplicate! Do not remove! *)
(* sufficient to prove it for Exp, since value sequences and
   exceptions terminate in 0/1 step by definition in the
   empty stack (and RBox does not terminate!). *)
Corollary term_eval_empty_labeled : forall x Fs (e : Exp) (ls : SideEffectList) ,
  ⟨ Fs, e ⟩ ls – x ↓ ->
  exists res k lss ,
    is_result res /\
    ⟨ [], e ⟩ -[k , lss]->ₗ ⟨ [], res ⟩ /\
    k <= x /\
    lss `prefix_of` ls.
Proof.
  intros x Fs e ls Hterm. apply term_empty_labeled in Hterm as [k [lss [Hterm' Hlt]]].
  apply semantic_iff_termination_labeled in Hterm' as [r [Hr Hsteps]].
  do 3 eexists; eauto.
Qed.

(** The same, with the evaluation to a result in the original frame stack. *)
Corollary term_eval_labeled : forall x Fs (e : Exp) (ls : SideEffectList) ,
  ⟨ Fs, e ⟩ ls – x ↓ ->
  exists v k lss,
    is_result v /\
    ⟨ Fs, e ⟩ -[k , lss]->ₗ ⟨ Fs, v ⟩ /\
    k <= x /\
    lss `prefix_of` ls
    .
Proof.
  intros x Fs e ls Hterm.
  apply term_eval_empty_labeled in Hterm as [r [k [lss [Hr [Hd Hlt]]]]].
  exists r, k, lss. intuition.
  eapply frame_indep_nil_labeled in Hd. exact Hd.
Qed.

(** Both of the previous two corollaries at once. *)
Corollary term_eval_both_labeled :
  forall x Fs (e : Exp) (l : SideEffectList) , 
  ⟨ Fs, e ⟩ l – x ↓ ->
  exists v k ls, is_result v /\
  ⟨ [], e ⟩ -[k , ls]->ₗ ⟨ [], v ⟩ /\
  ⟨ Fs, e ⟩ -[k , ls]->ₗ ⟨ Fs, v ⟩ /\
  k <= x /\
  ls `prefix_of` l.
Proof.
  intros x Fs e l Hterm.
  apply term_eval_empty_labeled in Hterm as [r [k [ls [Hr [Hd [Hlt Hpref]]]]]].
  exists r, k, ls. intuition.
  eapply frame_indep_nil_labeled in Hd. exact Hd.
Qed.

(** The expression of a parameter list frame (`to_Exp`) evaluates to the
    frame itself, with the given parameters already evaluated. *)
Lemma to_Exp_eval_labeled :
  forall (vals : list Val) (exp : Exp) (exps : list Exp) ident Fs,
   (ident = IMap -> exists n, length exps + length vals = 1 + 2*n) -> (* invariant for maps *)
   exists k, ⟨Fs, to_Exp ident (map VVal vals ++ exp :: exps)⟩ -[k, []]->ₗ ⟨ FParams ident vals exps :: Fs, exp ⟩.
Proof.
  (* these subproofs are the same almost for most lang. elements
     except for the number of initialisation steps *)
  intros. destruct ident.
  * destruct vals; simpl.
    - eexists. econstructor. constructor.
      econstructor. constructor. congruence.
      constructor.
      all: reflexivity.
    - eexists. econstructor. constructor.
      econstructor. constructor. congruence.
      econstructor. constructor.
      apply params_eval_labeled.
      all: reflexivity.
  * destruct vals; simpl.
    - eexists. econstructor. constructor.
      econstructor. constructor. congruence.
      constructor.
      all: reflexivity.
    - eexists. econstructor. constructor.
      econstructor. constructor. congruence.
      econstructor. constructor.
      apply params_eval_labeled.
      all: reflexivity.
  (* maps require special attention *)
  * destruct vals; simpl.
    - destruct exps.
      + specialize (H eq_refl) as [n H]. simpl in H. lia.
      + specialize (H eq_refl) as [n H]. simpl in H.
        eexists. econstructor. constructor.
        rewrite deflatten_flatten with (n := n). 2: lia.
        constructor.
        all: reflexivity.
    - destruct vals.
      + simpl. specialize (H eq_refl) as [n H].
        eexists. econstructor. constructor.
        econstructor. constructor.
        econstructor. constructor.
        simpl in H.
        rewrite deflatten_flatten with (n := n). 2: lia.
        constructor.
        all: reflexivity.
      + simpl. specialize (H eq_refl) as [n H].
        eexists. econstructor. constructor.
        econstructor. constructor.
        econstructor. constructor.
        econstructor. constructor.
        simpl in H.
        rewrite deflatten_flatten with (n := n).
        2: rewrite length_app, length_map; slia.
        apply params_eval_labeled.
        all: reflexivity.
  (***)
  * destruct vals; simpl.
    - eexists. econstructor. constructor.
      econstructor. constructor. congruence.
      constructor.
      all: reflexivity.
    - eexists. econstructor. constructor.
      econstructor. constructor. congruence.
      econstructor. constructor.
      apply params_eval_labeled.
      all: reflexivity.
  * destruct vals; simpl.
    - eexists. econstructor. constructor.
      econstructor. constructor.
      econstructor. constructor.
      econstructor. constructor.
      econstructor. constructor.
      econstructor. constructor. congruence.
      constructor.
      all: reflexivity.
    - eexists. econstructor. constructor.
      econstructor. constructor.
      econstructor. constructor.
      econstructor. constructor.
      econstructor. constructor.
      econstructor. constructor. congruence.
      econstructor. constructor.
      apply params_eval_labeled.
      all: reflexivity.
  * destruct vals; simpl.
    - eexists. econstructor. constructor.
      econstructor. constructor. congruence.
      constructor.
      all: reflexivity.
    - eexists. econstructor. constructor.
      econstructor. constructor. congruence.
      econstructor. constructor.
      apply params_eval_labeled.
      all: reflexivity.
  * destruct vals; simpl.
    - eexists. econstructor. constructor.
      econstructor. constructor.
      econstructor. constructor.
      econstructor. constructor. congruence.
      constructor.
      all: reflexivity.
    - eexists. econstructor. constructor.
      econstructor. constructor.
      econstructor. constructor.
      econstructor. constructor. congruence.
      econstructor. constructor.
      apply params_eval_labeled.
      all: reflexivity.
Qed.

(** A value sequence of values evaluates to the values in `2 + 2n` steps. *)
Corollary params_eval_VValues_labeled :
 forall (vals : list Val) (Fs : list Frame),
 ⟨ Fs, °EValues (map VVal vals)⟩ -[
   2 + 2 * base.length vals, [] ]->ₗ ⟨ Fs, RValSeq vals ⟩.
Proof.
  intros. destruct vals.
  * simpl. econstructor. constructor.
    econstructor. econstructor. congruence. reflexivity.
    constructor. all: reflexivity.
  * simpl. econstructor. constructor.
    econstructor. constructor. congruence.
    econstructor. constructor.
    pose proof params_eval_create_labeled vals IValues [] Fs v (RValSeq (v::vals)) None eq_refl.
    replace (length vals + S (length vals + 0)) with
            (1 + 2 * length vals) by lia.
    simpl in *.
    eassumption.
    all: reflexivity.
Qed.


(** Putting back a frame: an evaluation in the frame stack `F :: Fs` can be
    simulated by evaluating the plugged expression `plug_f F e` in `Fs`. *)
Theorem put_back_labeled :
  forall F Fs (e : Exp) r k l,
    FrameWf F -> (* required by map frames *)
    is_result r -> (* required by special case frames *)
    ⟨F :: Fs, e⟩ -[k, l]->ₗ ⟨[], r⟩
  ->
    exists j, ⟨Fs, plug_f F e⟩ -[j, l]->ₗ ⟨[], r⟩.
Proof.
  destruct F; intros; simpl.
  all: try by (eexists; econstructor; [ constructor | eassumption | reflexivity]).
  * eexists. econstructor. constructor.
    econstructor. constructor.
    econstructor. constructor. eassumption.
    all: reflexivity.
  (* parameter list frames: *)
  * pose proof (to_Exp_eval_labeled vl e el ident Fs H) as [k0 X].
    eexists.
    eapply transitive_eval_labeled with (l := []). exact X.
    exact H1.
  (***)
  * eexists.
    econstructor. constructor.
    econstructor. constructor.
    econstructor. constructor. eassumption.
    all: reflexivity.
  (* Special "case" frame: *)
  * (* independent evaluation of e *)
    assert (terminates_in_k_sem_labeled (FCase2 lv ex le :: Fs) e k l) as X. {
      exists r. split; eassumption.
    }
    apply semantic_iff_termination_labeled in X.
    apply term_empty_labeled in X as [k0 [newl [X [Hk0 Hpref]]]].
    eapply term_eval_empty_labeled in X as [res [i [newl2 [Hres [X [Hi Hpref2]]]]]].
    eapply frame_indep_nil_labeled in X as X'.
    replace k with (i+(k-i)) in H1 by lia.
    pose proof (prefix_drop _ _ Hpref2 _ eq_refl) as HX.
    pose proof (prefix_drop _ _ Hpref _ eq_refl) as HX2.
    rewrite HX2, HX in H1. rewrite <- app_assoc in H1.
    epose proof (transitive_eval_rev_labeled _ _ _ _ _ _ X' _ _ _ _ H1) as XX.
    inv XX. clear X'.
    inv Hres; inv H3.
    (* exception result and vseq (true and false guard) result
       can have different number of steps *)
    (* exception *)
    - eexists.
      econstructor. constructor.
      econstructor. constructor.
      econstructor. econstructor. congruence. reflexivity.
      econstructor. constructor. reflexivity.
      simpl. do 2 rewrite idsubst_is_id_exp.
      eapply frame_indep_nil_labeled in X as X'. eapply transitive_eval_labeled.
      exact X'. clear X'. econstructor. constructor. reflexivity.
      eassumption.
      all: try reflexivity.
      cbn [option_cons] in *. subst.
      by rewrite <-HX, app_assoc, <-HX.
    (* true guard *)
    - eexists.
      econstructor. constructor.
      econstructor. constructor.
      econstructor. econstructor. congruence. reflexivity.
      econstructor. constructor. reflexivity.
      simpl. do 2 rewrite idsubst_is_id_exp.
      eapply frame_indep_nil_labeled in X. eapply transitive_eval_labeled.
      exact X. clear X. econstructor. constructor.
      eassumption.
      all: try reflexivity.
      cbn [option_cons] in *. subst.
      by rewrite <-HX, app_assoc, <-HX.
    (* false guard *)
    - eexists.
      econstructor. constructor.
      econstructor. constructor.
      econstructor. econstructor. congruence. reflexivity.
      econstructor. constructor. reflexivity.
      simpl. do 2 rewrite idsubst_is_id_exp.
      eapply frame_indep_nil_labeled in X. eapply transitive_eval_labeled.
      exact X. clear X. econstructor. apply eval_step_case_false; assumption.
      econstructor. constructor. reflexivity. cbn.
      rewrite map_ext with (g := id). 2: {
        intros. by rewrite idsubst_is_id_exp.
      }
      rewrite map_id.
      rewrite map_ext with (g := id). 2: {
        intros. destruct a as [[pl g] b].
        rewrite idsubst_upn.
        do 2 rewrite idsubst_is_id_exp.
        erewrite map_ext_Forall. by rewrite map_id.
        apply Forall_forall. intros. by rewrite idsubst_is_id_pat.
      }
      rewrite map_id.
      econstructor. constructor.
      econstructor. constructor.
      econstructor. constructor.
      eapply transitive_eval_labeled.
      apply params_eval_VValues_labeled. eassumption.
      all: try reflexivity.
      cbn [option_cons] in *. subst. simpl.
      by rewrite <-HX, app_assoc, <-HX.
  * eexists. econstructor. constructor. 2: reflexivity. simpl.
    econstructor. constructor. 2: reflexivity.
    econstructor. constructor. 2: reflexivity.
    eassumption.
Qed.

(** The same for termination. *)
Corollary put_back_term_labeled : forall F (e : Exp) Fs l, FrameWf F ->
  ⟨ F :: Fs, e ⟩ₗ l ↓ -> ⟨ Fs, plug_f F e ⟩ₗ l ↓.
Proof.
  intros F e Fs l Hwf [k Hterm]. apply semantic_iff_termination_labeled in Hterm.
  destruct Hterm as [res [Hres Hsteps]].
  apply put_back_labeled in Hsteps as [j Hsteps]; try assumption.
  exists j. apply semantic_iff_termination_labeled. eexists. split; eassumption.
Qed.

(** Reverse transitivity for a shorter evaluation with a prefix trace. *)
Corollary transitive_eval_rev_lt_labeled :
  forall {Fs r Fs' r' k1} l1, ⟨Fs, r⟩ -[k1, l1]->ₗ ⟨Fs', r'⟩ ->
    forall {Fs'' r'' k2} l2, k2 <= k1 -> l2 `prefix_of` l1
      -> ⟨Fs, r⟩ -[k2, l2]->ₗ ⟨Fs'', r''⟩ ->
      ⟨Fs'', r''⟩ -[k1 - k2, drop (length l2) l1]->ₗ ⟨Fs', r'⟩.
Proof.
  intros Fs r Fs' r' k1 l1 Hsteps Fs'' r'' k2 l2 Hle Hpref Hsteps'.
  replace k1 with (k2 + (k1 - k2)) in Hsteps by lia.
  replace l1 with (l2 ++ drop (length l2) l1) in Hsteps. 2: {
    eapply prefix_drop in Hpref. 2: reflexivity. by rewrite Hpref at 2.
  }
  eapply transitive_eval_rev_labeled in Hsteps. 2: eassumption. assumption.
Qed.

(** An evaluation of an expression to a final result can be split: first, the
    expression is evaluated to a result on its own (in the empty frame stack),
    then the evaluation continues with this result in the original frame
    stack. *)
Corollary step_rt_split_labeled :
  forall {Fs k l res} {e : Exp}, is_result res ->
    ⟨Fs, e⟩ -[k, l]->ₗ ⟨[], res⟩ ->
    exists r k' l', is_result r /\
      ⟨[], e⟩ -[k', l']->ₗ ⟨[], r⟩ /\
      k' <= k /\
      l' `prefix_of` l /\
      ⟨Fs, r⟩ -[k - k', drop (length l') l]->ₗ ⟨[], res⟩.
Proof.
  intros Fs k l res e Hres Hsteps.
  assert (⟨Fs, e⟩ l – k ↓) as Hterm. {
    apply semantic_iff_termination_labeled. by exists res.
  }
  apply term_eval_both_labeled in Hterm as (r & k' & l' & Hr & Hempty & HFs & Hle & Hpref).
  exists r, k', l'. split_and!; try assumption.
  exact (transitive_eval_rev_lt_labeled _ Hsteps _ Hle Hpref HFs).
Qed.

(** An evaluation cannot be longer than the evaluation to a final result. *)
Lemma transitive_contradiction_labeled :
  forall k1 fs r fs' r' k2 l1 l2 r'', is_result r'' ->
    ⟨fs, r⟩ -[k1, l1]->ₗ ⟨fs', r'⟩ ->
    ⟨fs, r⟩ -[k2, l2]->ₗ ⟨[], r''⟩ ->
    k2 < k1 ->
    False.
Proof.
  induction k1 as [|k1 IHk1]; intros fs r fs' r' k2 l1 l2 r'' Hres Hsteps1 Hsteps2 Hlt.
  * lia.
  * inv Hsteps1. inv Hsteps2.
    - by apply value_nostep_labeled in H0.
    - eapply IHk1.
      + eassumption.
      + eassumption.
      + eapply step_determinism_labeled in H. 2: exact H0.
        destruct_and!. subst. eassumption.
      + lia.
Qed.

(** The converse of `put_back_labeled`. *)
Theorem put_back_rev_labeled :
  forall F Fs (e : Exp) r k l,
    FrameWf F -> (* required by map frames *)
    is_result r -> (* required by special case frames *)
    ⟨Fs, plug_f F e⟩ -[k, l]->ₗ ⟨[], r⟩
  ->
    exists j, ⟨F :: Fs, e⟩ -[j, l]->ₗ ⟨[], r⟩.
Proof.
  destruct F; intros; simpl in *.
  all: try by (inv H1; try inv_result; inv H2;
    eexists; eassumption).
  * inv H1; try inv_result. inv H2.
    inv H3. inv H1.
    inv H2. inv H1.
    eexists; eassumption.
  (* parameter list frame: *)
  * pose proof (to_Exp_eval_labeled vl e el ident Fs H) as [k0 X].
    assert (k0 <= k \/ k0 > k) as [Hlt | Hlt] by lia.
    - opose proof (transitive_eval_rev_lt_labeled _ H1 _ Hlt _ X).
      apply prefix_nil.
      eexists. eassumption.
    (* k0 > k cannot happen: *)
    - by eapply transitive_contradiction_labeled in H1.
  * inv H1; try inv_result. inv H2.
    inv H3. inv H1.
    inv H2. inv H1.
    eexists; eassumption.
  (* special "case" frame *)
  * inv H1. inv_result. inv H2.
    inv H3. inv H1.
    inv H2. inv H1. simpl in H10. invSome.
    inv H3. inv H1. simpl in *. invMatch.
    simpl in *.
    do 2 rewrite idsubst_is_id_exp in H2.
    (* extract independent evaluation of e: *)
    assert (terminates_in_k_sem_labeled (FCase2 [] ex
      [([], ˝ VLit "true"%string,
        ° ECase (° EValues (map VVal lv)) le)] :: Fs) e k l) as X. {
      exists r. split; eassumption.
    }
    apply semantic_iff_termination_labeled in X.
    eapply term_eval_empty_labeled in X as [res [i [newl [Hres [X [Hi Hpref]]]]]].
    (***)
    eapply frame_indep_nil_labeled in X as X'.
    pose proof (transitive_eval_rev_lt_labeled _ H2 _ Hi Hpref X') as XX.
    clear X' H2.
    (* check what's the guard result: exception, false, or true *)
    inv XX. inv Hres; inv H2; cbn [option_cons] in *; subst.
    (* exception *)
    - eexists.
      eapply frame_indep_nil_labeled in X.
      pose proof (prefix_drop _ _ Hpref _ eq_refl). rewrite H2.
      eapply transitive_eval_labeled.
      exact X. econstructor. constructor. reflexivity.
      eassumption.
      reflexivity.
    (* true - proof is the same as in the previous case *)
    - eexists.
      eapply frame_indep_nil_labeled in X.
      pose proof (prefix_drop _ _ Hpref _ eq_refl). rewrite H2.
      eapply transitive_eval_labeled.
      exact X. econstructor. constructor.
      eassumption.
      reflexivity.
    (* not true *)
    - inv H3. inv H2.
      simpl in *. invMatch. simpl in *.
      rewrite map_ext with (g := id) in H4. 2: {
        intros. by rewrite idsubst_is_id_exp.
      }
      rewrite map_id in H4.
      rewrite map_ext with (g := id) in H4. 2: {
        intros. destruct a as [[pl g] b].
        rewrite idsubst_upn.
        do 2 rewrite idsubst_is_id_exp.
        erewrite map_ext_Forall. rewrite map_id. reflexivity.
        apply Forall_forall. intros. by rewrite idsubst_is_id_pat.
      }
      rewrite map_id in H4. inv H4. inv H2.
      inv H3. inv H2.
      inv H4. inv_result. inv H2.
      pose proof (params_eval_VValues_labeled lv (FCase1 le :: fs')).
      assert (k0 >= 2 + 2 * base.length lv \/ k0 < 2 + 2 * base.length lv) as [Hlt | Hlt] by lia.
      + opose proof (transitive_eval_rev_lt_labeled _ H3 _ Hlt _ H2) as XX.
        apply prefix_nil.
        eexists.
        eapply frame_indep_nil_labeled in X.
        pose proof (prefix_drop _ _ Hpref _ eq_refl). rewrite H4.
        eapply transitive_eval_labeled. exact X.
        econstructor. apply eval_step_case_false; assumption.
        exact XX.
        simpl. by rewrite drop_0.
      (* k0 should be greater; therefore, this is a contradiction *)
      + by eapply transitive_contradiction_labeled in H2.
  * inv H1. inv_result. inv H2.
    simpl in *.
    inv H3. inv H1.
    inv H2. inv H1.
    by eexists.
Qed.


(** The same for termination. *)
Theorem put_back_rev_term_labeled : forall F e Fs l, FrameWf F ->
  ⟨ Fs, plug_f F e ⟩ₗ l ↓ -> ⟨ F :: Fs, e ⟩ₗ l ↓.
Proof.
  intros F e Fs l Hwf [k Hterm]. apply semantic_iff_termination_labeled in Hterm.
  destruct Hterm as [res [Hres Hsteps]].
  apply put_back_rev_labeled in Hsteps as [j Hsteps]; try assumption.
  exists j. apply semantic_iff_termination_labeled. eexists. split; eassumption.
Qed.
