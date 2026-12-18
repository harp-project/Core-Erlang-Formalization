(**
This file defines "CIU" (closed instances of uses) equivalence of redexes.
This definition is the simplest to show for concrete Core Erlang programs,
thus we use it for showing the correctness of concrete refactorings.

The file contains:
- the definition of CIU and its basic properties;
- the equivalence of CIU and the logical relation (`CIU_iff_Rrel` for
  redexes, `CIU_iff_Erel` for expressions);
- reverse compatibility results: related values, tuples, maps and closures
  have related components (`CIU_Val_compat_closed_reverse` and the lemmas
  after it). These are proved by constructing evaluation contexts
  (frame stacks) that distinguish the components, and diverge (using `inf`)
  otherwise.
*)

From CoreErlang.FrameStack Require Export Compatibility.

Import ListNotations.
Import Notations.

(** Two closed redexes are CIU-related, if the termination of the first one
    in any closed, well-formed frame stack implies the termination of the
    second one. *)
Definition CIU (r1 r2 : Redex) : Prop :=
  REDCLOSED r1 /\ REDCLOSED r2 /\
  forall F, (FSCLOSED F /\ Forall FrameWf F) ->
    ⟨ F, r1 ⟩ ↓ -> ⟨ F, r2 ⟩ ↓.

(** Open redexes are CIU-related, if all of their closing substitutions are
    CIU-related. *)
Definition CIU_open (Γ : nat) (r1 r2 : Redex) :=
  forall ξ, SUBSCOPE Γ ⊢ ξ ∷ 0 ->
  CIU (r1.[ξ]ᵣ) (r2.[ξ]ᵣ).

(** CIU-related redexes are closed. *)
Lemma CIU_closed :
  forall r1 r2,
  CIU r1 r2 -> REDCLOSED r1 /\ REDCLOSED r2.
Proof.
  intros. unfold CIU in H. intuition.
Qed.

(** The left side of CIU-related redexes is closed. *)
Lemma CIU_closed_l : forall {r1 r2},
    CIU r1 r2 ->
    REDCLOSED r1.
Proof.
  intros.
  apply CIU_closed in H.
  intuition.
Qed.

#[global]
Hint Resolve CIU_closed_l : core.

(** The right side of CIU-related redexes is closed. *)
Lemma CIU_closed_r : forall {r1 r2},
    CIU r1 r2 ->
    REDCLOSED r2.
Proof.
  intros.
  apply CIU_closed in H.
  intuition.
Qed.

#[global]
Hint Resolve CIU_closed_r : core.

(** Open CIU-related redexes are well-scoped in their context. *)
Lemma CIU_open_scope : forall {Γ r1 r2},
    CIU_open Γ r1 r2 ->
    RED Γ ⊢ r1 /\ RED Γ ⊢ r2.
Proof.
  intros.
  unfold CIU_open in H.
  split; eapply subst_implies_scope_red; intros; apply H in H0; auto;
    now apply CIU_closed in H0.
Qed.

(** The left side of open CIU-related redexes is well-scoped. *)
Lemma CIU_open_scope_l : forall {Γ r1 r2},
    CIU_open Γ r1 r2 ->
    RED Γ ⊢ r1.
Proof.
  intros.
  apply CIU_open_scope in H.
  intuition.
Qed.

#[global]
Hint Resolve CIU_open_scope_l : core.

(** The right side of open CIU-related redexes is well-scoped. *)
Lemma CIU_open_scope_r : forall {Γ r1 r2},
    CIU_open Γ r1 r2 ->
    RED Γ ⊢ r2.
Proof.
  intros.
  apply CIU_open_scope in H.
  intuition.
Qed.

#[global]
Hint Resolve CIU_open_scope_r : core.

(** Related open redexes are CIU-related. *)
Lemma Rrel_implies_CIU : forall Γ r1 r2,
  Rrel_open Γ r1 r2 ->
  CIU_open Γ r1 r2.
Proof.
  intros Γ r1 r2 HRrel ξ Hξ.
  split. 2: split.
  1-2: apply -> subst_preserves_scope_red; eauto.
  intros F [HFcl HFwf] [k Hterm].
  eapply HRrel.
  * apply Grel_Fundamental; auto.
  * reflexivity.
  * by apply Frel_Fundamental_closed.
  * exact Hterm.
Qed.

(** The composition of the logical relation and CIU is included in the
    logical relation. *)
Lemma Rrel_comp_CIU_implies_Rrel : forall {Γ r1 r2 r3},
    Rrel_open Γ r1 r2 ->
    CIU_open Γ r2 r3 ->
    Rrel_open Γ r1 r3.
Proof.
  intros Γ r1 r2 r3 HRrel HCIU n ξ₁ ξ₂ Hξ.
  split. 2: split. 1-2: apply -> subst_preserves_scope_red; eauto; apply Hξ.
  intros m Hm F1 F2 HF Hterm. eapply HRrel in Hterm; eauto.
  eapply HCIU in Hterm; eauto.
  * apply Hξ.
  * split; apply HF.
Qed.

(** CIU-related open redexes are related. *)
Lemma CIU_implies_Rrel : forall {Γ r1 r2},
    CIU_open Γ r1 r2 ->
    Rrel_open Γ r1 r2.
Proof.
  intros Γ r1 r2 HCIU.
  eapply Rrel_comp_CIU_implies_Rrel; [|exact HCIU].
  apply Rrel_Fundamental, (CIU_open_scope_l HCIU).
Qed.

(** CIU coincides with the logical relation on open redexes. *)
Theorem CIU_iff_Rrel : forall {Γ r1 r2},
    CIU_open Γ r1 r2 <->
    Rrel_open Γ r1 r2.
Proof.
  intuition (auto using CIU_implies_Rrel, Rrel_implies_CIU).
Qed.

(** CIU coincides with the logical relation on open expressions. *)
Corollary CIU_iff_Erel : forall {Γ} {e1 e2 : Exp},
    CIU_open Γ e1 e2 <->
    Erel_open Γ e1 e2.
Proof.
  intros Γ e1 e2. split; intro H.
  * by apply Rrel_exp_compat_reverse, CIU_iff_Rrel.
  * by apply CIU_iff_Rrel, Rrel_exp_compat.
Qed.

(** CIU coincides with the logical relation (at every index) on closed
    redexes. *)
Corollary CIU_iff_Rrel_closed : forall {r1 r2},
  CIU r1 r2 <->
  (forall m, Rrel m r1 r2).
Proof.
  intros r1 r2. split.
  * intros [Hcl1 [Hcl2 HCIU]] m. split. 2: split. 1-2: assumption.
    intros k Hk F1 F2 HF Hterm. apply HCIU; [apply HF|].
    by eapply (Rrel_Fundamental_closed k r1 Hcl1).
  * intros HRrel. split. 2: split. 1-2: apply (HRrel 0).
    intros F [HFcl HFwf] [k Hterm].
    eapply HRrel.
    - reflexivity.
    - by apply Frel_Fundamental_closed.
    - exact Hterm.
Qed.

(** A closed redex is CIU-equivalent to what it evaluates to in `k` steps
    (in the empty frame stack). *)
Theorem CIU_eval_base : forall k r1 r2,
  REDCLOSED r1 ->
  ⟨ [], r1 ⟩ -[k]-> ⟨[], r2⟩ -> CIU r1 r2 /\ CIU r2 r1.
Proof.
  intros k r1 r2 Hcl1 Hstep.
  pose proof (step_any_closedness _ _ _ _ _ Hstep ltac:(constructor) Hcl1) as [Hcl2 _].
  split; (split; [|split]); try assumption.
  * intros F HF [k0 Hterm]. pose proof (frame_indep_nil _ _ _ _ Hstep F) as HstepF.
    eexists. exact (term_step_term _ _ _ _ Hterm _ _ HstepF).
  * intros F HF [k0 Hterm]. pose proof (frame_indep_nil _ _ _ _ Hstep F) as HstepF.
    eexists. exact (step_term_term_plus _ _ _ _ _ _ HstepF Hterm).
Qed.

(** A closed redex is CIU-equivalent to its result. *)
Theorem CIU_eval : forall r1 v,
  REDCLOSED r1 ->
  ⟨ [], r1 ⟩ -->* v -> CIU r1 v /\ CIU v r1.
Proof.
  intros r1 v Hcl [k [_ Hstep]].
  by apply CIU_eval_base in Hstep.
Qed.

(** CIU is transitive on closed redexes. *)
Theorem CIU_transitive_closed :
  forall x y z, CIU x y -> CIU y z -> CIU x z.
Proof.
  unfold CIU; intros. intuition.
Qed.

(** CIU is transitive on open redexes. *)
Theorem CIU_transitive :
  forall Γ x y z, CIU_open Γ x y -> CIU_open Γ y z -> CIU_open Γ x z.
Proof.
  intros Γ x y z Hxy Hyz ξ Hξ.
  eapply CIU_transitive_closed; [apply Hxy|apply Hyz]; assumption.
Qed.

(** Beta-reduction of a value-`let` is CIU-equivalent to substitution (in
    both directions). *)
Lemma CIU_beta_value : forall {Γ e2 v},
    EXP S Γ ⊢ e2 -> VAL Γ ⊢ v ->
    (CIU_open Γ e2.[v/] (ELet 1 (˝v) e2) /\
     CIU_open Γ (ELet 1 (˝v) e2) e2.[v/]).
Proof.
  intros Γ e2 v He2 Hv.
  assert (forall ξ, SUBSCOPE Γ ⊢ ξ ∷ 0 -> REDCLOSED (RExp e2.[v/]).[ξ]ᵣ) as Hcl1. {
    intros ξ Hξ. constructor. apply -> subst_preserves_scope_exp; try eassumption.
    apply -> subst_preserves_scope_exp; eauto.
  }
  assert (forall ξ, SUBSCOPE Γ ⊢ ξ ∷ 0 -> REDCLOSED (RExp (ELet 1 (˝v) e2)).[ξ]ᵣ) as Hcl2. {
    intros ξ Hξ. simpl. do 3 constructor.
    * constructor. apply -> subst_preserves_scope_val; eauto.
    * apply -> subst_preserves_scope_exp; eauto.
  }
  split; intros ξ Hξ; (split; [|split]); auto.
  * intros F HF [k Hterm]. exists (3 + k). simpl. do 2 constructor.
    constructor; auto.
    simpl. rewrite subst_comp_exp, subst_extend. simpl in Hterm.
    by rewrite subst_comp_exp, scons_substcomp, substcomp_id_r in Hterm.
  * intros F HF [k Hterm]. simpl in Hterm. inv Hterm. 2: inv_result. repeat deriv.
    simpl in *. rewrite subst_comp_exp, subst_extend in H6.
    rewrite subst_comp_exp, scons_substcomp, substcomp_id_r. eexists. exact H6.
Qed.

(** A CIU relation between values as expressions also holds between them as
    single-element value sequences. *)
Corollary CIU_compat_reverse :
  forall v v' : Val, CIU (˝v) (˝v') -> CIU (RValSeq [v]) (RValSeq [v']).
Proof.
  intros v v' HCIU. pose proof HCIU as [Hcl1 [Hcl2 _]].
  assert (forall w, REDCLOSED (˝w) -> ⟨ [], ˝w ⟩ -[1]-> ⟨ [], RValSeq [w] ⟩) as Hstep. {
    intros w Hw. destruct_scopes. econstructor; [by constructor|constructor].
  }
  eapply CIU_transitive_closed; [|eapply CIU_transitive_closed; [exact HCIU|]].
  * exact (proj2 (CIU_eval_base 1 _ _ Hcl1 (Hstep v Hcl1))).
  * exact (proj1 (CIU_eval_base 1 _ _ Hcl2 (Hstep v' Hcl2))).
Qed.

(** Closes any goal, if there is a hypothesis stating that the diverging
    expression `inf` (possibly substituted) terminates. `inf` is folded back
    first, because inversions (e.g., `deriv`) unfold it. *)
Ltac inf_congr :=
  fold inf in *;
  match goal with
  | [H :  ⟨ _ , RExp (EExp inf) ⟩ _ ↓ |- _ ] => apply inf_diverges in H; contradiction
  | [H :  ⟨ _ , RExp (EExp inf.[_]ₑ) ⟩ _ ↓ |- _ ] => apply inf_diverges in H; contradiction
  | [H :  ⟨ _ , RExp (° inf).[_] ⟩ _ ↓ |- _ ] => apply inf_diverges in H; contradiction
  end.

(** Closes a goal by inverting the termination hypotheses (step by step)
    until one of them states the termination of `inf`. It is used to discard
    the branches of the distinguishing evaluation contexts which diverge. It
    does not depend on the names of the hypotheses, and fails if it cannot
    close the goal. `Val_eqb_refl` is rewritten for the cases where
    `Val_eqb` is opaque. *)
Ltac deriv_inf :=
  solve [repeat (first [ inf_congr
                       | invSome
                       | progress cbn in *
                       | progress (rewrite ?Val_eqb_refl in * )
                       | deriv])].

(** Substitutions do not modify lists of closed values (as expressions). *)
Local Lemma map_subst_closed_VVal :
  forall ξ vl, Forall (fun v => VALCLOSED v) vl ->
  map (fun x : Val => (˝x).[ξ]) vl = map VVal vl.
Proof.
  intros ξ vl Hcl. apply map_ext_Forall.
  induction Hcl; constructor; auto.
Qed.

(** A PID is not CIU-related to any other closed value: they are
    distinguished by comparing them with `==` to the other value, in a frame
    stack which diverges (using `inf`) if the comparison succeeds. *)
Opaque Val_eqb.
Local Lemma CIU_Pid_l_neq :
  forall p v, REDCLOSED (˝v) -> (forall q, v <> VPid q) ->
  ~ (forall F, FSCLOSED F /\ Forall FrameWf F -> ⟨ F, ˝VPid p ⟩ ↓ -> ⟨ F, ˝v ⟩ ↓).
Proof.
  intros p v Hcl Hpid H. destruct_scopes.
  assert (v =ᵥ VPid p = false) as Hneq by (destruct v; try reflexivity; by exfalso; eapply Hpid).
  assert (⟨ [FParams (ICall (VLit "erlang"%string) (VLit "=="%string)) [v] [];
           FCase1 [([PLit "true"%string], ˝ttrue, °inf); ([PVar], ˝ttrue, ˝ok)]], ˝ VPid p ⟩ ↓ ) as D. {
    do 3 econstructor.
    * cbn. by rewrite Hneq.
    * do 6 econstructor. auto.
  }
  apply H in D.
  * repeat deriv. deriv_inf.
  * scope_solver. by intro.
Qed.
Transparent Val_eqb.

(** A closure is not CIU-related to any non-closure value: they are
    distinguished by applying them to a wrong number of arguments, and
    matching on the resulting exception (`badarity` for the closure, while
    `badfun` for the other value, which diverges). *)
Local Lemma CIU_Clos_l_neq :
  forall ext id params e v, REDCLOSED (˝VClos ext id params e) ->
  (forall ext' id' params' e', v <> VClos ext' id' params' e') ->
  ~ (forall F, FSCLOSED F /\ Forall FrameWf F -> ⟨ F, ˝VClos ext id params e ⟩ ↓ -> ⟨ F, ˝v ⟩ ↓).
Proof.
  intros ext id params e v Hcl Hclos H.
  (* we have to make sure, that the number of parameters differ *)
  destruct params.
  * epose proof (H [FApp1 [˝VNil];FTry 1 (˝VNil) 3 (ECase (˝VVar 1) [
        ([PTuple [PLit "badarity"%string; PVar]], ˝ttrue, ˝VNil);
        ([PVar], ˝ttrue, °inf)
      ])] ltac:(scope_solver) _) as H0.
    destruct v; try by exfalso; eapply Hclos.
    all: deriv_inf.
  * epose proof (H [FApp1 [];FTry 1 (˝VNil) 3 (ECase (˝VVar 1) [
        ([PTuple [PLit "badarity"%string; PVar]], ˝ttrue, ˝VNil);
        ([PVar], ˝ttrue, °inf)
      ])] ltac:(scope_solver) _) as H0.
    destruct v; try by exfalso; eapply Hclos.
    all: deriv_inf.
  Unshelve.
  all: eexists; destruct_scopes; repeat econstructor; eauto.
Qed.

(** CIU-related values are related by `Vrel` at every index. The proof
    constructs a distinguishing frame stack for each pair of value shapes,
    which diverges (using `inf`) when the values differ. *)
Theorem CIU_Val_compat_closed_reverse :
  forall (v v' : Val), CIU (˝v) (˝v') -> forall m, Vrel m v v'.
Proof.
  valinduction; try destruct v'; intros; auto; destruct H as [Hcl1 [Hcl2 H]].
  1-9: epose proof (H [FCase1 [([PNil], ˝ttrue, ˝VNil);([PVar], ˝ttrue , °inf)]] ltac:(scope_solver) _) as H0;
       deriv_inf.
  1,3-10: epose proof (H [FCase1 [([PLit l], ˝ttrue, ˝VNil);([PVar], ˝ttrue , °inf)]] ltac:(scope_solver) _) as H0; deriv_inf.
  (* PIDs have to be handled separately *)
  2-6,9-10: exfalso; eapply CIU_Pid_l_neq; [exact Hcl2|intros q Hq; discriminate|exact H].
  2-3: destruct_scopes; lia.
  2-4,6-11: epose proof (H [FCase1 [([PCons PVar PVar], ˝ttrue, ˝VNil);([PVar], ˝ttrue , °inf)]] ltac:(scope_solver) _) as H0; deriv_inf.
  3-6, 8-12: epose proof (H [FCase1 [([PTuple (repeat PVar (length l))], ˝ttrue, ˝VNil);([PVar], ˝ttrue , °inf)]] ltac:(scope_solver; repeat_scope) _) as H0; deriv_inf.
  4-8,10-13: epose proof (H [FCase1 [([PMap (repeat (PVar, PVar) (length l))], ˝ttrue, ˝VNil);([PVar], ˝ttrue , °inf)]] ltac:(scope_solver; repeat_scope) _) as H0; deriv_inf.

  5-24: destruct_scopes; lia.
  15-23: epose proof (H [FCase1 [([PBin [{| seg_val := PVar; seg_size := VLit (Atom "all"%string); seg_type := IntType; seg_unit := 1; seg_sign := Unsigned; seg_endian := BigEndian|}]], ˝ttrue, ˝VNil);([PVar], ˝ttrue , °inf)]] ltac:(scope_solver) _) as H0; deriv_inf.
  Unshelve. (* evaluation in the omitted proofs *)
  16-24: now do 10 econstructor.
  16-24:
    econstructor; econstructor; auto; econstructor;
    [simpl; rewrite Lit_eqb_refl; reflexivity|];
    simpl; econstructor; auto; constructor; econstructor;
    constructor; auto.
  16-24:
    destruct_scopes; econstructor; econstructor; auto; econstructor;
    [reflexivity|]; simpl; econstructor; auto; econstructor;
    constructor; auto;
    constructor; auto.
  16-24:
    destruct_scopes; econstructor; econstructor; auto; econstructor;
    [apply match_pattern_list_tuple_vars|]; simpl; econstructor; auto; econstructor;
    constructor; auto;
    constructor; auto.
  16-24:
    destruct_scopes; econstructor; econstructor; auto; econstructor;
    [apply match_pattern_list_map_vars|];
    simpl; econstructor; auto; econstructor;
    constructor; auto;
    constructor; auto.
  16-24: now do 10 econstructor.
  (* closures are distinguished from the other values by application *)
  5-12,14: exfalso; eapply (CIU_Clos_l_neq _ _ _ _ _ Hcl1); [|exact H]; intros ? ? ? ? ?; discriminate.

  * epose proof (H [FCase1 [([PLit l], ˝ttrue, ˝VNil);([PVar], ˝ttrue , °inf)]] ltac:(scope_solver) _) as H0; repeat deriv.
    - simpl in H8. unfold match_and in H8. destruct Lit_beq eqn:EQ.
      + apply Lit_eqb_eq in EQ. subst. choose_compat_lemma.
      + congruence.
    - deriv_inf.
  Unshelve.
    econstructor; econstructor; auto; econstructor;
    [simpl; rewrite Lit_eqb_refl; reflexivity|];
    simpl; econstructor; auto; econstructor;
    constructor; auto;
    constructor; auto.
  * choose_compat_lemma.
    - apply IHv1. destruct_scopes. split. 2: split. 1-2: auto.
      intros. epose proof (H (FCase1 [([PCons PVar PVar], ˝ttrue, ˝VVar 0);([PVar], ˝ttrue , °inf)] :: F) ltac:(scope_solver) _) as H2; repeat deriv.
      inv H14. cbn in H15. repeat deriv. exists (S k0). now econstructor.
    - apply IHv2. destruct_scopes. split. 2: split. 1-2: auto.
      intros. epose proof (H (FCase1 [([PCons PVar PVar], ˝ttrue, ˝VVar 1);([PVar], ˝ttrue , °inf)] :: F) ltac:(scope_solver) _) as H2; repeat deriv.
      + inv H14. cbn in H15. repeat deriv. exists (S k0). now econstructor.
  Unshelve.
    all: destruct H0; auto.
    all: destruct H1; destruct_scopes; econstructor; econstructor; auto;
       econstructor; [reflexivity|]; simpl; econstructor; auto;
       econstructor; eauto.
  (* Tuple *)
  * choose_compat_lemma.
    revert l0 Hcl2 H. induction l; destruct l0; intros.
    - now auto.
    - epose proof (H [FCase1 [([PTuple []], ˝ttrue, ˝VNil);([PVar], ˝ttrue , °inf)]] ltac:(scope_solver; repeat_scope) _) as H0; repeat deriv.
      deriv_inf.
    - epose proof (H [FCase1 [([PTuple (repeat PVar (length (a :: l)))], ˝ttrue, ˝VNil);([PVar], ˝ttrue , °inf)]] ltac:(scope_solver; repeat_scope) _) as H0; repeat deriv.
      deriv_inf.
    - inv IHv.
      assert (REDCLOSED (˝VTuple l) /\ REDCLOSED (˝VTuple l0)) as [IS1 IS2]. {
        destruct_scopes. split; do 3 constructor; intros;
        try apply (H4 (S i)); try apply (H5 (S i)); slia.
      }
      assert (forall F : FrameStack, FSCLOSED F /\ Forall FrameWf F -> ⟨ F, ˝ VTuple l ⟩ ↓ -> ⟨ F, ˝ VTuple l0 ⟩ ↓) as IS3. {
        intros.
        epose proof (H (FCase1 [([PTuple (repeat PVar (length (a :: l)))], ˝ttrue, ˝VTuple (varsFrom 1 (length l)));([PVar], ˝ttrue , °inf)] :: F) _ _) as H4.
        repeat deriv.
        * pose proof (match_pattern_list_tuple_vars_length (1 + length l) (v::l0) vs') as H1. simpl repeat in H1.
          apply H1 in H12 as Hmatch. destruct Hmatch as [Hlen EQ].
          simpl length in *. clear H1. inv EQ.
          simpl in H13. repeat deriv.
          pose proof (map_varsFrom (length l) 1 (v :: l0) ltac:(slia)) as H17'.
          simpl in H17'. setoid_rewrite H17' in H5.
          replace (length l) with (length l0) in H5 by lia.
          rewrite firstn_all in H5. exists (S k0). econstructor; eauto.
        * deriv_inf.
      }
      specialize (IHl H3 IS1 _ IS2 IS3).
      constructor; auto.
      + apply H2. apply biforall_length in IHl as Hlen.
        split. 2: split.
        1-2: do 2 constructor; destruct_scopes; try apply (H6 0); try apply (H7 0); slia.
        intros. epose proof (H (FCase1 [([PTuple (repeat PVar (length (a :: l)))], ˝ttrue, ˝VVar 0);([PVar], ˝ttrue , °inf)] :: F) ltac:(scope_solver) _) as H4; repeat deriv.
        ** pose proof (match_pattern_list_tuple_vars (v :: l0)) as H1.
           simpl repeat in H1. rewrite <-Hlen in H1. rewrite H1 in H12.
           inv H12. simpl in H13. repeat deriv.
           exists (S k0). now econstructor.
        ** pose proof (match_pattern_list_tuple_vars (v :: l0)) as H1.
           simpl repeat in H1. rewrite <-Hlen in H1. rewrite H1 in H12.
           congruence.
    Unshelve.
      7-8: by destruct H0.
      2-3, 7-8: try rewrite repeat_length; case_match; [by constructor|repeat_scope;
        rewrite repeat_length in *; lia].
      3: {
        destruct H0. split.
        * constructor; auto. scope_solver.
          - rewrite repeat_length. case_match; [by constructor|repeat_scope;
              rewrite repeat_length in *; lia].
          - case_match; [by constructor|repeat_scope;
            rewrite repeat_length in *; lia].
          - rewrite varsFrom_length in H5.
            rewrite scope_repeat_var.
            pose proof (varsFrom_scope (length l) 1 i).
            eapply loosen_scope_val. 2: eassumption. lia.
        * constructor. simpl. by trivial. assumption.
      }
      {
        destruct_scopes; econstructor; econstructor; auto; econstructor;
        [reflexivity|]; simpl; econstructor; auto; econstructor;
        constructor; auto;
        constructor; auto.
      }
      {
        destruct_scopes; econstructor; econstructor; auto; econstructor;
        [apply match_pattern_list_tuple_vars|]; simpl; econstructor; auto. econstructor;
        constructor; auto;
        constructor; auto.
      }
      {
        inv H1. inv H4. 2: { inv H1. }
        destruct_scopes; econstructor; econstructor; auto; econstructor;
        [apply match_pattern_list_tuple_vars|]; simpl; econstructor; auto.
        econstructor.
        constructor; auto;
        rewrite (map_varsFrom _ 1 (a::l)); try slia; simpl; rewrite firstn_all; eauto.
      }
      {
        inv H1. inv H4. 2: { inv H1. }
        destruct_scopes; econstructor; econstructor; auto; econstructor;
        [apply match_pattern_list_tuple_vars|]; simpl; econstructor; auto. 
        econstructor; simpl;
        constructor; auto. simpl. eassumption.
      }
  (* Map *)
  * choose_compat_lemma.
    revert l0 Hcl2 H. induction l; destruct l0; intros.
    - now auto.
    - epose proof (H [FCase1 [([PMap []], ˝ttrue, ˝VNil);([PVar], ˝ttrue , °inf)]] ltac:(scope_solver) _) as H0; repeat deriv.
      deriv_inf.
    - epose proof (H [FCase1 [([PMap (repeat (PVar, PVar) (length (a :: l)))], ˝ttrue, ˝VNil);([PVar], ˝ttrue , °inf)]] ltac:(scope_solver) _) as H0; repeat deriv.
      deriv_inf.
    - inv IHv.
      assert (REDCLOSED (˝VMap l) /\ REDCLOSED (˝VMap l0)) as [IS1 IS2]. {
        destruct_scopes. split; do 3 constructor; intros;
        try apply (H1 (S i)); try apply (H4 (S i));
        try apply (H7 (S i)); try apply (H8 (S i)); try slia.
      }
      assert (forall F : FrameStack, FSCLOSED F /\ Forall FrameWf F -> ⟨ F, ˝ VMap l ⟩ ↓ -> ⟨ F, ˝ VMap l0 ⟩ ↓) as IS3. {
        intros.
        epose proof (H (FCase1 [([PMap (repeat (PVar, PVar) (length (a :: l)))], ˝ttrue, ˝VMap (deflatten_list (varsFrom 2 (length (flatten_list l)))));([PVar], ˝ttrue , °inf)] :: F) _ _) as H4.
        repeat deriv.
        * pose proof (match_pattern_list_map_vars_length (1 + length l) (p::l0) vs') as H1. simpl repeat in H1.
          apply H1 in H12 as Hmatch. destruct Hmatch as [Hlen EQ].
          simpl length in *. clear H1. inv EQ.
          simpl in H13. repeat deriv.
          destruct p.
          pose proof (length_flatten_list l) as Hlen1.
          pose proof (length_flatten_list l0) as Hlen2.
          pose proof (map_varsFrom (length (flatten_list l)) 2 (v :: v0 :: flatten_list l0) ltac:(slia)) as H17'.
          replace (map
        (prod_map (substVal (list_subst (v :: v0 :: flatten_list l0) idsubst))
           (substVal (list_subst (v :: v0 :: flatten_list l0) idsubst)))
        (deflatten_list (varsFrom 2 (base.length (flatten_list l))))) with
                  (deflatten_list (map (fun x : Val => x.[list_subst (v :: v0 :: flatten_list l0) idsubst]ᵥ)
                  (varsFrom 2 (Datatypes.length (flatten_list l))))) in H5.
          2: {
            replace (length (flatten_list l)) with (length (flatten_list l0)) by lia.
            clear.
            by rewrite deflatten_map_prod_map.
          }
          simpl in H17', H5.
          setoid_rewrite H17' in H5.
          replace (length (flatten_list l)) with (length (flatten_list l0)) in H5 by lia.
          rewrite firstn_all, skipn_O in H5.
          rewrite flatten_deflatten in H5. exists (S k0). econstructor; eauto.
        * deriv_inf.
      }
      specialize (IHl H3 IS1 _ IS2 IS3). destruct a, p.
      constructor; auto. split.
      + apply H2. simpl. apply biforall_length in IHl as Hlen.
        split. 2: split.
        1-2: do 2 constructor; destruct_scopes; try apply (H5 0); try apply (H6 0); slia.
        intros. epose proof (H (FCase1 [([PMap (repeat (PVar, PVar) (length ((v1, v2) :: l)))], ˝ttrue, ˝VVar 0);([PVar], ˝ttrue , °inf)] :: F) ltac:(scope_solver) _) as H4; repeat deriv.
        ** pose proof (match_pattern_list_map_vars ((v1, v2) :: l0)) as H1.
          simpl repeat in H1. rewrite <-Hlen in H1. rewrite H1 in H12.
          inv H12. simpl in H13. repeat deriv.
          exists (S k0). now econstructor.
        ** pose proof (match_pattern_list_map_vars ((v1, v2) :: l0)) as H1.
          simpl repeat in H1. rewrite <-Hlen in H1. rewrite H1 in H12.
          congruence.
    + apply H2. simpl. apply biforall_length in IHl as Hlen.
      split. 2: split.
      1-2: do 2 constructor; destruct_scopes; try apply (H11 0); try apply (H12 0); slia.
      intros. epose proof (H (FCase1 [([PMap (repeat (PVar, PVar) (length ((v1, v2) :: l)))], ˝ttrue, ˝VVar 1);([PVar], ˝ttrue , °inf)] :: F) ltac:(scope_solver) _) as H4; repeat deriv.
      ** pose proof (match_pattern_list_map_vars ((v1, v2) :: l0)) as H1.
        simpl repeat in H1. rewrite <-Hlen in H1. rewrite H1 in H12.
        inv H12. simpl in H13. repeat deriv.
        exists (S k0). now econstructor.
      ** pose proof (match_pattern_list_map_vars ((v1, v2) :: l0)) as H1.
        simpl repeat in H1. rewrite <-Hlen in H1. rewrite H1 in H12.
        congruence.
    Unshelve.
    all: destruct_and?; auto.
    2-5, 9-12, 14-17: try rewrite repeat_length; case_match; [by constructor|repeat_scope;
        rewrite repeat_length in *; lia].
    3: {
      split.
      * constructor; auto. do 4 constructor; auto. (* keep VMAP!! do not overdo constructors *)
        - scope_solver.
          all: try rewrite repeat_length; case_match; [by constructor|repeat_scope;
            rewrite repeat_length in *; lia].
        - constructor.
          apply VMap_scope_Forall. apply deflatten_keeps_prop_match.
          rewrite indexed_to_forall with (def := VNil). intros.
          rewrite length_flatten_list. simpl.
          rewrite scope_repeat_var_prod.
          pose proof (varsFrom_scope (length l * 2) 2 i).
          eapply loosen_scope_val. 2: exact H6.
          rewrite varsFrom_length, length_flatten_list in H0. lia.
      * constructor. simpl. trivial. assumption.
    }
    {
      destruct_scopes; econstructor; econstructor; auto; econstructor;
      [reflexivity|]; simpl; econstructor; auto; econstructor;
      constructor; auto;
      constructor; auto.
    }
    {
      destruct_scopes; econstructor; econstructor; auto; econstructor;
      [apply match_pattern_list_map_vars|]; simpl; econstructor; auto.
      econstructor;
      constructor; auto;
      constructor; auto.
    }
    {
      inv H1. inv H0. 2: { inv H1. }
      destruct_scopes; econstructor; econstructor; auto; econstructor;
      [apply match_pattern_list_map_vars|]; simpl; econstructor; auto.
      econstructor; simpl.
      rewrite deflatten_map_prod_map.
      constructor; auto.
      * rewrite map_varsFrom.
        2: destruct a; slia.
        destruct a. simpl. rewrite firstn_all, skipn_O, flatten_deflatten. exact H7.
    }
    {
      inv H1. inv H0. 2: { inv H1. }
      destruct_scopes; econstructor; econstructor; auto. econstructor;
      [apply (match_pattern_list_map_vars ((v, v0)::l))|]; simpl; econstructor; auto. simpl. econstructor;
      constructor; auto. simpl. eassumption.
    }
    {
      inv H1. inv H0. 2: { inv H1. }
      destruct_scopes; econstructor; econstructor; auto. econstructor;
      [apply (match_pattern_list_map_vars ((v, v0)::l))|]; simpl; econstructor; auto. simpl. econstructor;
      constructor; auto. simpl. eassumption.
    }
  (* closure - closure *)
  * inversion Hcl1 as [|? ? Hcl1'| |]; inversion Hcl2 as [|? ? Hcl2'| |]; subst.

    (* First, we show that the closures have the same arity with erlang:fun_info *)
    assert (params = params0). {
      epose proof (H [FParams (ICall (VLit "erlang"%string) (VLit "fun_info"%string)) [] [˝VLit "arity"%string];FCase1 [([PLit (Z.of_nat params)], ˝ttrue, ˝VNil);([PVar], ˝ttrue, °inf)]] ltac:(scope_solver) _) as H0; repeat deriv.
      inv H6. cbn in H7. repeat deriv.
      2: {
        deriv_inf.
      }
      cbn in H8. unfold match_and in H8.
      destruct (Z.of_nat params0 =? Z.of_nat params)%Z eqn:P; [|congruence].
      apply Z.eqb_eq in P. now apply Znat.Nat2Z.inj in P.
      Unshelve.
        congruence.
        auto.
        destruct_scopes. repeat econstructor; auto.
        simpl. rewrite Z.eqb_refl. reflexivity.
    }

    (* Next we show that the identifiers are also equal using erlang:== *)
    assert (id = id0). {
      inv Hcl1'. inv Hcl2'.
      epose proof (H [FParams (ICall (VLit "erlang"%string) (VLit "=="%string)) [] [˝ VClos ext id params0 e];FCase1 [([PLit "true"%string], ˝ttrue, ˝VNil);([PVar], ˝ttrue, °inf)]] ltac:(scope_solver) _) as H0; repeat deriv.
      cbn in H8.
      break_match_hyp. now apply Nat.eqb_eq in Heqb.
      invSome.
      repeat deriv.
      deriv_inf.
    Unshelve.
      congruence.
      auto.
      destruct_scopes.
      repeat econstructor; auto. cbn.
      rewrite Nat.eqb_refl. repeat econstructor.
    }

      (* Starting the proof of Vrel clos1 clos2: *)
      subst.
      (* the rest of the proof relies on the names H3 and H4 being taken: *)
      assert (VALCLOSED (VClos ext id0 params0 e)) as H3 by (inv Hcl1'; assumption).
      assert (VALCLOSED (VClos ext0 id0 params0 e0)) as H4 by (inv Hcl2'; assumption).
      clear Hcl1 Hcl2 Hcl1' Hcl2'.

      rewrite Vrel_Fix_eq. simpl. intuition; auto.
      (* scopes *)
      split. 2: split.
      1-2: destruct_scopes; apply -> subst_preserves_scope_exp; eauto.
      1-2: apply scoped_list_subscoped_eq; try simpl_convert_length; auto.
      2: apply biforall_length in H1; auto.
      1-2: apply Forall_app; split.
      1,3: apply closlist_scope; auto.
      1-2: now apply biforall_vrel_closed in H1.

      (* We fold back the CIU equivalence, with value lists: *)
      assert (H2 : CIU (RValSeq [VClos ext id0 params0 e]) (RValSeq [VClos ext0 id0 params0 e0])). {
        split. 2: split. all: auto.
        intros.
        assert (⟨ F, ˝ VClos ext id0 params0 e ⟩ ↓). {
          inv H5. eexists. econstructor. auto. eassumption.
        }
        eapply H in H2; auto. inv H2. inv H7. eexists. eassumption.
        inv H0.
      }
      intros.

      (* We turn CIU into Rrel so that we can use equivalent frame stacks
         instead of equal ones. *)
      eapply CIU_iff_Rrel_closed in H2 as [_ [_ H2]].
      Unshelve. 2: exact (5 + 2 * Datatypes.length vl1 + 1 + m).
      (* IDEA: we use ˝try˝ to even out the evaluation counter for exceptions
          and correct application *)
      assert (Heval_e : ⟨ FTry 1 (° EApp (˝ VVar 0) (map VVal vl1)) 0 (° ETuple (map VVal vl1)) :: F1,
     ˝ VClos ext id0 params0 e ⟩ 5 + 2 * length vl1 + 1 + m1 ↓). {
        simpl. econstructor; auto. constructor; auto. simpl.
        rewrite map_map, map_subst_closed_VVal.
        2: by apply biforall_vrel_closed in H1 as [].
        do 2 constructor. auto.
        constructor. destruct vl1.
        * simpl. econstructor. congruence. cbn. rewrite <- H0. reflexivity. simpl.
          assumption.
        * simpl. constructor. congruence.
          simpl. change clock to (S (1 + 2 * length vl1) + m1).
          inv H1. constructor.
          eapply step_term_term_plus.
          eapply params_eval_create.
          simpl. rewrite Nat.eqb_refl. reflexivity.
          assumption.
      }

      (* We assert that the frame stack with the ˝try˝ expressions are equivalent
        in as many steps that are needed to evaluate the closures. *)
      assert (Hrel : Frel (4 + 2 * length vl1 + 1 + m1) (* dirty trick here with 0 *)
          (FTry 1 (EApp (˝VVar 0) (map VVal vl1)) 0 (ETuple (map VVal vl1))::F1)
          (FTry 1 (EApp (˝VVar 0) (map VVal vl2)) 0 (ETuple (map VVal vl2))::F2)
            ). {
        clear Heval_e.
        split. 2: split.
        1-2: split; [ constructor; [constructor|apply H5] |
                      constructor; simpl; [trivial | apply H5]].
        1-4: do 2 constructor; auto; apply indexed_to_forall; apply biforall_vrel_closed in H1; clear -H1.

        (* boiler plate codes: *)
        1-2: destruct H1 as [H1 _]; induction vl1; simpl; auto; inv H1; constructor;
             [ constructor; eapply loosen_scope_val; [|eassumption]; lia | auto].
        1-2: destruct H1 as [_ H1]; induction vl2; simpl; auto; inv H1; constructor;
             [ constructor; eapply loosen_scope_val; [|eassumption]; lia | auto].
        (****)

        split. 2: split.
        all: intros.
        * deriv. inv H7. inv H16. inv H8.
          simpl in H17.
          deriv. deriv. deriv. inv H1.
          - deriv.
            simpl in Hmn1.
            pose proof (Rel_create_result _ [] [] (IApp hd) (IApp hd') ltac:(auto) ltac:(constructor; eauto)).
            intuition. destruct H7 as [eff0 [eff0' H7]].
            intuition.
            + destruct_hyps.
              specialize (H1 k ltac:(lia)) as [Hrel [Eq1 Eq2]].
              rewrite Eq1 in H11. invSome.
              eapply Hrel in H14 as [kk D]. 2: reflexivity.
              2: eapply Frel_downclosed in H5; eassumption.
              eexists. constructor; auto. simpl.
              constructor; auto. constructor; auto.
              constructor. econstructor. congruence. eauto.
              exact D.
              Unshelve. lia.
            + destruct_hyps. rewrite H7 in H11. invSome.
              eapply H5 in H14 as [kk D]. 2: lia. 2: eapply biforall_impl;[|eassumption]; intros; downclose_Vrel.
              eexists. constructor; auto. simpl.
              constructor; auto. constructor; auto.
              constructor. econstructor. congruence. eauto.
              exact D.
              Unshelve. lia.
            + destruct_hyps. rewrite H7 in H11. invSome.
              eapply H5 in H14 as [kk D]. 2: lia. 2: eapply Excrel_downclosed; eassumption.
              eexists. constructor; auto. simpl.
              constructor; auto. constructor; auto.
              constructor. econstructor. congruence. eauto.
              exact D.
              Unshelve. lia.
            + congruence.
          - inv H13. inv H17.
            rewrite map_map in H11.
            rewrite closed_ignores_sub_val in H11. 2: now apply Vrel_closed_l in H7.
            rewrite map_subst_closed_VVal in H11.
            2: by apply biforall_vrel_closed in H8 as [].
            assert (exists r eff, Some (r, eff) =
                    create_result (IApp hd) (hd0 :: tl)) as [result [eff1 EQ]]. {
              simpl. repeat break_match_goal; do 2 eexists; reflexivity.
            }
            eapply term_step_term in H11.
            2: eapply params_eval_create.
            2: exact EQ.
            simpl in Hmn1.
            assert (list_biforall (Vrel (k0 - (1 + 2 * Datatypes.length tl)))
                                  (hd0 :: tl) (hd'0 :: tl') ) as Hfinally.
            {
              constructor. downclose_Vrel.
              eapply biforall_impl. 2: eassumption. intros. downclose_Vrel.
            }
            epose proof (Rel_create_result_relaxed _ (hd0 :: tl) (hd'0 :: tl') (IApp hd) (IApp hd') Hfinally _). Unshelve.
            4: {
              split. 2: split.
              1-2: constructor; now apply Vrel_closed in H0.
              downclose_Vrel.
            }
            intuition. destruct H10 as [eff0 [eff0' H12]].
            intuition.
            + destruct_hyps. simpl in Hmn1.
              specialize (H1 (k0 - (1 + 2 * Datatypes.length tl)) ltac:(lia)).
              destruct H1 as [Hrel [H1_1 H1_2]].
              rewrite H1_1 in EQ. invSome. eapply Hrel in H11 as [k D].
              eexists. constructor. reflexivity. simpl.
              do 2 constructor.
              do 2 constructor. congruence. rewrite closed_ignores_sub_val.
              2: now apply Vrel_closed_r in H7.
              rewrite map_map, map_subst_closed_VVal.
              2: by apply biforall_vrel_closed in H8 as [].
              constructor.
              eapply step_term_term_plus. eapply params_eval_create.
              simpl app. setoid_rewrite H1_2. reflexivity.
              exact D.
              lia.
              eapply Frel_downclosed. eassumption.
              Unshelve. lia. lia.
            + destruct_hyps.
              rewrite H10 in EQ. invSome.
              eapply H5 in H11 as [k D].
              eexists. constructor. reflexivity. simpl.
              do 2 constructor.
              do 2 constructor. congruence. rewrite closed_ignores_sub_val.
              2: now apply Vrel_closed_r in H7.
              rewrite map_map, map_subst_closed_VVal.
              2: by apply biforall_vrel_closed in H8 as [].
              constructor.
              eapply step_term_term_plus. eapply params_eval_create.
              simpl app. setoid_rewrite H12.
              reflexivity.
              exact D. simpl in Hmn1. lia.
              eapply biforall_impl. 2: eassumption.
              intros. downclose_Vrel.
              Unshelve. lia.
            + destruct_hyps.
              rewrite H10 in EQ. invSome.
              eapply H5 in H11 as [k D].
              eexists. constructor. reflexivity. simpl.
              do 2 constructor.
              do 2 constructor. congruence. rewrite closed_ignores_sub_val.
              2: now apply Vrel_closed_r in H7.
              rewrite map_map, map_subst_closed_VVal.
              2: by apply biforall_vrel_closed in H8 as [].
              constructor.
              eapply step_term_term_plus. eapply params_eval_create.
              simpl app. setoid_rewrite H12.
              reflexivity.
              exact D. simpl in Hmn1. lia.
              eapply Excrel_downclosed. eassumption.
              Unshelve. simpl in Hmn1. lia.
            + congruence.
            + lia.
            + lia.
        * inv H8. (* Having 0 params in ˝catch˝ is exploited here,
                     because we only want to evaluate the ˝of˝ subexpression
                     in this ˝try˝ expression.
                   *)
        * inv H7.
      }

      (* Finally, we combine the previous assertions with the closures
         being in Rrel (H2). *)
      inv Heval_e.
      epose proof (H2 := H2 _ _ _ _ Hrel H10).
      Unshelve. 2: lia.
      clear -H2 H1. (* DANGER, nothing else is needed for now, however this
                               is fragile if refactoring is needed *)
      (* We deconstruct the evaluation in the premise: *)
      inv H2. deriv. simpl in H9. deriv. deriv. simpl in H2.
      deriv.
      rewrite map_map, map_subst_closed_VVal in H5.
      2: by apply biforall_vrel_closed in H1 as [].
      destruct vl2.
      - deriv. simpl in H4. apply biforall_length in H1. rewrite H1 in H4.
        simpl in H4. invSome. eexists. eassumption.
      - deriv. deriv.
        eapply term_step_term in H2. 2: eapply params_eval_create.
        + eexists. eassumption.
        + simpl. apply biforall_length in H1. rewrite H1, Nat.eqb_refl. reflexivity.
  (* Bitstring - here we exploit guards rather than pattern matching *)
  * epose proof (H [FCase1 [([PVar], (°ECall (˝erlang) (˝VLit "=="%string) [˝VBitstring b; ˝VVar 0]), ˝VNil);([PVar], ˝ttrue , °inf)]] ltac:(scope_solver) _) as H0; repeat deriv.
    - simpl in H8. invMatch. simpl in *. repeat deriv.
      cbn in H6. destruct (bvn_eqb b bits) eqn:Hbeq; invSome.
      + apply bvn_eqb_eq in Hbeq. subst. choose_compat_lemma.
      + repeat deriv.
        deriv_inf.
  Unshelve.
    econstructor; econstructor; auto; econstructor;
    [simpl; reflexivity|];
    simpl; econstructor; auto; econstructor;
    constructor; auto;
    constructor; auto.
    constructor; constructor. congruence.
    constructor. constructor.
    constructor. econstructor. cbn.
    rewrite bvn_eqb_refl. reflexivity.
    repeat constructor.
Qed.

(** CIU-related open values are related as open values. *)
Lemma CIU_open_Vrel_open :
  forall Γ a b, CIU_open Γ (˝a) (˝b) -> Vrel_open Γ a b.
Proof.
  intros Γ a b H.
  pose proof (CIU_open_scope_l H) as Hsc.
  inversion Hsc as [|? ? Hsc'| |]; subst. inv Hsc'.
  intros n ξ1 ξ2 HG.
  pose proof (proj1 (proj2 HG)) as Hξ2.
  specialize (H ξ2 Hξ2) as Hciu.
  simpl in Hciu.
  pose proof (CIU_Val_compat_closed_reverse _ _ Hciu) as Hall.
  eapply Vrel_trans.
  - by eapply Vrel_Fundamental.
  - exact Hall.
Qed.

(** Values related as open expressions are related as open values. *)
Theorem Erel_open_Vrel_open :
  forall Γ a b, Erel_open Γ (˝a) (˝b) -> Vrel_open Γ a b.
Proof.
  intros Γ a b H.
  apply CIU_open_Vrel_open.
  by apply CIU_iff_Erel.
Qed.

(** Related tuples have pairwise related elements (as open expressions). *)
Lemma Erel_Tuple_compat_reverse :
  forall Γ l l', Erel_open Γ (˝VTuple l) (˝VTuple l') ->
    list_biforall (Erel_open Γ) (map VVal l) (map VVal l').
Proof.
  induction l; destruct l'; intros; auto.
  * exfalso. apply CIU_iff_Erel in H.
      assert (⟨ [FCase1 [([PTuple []], ˝ttrue, ˝VNil);([PVar], ˝ttrue, °inf)]], ˝VTuple [] ⟩↓). {
        eexists. econstructor. scope_solver.
        econstructor. reflexivity. simpl.
        constructor. auto.
        econstructor.
        do 2 constructor. auto.
      }
      specialize (H (default_subst VNil) ltac:(auto)). simpl in H.
      apply H in H0. 2: scope_solver.
      deriv_inf.
  * exfalso. apply CIU_iff_Erel in H.
      assert (⟨ [FCase1 [([PTuple (repeat PVar (length (a :: l)))], ˝ttrue, ˝VNil);([PVar], ˝ttrue, °inf)]], (˝VTuple (a :: l)).[default_subst VNil]ᵣ ⟩↓). {
        assert (VALCLOSED (VTuple (a :: l)).[default_subst VNil]ᵥ). {
          apply CIU_open_scope_l in H.
          inversion H as [|? ? Hsc| |]; subst. inv Hsc.
          apply -> subst_preserves_scope_val; eauto.
        }
        eexists. simpl. econstructor.
        econstructor. apply (match_pattern_list_tuple_vars_map (a :: l)). simpl.
        constructor. auto.
        econstructor. simpl.
        do 2 constructor. now auto.
      }
      specialize (H (default_subst VNil) ltac:(auto)). simpl in H.
      apply H in H0. 2: scope_solver.
      2-3: try rewrite repeat_length; case_match; [by constructor|repeat_scope;
        rewrite repeat_length in *; lia].
      deriv_inf.
  * simpl.
    assert (Erel_open Γ (˝VTuple l) (˝VTuple l')). {
      apply CIU_iff_Erel in H.
      apply CIU_iff_Erel.
      intros ??. apply H in H0. clear H. simpl in *.
      destruct H0 as [Hsc1 [Hsc2 Hrel]].
      assert (VALCLOSED (VTuple l).[ξ]ᵥ /\ VALCLOSED (VTuple l').[ξ]ᵥ) as [Hsc3 Hsc4]. {
        simpl in *.
        destruct_scopes. simpl. split; constructor; intros;
          try apply (H1 (S i)); try apply (H2 (S i)); slia.
      }
      split. 2: split.
      1-2: do 2 constructor; auto.
      intros.
      epose proof (Hrel (FCase1 [([PTuple (repeat PVar (length (a :: l)))], ˝ttrue, ˝VTuple (varsFrom 1 (length l)));([PVar], ˝ttrue , °inf)] :: F) _ _) as Hrel.
      repeat deriv.
      * pose proof (match_pattern_list_tuple_vars_length (1 + length l) (map (fun x => x.[ξ]ᵥ) (v::l')) vs') as H1. simpl repeat in H1.
        apply H1 in H9 as Hmatch. destruct Hmatch as [Hlen EQ].
        simpl length in *. rewrite length_map in Hlen. clear H1. destruct vs'; inv EQ.
        simpl in H10. repeat deriv.
        pose proof (map_varsFrom (length l) 1 (map (fun x => x.[ξ]ᵥ) (v :: l')) ltac:(rewrite length_map;slia)) as H17'.
        simpl in H17'. setoid_rewrite H17' in H2.
        replace (length l) with (length l') in H2 by lia.
        rewrite <- (length_map (fun x => x.[ξ]ᵥ) l') in H2.
        rewrite firstn_all in H2. exists (S k1). econstructor; auto.
      * deriv_inf.
      Unshelve.
        - destruct H. split.
          + constructor; auto. scope_solver; auto.
            1-2: try rewrite repeat_length; case_match; [by constructor|repeat_scope;
                rewrite repeat_length in *; lia].
            intros. rewrite scope_repeat_var.
            pose proof (varsFrom_scope (length l) 1 i).
            eapply loosen_scope_val. 2: eassumption.
            rewrite varsFrom_length in H2. lia.
          + constructor. simpl. trivial. assumption.
        - inv H0. inv H1. 2: { inv H0. }
          pose proof (match_pattern_list_tuple_vars (map (fun x : Val => x.[ξ]ᵥ) (a :: l))). rewrite length_map in H0.
          destruct_scopes; econstructor; econstructor; auto; econstructor.
          apply H0.
          simpl; econstructor. auto. econstructor; simpl;
          constructor;
          rewrite (map_varsFrom _ 1 (a.[ξ]ᵥ::map (substVal ξ) l)); try (rewrite length_map; slia).
          all: simpl; try rewrite drop_0.
          2: rewrite length_map; lia.
          rewrite firstn_all2. 2: by rewrite length_map.
          eassumption.
    }
    apply IHl in H0. constructor; auto.
    apply biforall_length in H0. do 2 rewrite length_map in H0.
    apply CIU_iff_Erel in H.
    apply CIU_iff_Erel.
    intros ??. apply H in H1. clear H. simpl in *.
    destruct H1 as [Hsc1 [Hsc2 Hrel]].
    assert (VALCLOSED a.[ξ]ᵥ /\ VALCLOSED v.[ξ]ᵥ) as [Hsc3 Hsc4]. {
      simpl in *.
      destruct_scopes. simpl. split; try apply (H3 0); try apply (H2 0); slia.
    }
    split. 2: split.
    1-2: do 2 constructor; auto.
    intros.
    epose proof (Hrel (FCase1 [([PTuple (repeat PVar (length (a :: l)))], ˝ttrue, ˝VVar 0);([PVar], ˝ttrue , °inf)] :: F) _ _) as Hrel.
    repeat deriv.
    - pose proof (match_pattern_list_tuple_vars_length (1 + length l) (map (fun x => x.[ξ]ᵥ) (v::l')) vs') as H1. simpl repeat in H1.
      apply H1 in H10 as Hmatch. destruct Hmatch as [Hlen EQ].
      simpl length in *. rewrite length_map in Hlen. clear H1. destruct vs'; inv EQ.
      simpl in H11. repeat deriv.
      eexists. econstructor; eassumption.
    - deriv_inf.
  Unshelve.
    + destruct H. split.
      ** constructor; auto. scope_solver.
         all:try rewrite repeat_length; case_match; [by constructor|repeat_scope;
            rewrite repeat_length in *; lia].
      ** constructor. simpl. trivial. assumption.
    + inv H1. inv H2. 2: { inv H1. }
      pose proof (match_pattern_list_tuple_vars (map (fun x : Val => x.[ξ]ᵥ) (a :: l))).
      rewrite length_map in H1.
      destruct_scopes; econstructor; econstructor; auto; econstructor.
      apply H1.
      simpl; econstructor. auto. econstructor; simpl;
      constructor.
      cbn. auto.
      simpl. eassumption.
Qed.

(** Related maps have pairwise related keys and values (as open
    expressions). *)
Lemma Erel_Map_compat_reverse :
  forall Γ l l', Erel_open Γ (˝VMap l) (˝VMap l') ->
    list_biforall (fun '(e1, e2) '(e1', e2') => Erel_open Γ e1 e1' /\ Erel_open Γ e2 e2') (map (fun '(e1, e2) => (˝e1, ˝e2)) l) (map (fun '(e1, e2) => (˝e1, ˝e2)) l').
Proof.
  induction l; destruct l'; intros; auto.
  * exfalso. apply CIU_iff_Erel in H.
      assert (⟨ [FCase1 [([PMap []], ˝ttrue, ˝VNil);([PVar], ˝ttrue, °inf)]], ˝VMap [] ⟩↓). {
        eexists. econstructor. scope_solver.
        econstructor. reflexivity. simpl.
        constructor. auto.
        econstructor. simpl.
        do 2 constructor. auto.
      }
      specialize (H (default_subst VNil) ltac:(auto)). simpl in H.
      apply H in H0. 2: scope_solver.
      deriv_inf.
  * exfalso. apply CIU_iff_Erel in H.
      assert (⟨ [FCase1 [([PMap (repeat (PVar, PVar) (length (a :: l)))], ˝ttrue, ˝VNil);([PVar], ˝ttrue, °inf)]], (˝VMap (a :: l)).[default_subst VNil]ᵣ ⟩↓). {
        assert (VALCLOSED (VMap (a :: l)).[default_subst VNil]ᵥ). {
          apply CIU_open_scope_l in H.
          inversion H as [|? ? Hsc| |]; subst. inv Hsc.
          apply -> subst_preserves_scope_val; eauto.
        }
        eexists. simpl. econstructor. destruct a.
        econstructor. apply (match_pattern_list_map_vars_prod_map ((v, v0) :: l)).
        simpl.
        constructor. auto.
        econstructor. simpl.
        do 2 constructor. auto.
      }
      specialize (H (default_subst VNil) ltac:(auto)). simpl in H.
      apply H in H0. 2: scope_solver.
      2-5: try rewrite repeat_length; case_match; [by constructor|repeat_scope;
        rewrite repeat_length in *; lia].
      deriv_inf.
  * simpl.
    assert (Erel_open Γ (˝VMap l) (˝VMap l')). {
      apply CIU_iff_Erel in H.
      apply CIU_iff_Erel.
      intros ??. apply H in H0. clear H. simpl in *.
      destruct H0 as [Hsc1 [Hsc2 Hrel]].
      assert (VALCLOSED (VMap l).[ξ]ᵥ /\ VALCLOSED (VMap l').[ξ]ᵥ) as [Hsc3 Hsc4]. {
        simpl in *.
        destruct_scopes. simpl. split; constructor; intros;
          try apply (H1 (S i)); try apply (H5 (S i));
          try apply (H0 (S i)); try apply (H4 (S i)); slia.
      }
      split. 2: split.
      1-2: do 2 constructor; auto.
      intros.
      epose proof (Hrel (FCase1 [([PMap (repeat (PVar, PVar) (length (a :: l)))], ˝ttrue, ˝VMap (deflatten_list (varsFrom 2 (length (flatten_list l)))));([PVar], ˝ttrue , °inf)] :: F) _ _) as H4.
        repeat deriv.
        * pose proof (match_pattern_list_map_vars_length (1 + length l) (map (prod_map (fun x => x.[ξ]ᵥ) (fun x => x.[ξ]ᵥ)) (p::l')) vs') as H1. simpl repeat in H1. destruct p.
          apply H1 in H9 as Hmatch. destruct Hmatch as [Hlen EQ].
          simpl length in *. clear H1. destruct vs'; inv EQ.
          simpl in H10. repeat deriv.
          pose proof (length_flatten_list (map (prod_map (fun x0 => x0.[ξ]ᵥ) (fun x0 => x0.[ξ]ᵥ)) l)) as Hlen1.
          pose proof (length_flatten_list (map (prod_map (fun x0 => x0.[ξ]ᵥ) (fun x0 => x0.[ξ]ᵥ)) l')) as Hlen2.
          epose proof (map_varsFrom (length (flatten_list (map (prod_map (fun x0 => x0.[ξ]ᵥ) (fun x0 => x0.[ξ]ᵥ)) l))) 2 (v.[ξ]ᵥ :: v0.[ξ]ᵥ :: flatten_list (map (prod_map (fun x0 => x0.[ξ]ᵥ) (fun x0 => x0.[ξ]ᵥ)) l')) ltac:(simpl; rewrite length_map in Hlen1, Hlen2, Hlen; lia)) as H13'.
          replace (map
        (prod_map
           (substVal
              (v.[ξ]ᵥ
               .: v0.[ξ]ᵥ
                  .: list_subst
                       (flatten_list
                          (map (prod_map (λ x : Val, x.[ξ]ᵥ) (λ x : Val, x.[ξ]ᵥ)) l'))
                       idsubst))
           (substVal
              (v.[ξ]ᵥ
               .: v0.[ξ]ᵥ
                  .: list_subst
                       (flatten_list
                          (map (prod_map (λ x : Val, x.[ξ]ᵥ) (λ x : Val, x.[ξ]ᵥ)) l'))
                       idsubst)))
        (deflatten_list (varsFrom 2 (base.length (flatten_list l))))) with
                  (deflatten_list (map (fun x : Val => x.[list_subst (v.[ξ]ᵥ :: v0.[ξ]ᵥ :: flatten_list (map (prod_map (fun x0 => x0.[ξ]ᵥ) (fun x0 => x0.[ξ]ᵥ)) l')) idsubst]ᵥ)
                  (varsFrom 2 (Datatypes.length (flatten_list l))))) in H2.
          2: {
            rewrite length_map in *.
            replace (length (flatten_list l)) with (length (flatten_list l')).
            clear. rewrite deflatten_map_prod_map. reflexivity.
            do 2 rewrite length_flatten_list. lia.
          }
          simpl in H13', H2. rewrite length_flatten_list in H13', H2.
          rewrite length_map in H13'.
          setoid_rewrite H13' in H2.
          replace (Datatypes.length l * 2) with
                  (length (flatten_list (map (prod_map (fun x0 => x0.[ξ]ᵥ) (fun x0 => x0.[ξ]ᵥ)) l')))
            in H2 by (rewrite length_flatten_list; lia).
          rewrite firstn_all, skipn_O in H2.
          rewrite flatten_deflatten in H2. exists (S k0).
          econstructor; auto.
        * deriv_inf.
      Unshelve.
        - destruct H. split.
          + constructor; auto. do 4 scope_solver_step; auto.
            1: { scope_solver.
                 1-4:try rewrite repeat_length; case_match; [by constructor|repeat_scope;
                    rewrite repeat_length in *; lia]. }
            constructor.
            apply VMap_scope_Forall, deflatten_keeps_prop_match.
            rewrite indexed_to_forall with (def := VNil). intros.
            rewrite length_flatten_list.
            rewrite scope_repeat_var_prod.
            pose proof (varsFrom_scope (length l * 2) 2 i).
            eapply loosen_scope_val. 2: exact H3.
            rewrite varsFrom_length, length_flatten_list in H2. lia.
          + constructor. simpl. trivial. assumption.
        - inv H0. inv H1. 2: { inv H0. }
          destruct a.
          pose proof (match_pattern_list_map_vars (map (prod_map (λ x : Val, x.[ξ]ᵥ) (λ x : Val, x.[ξ]ᵥ)) ((v, v0) :: l))). rewrite length_map in H0.
          destruct_scopes; econstructor; econstructor; auto; econstructor.
          apply H0.
          simpl; econstructor. auto. econstructor; simpl;
          constructor.
          rewrite deflatten_map_prod_map.
          rewrite (map_varsFrom _ _ (v.[ξ]ᵥ :: v0.[ξ]ᵥ :: (flatten_list
                        (map (prod_map (λ x : Val, x.[ξ]ᵥ) (λ x : Val, x.[ξ]ᵥ)) l)))).
          replace (length (flatten_list l)) with
                  (length (skipn 2
            (flatten_list (map (prod_map (λ x : Val, x.[ξ]ᵥ) (λ x : Val, x.[ξ]ᵥ)) ((v, v0) :: l))))).
          2: {
            rewrite length_skipn, length_flatten_list, length_flatten_list, length_map.
            simpl. lia.
          }
          rewrite firstn_all. simpl.
          rewrite skipn_O, flatten_deflatten. eassumption.
          simpl. rewrite length_flatten_list, length_flatten_list, length_map. slia.
    }
    apply IHl in H0. constructor; auto.
    apply biforall_length in H0. do 2 rewrite length_map in H0.
    apply CIU_iff_Erel in H.
    destruct a as [v1 v2], p as [v1' v2'].

    (* boiler plate code starts here *)
    split.
    {
      apply CIU_iff_Erel.
      intros ??. apply H in H1. clear H. simpl in *.
      destruct H1 as [Hsc1 [Hsc2 Hrel]].
      assert (VALCLOSED v1.[ξ]ᵥ /\ VALCLOSED v1'.[ξ]ᵥ) as [Hsc3 Hsc4]. {
        simpl in *.
        destruct_scopes. simpl. split; try apply (H1 0); try apply (H2 0); slia.
      }
      split. 2: split.
      1-2: do 2 constructor; auto.
      intros.
      epose proof (Hrel (FCase1 [([PMap (repeat (PVar, PVar) (length ((v1, v2) :: l)))], ˝ttrue, ˝VVar 0);([PVar], ˝ttrue , °inf)] :: F) _ _) as Hrel.
      repeat deriv.
      - pose proof (match_pattern_list_map_vars_length (1 + length l) (map (prod_map (λ x : Val, x.[ξ]ᵥ) (λ x : Val, x.[ξ]ᵥ)) ((v1', v2')::l')) vs') as H1. simpl repeat in H1.
        apply H1 in H10 as Hmatch. destruct Hmatch as [Hlen EQ].
        simpl length in *. rewrite length_map in Hlen. clear H1. destruct vs'; inv EQ.
        simpl in H11. repeat deriv.
        eexists. econstructor; eassumption.
      - deriv_inf.
    Unshelve.
      + destruct H. split.
        ** scope_solver; auto.
           all:try rewrite repeat_length; case_match; [by constructor|repeat_scope;
            rewrite repeat_length in *; lia].
        ** constructor. simpl. trivial. assumption.
      + inv H1. inv H2. 2: { inv H1. }
        pose proof (match_pattern_list_map_vars (map (prod_map (λ x : Val, x.[ξ]ᵥ) (λ x : Val, x.[ξ]ᵥ)) ((v1,v2) :: l))).
        rewrite length_map in H1.
        destruct_scopes; econstructor; econstructor; auto; econstructor.
        apply H1.
        simpl; econstructor. auto. econstructor; simpl;
        constructor.
        cbn. auto.
        simpl. eassumption.
    }
    { (* Same as before, except at two places *)
      apply CIU_iff_Erel.
      intros ??. apply H in H1. clear H. simpl in *.
      destruct H1 as [Hsc1 [Hsc2 Hrel]].
      assert (VALCLOSED v2.[ξ]ᵥ /\ VALCLOSED v2'.[ξ]ᵥ) as [Hsc3 Hsc4]. { (* difference here *)
        simpl in *.
        destruct_scopes. simpl. split; try apply (H5 0); try apply (H6 0); slia.
      }
      split. 2: split.
      1-2: do 2 constructor; auto.
      intros.
      epose proof (Hrel (FCase1 [([PMap (repeat (PVar, PVar) (length ((v1, v2) :: l)))], ˝ttrue, ˝VVar 1);([PVar], ˝ttrue , °inf)] :: F) _ _) as Hrel. (* difference here: VVar 1 !!! *)
      repeat deriv.
      - pose proof (match_pattern_list_map_vars_length (1 + length l) (map (prod_map (λ x : Val, x.[ξ]ᵥ) (λ x : Val, x.[ξ]ᵥ)) ((v1', v2')::l')) vs') as H1. simpl repeat in H1.
        apply H1 in H10 as Hmatch. destruct Hmatch as [Hlen EQ].
        simpl length in *. rewrite length_map in Hlen. clear H1. destruct vs'; inv EQ.
        simpl in H11. repeat deriv.
        eexists. econstructor; eassumption.
      - deriv_inf.
    Unshelve.
      + destruct H. split.
        ** scope_solver; auto.
           all:try rewrite repeat_length; case_match; [by constructor|repeat_scope;
            rewrite repeat_length in *; lia].
        ** constructor. simpl. trivial. assumption.
      + inv H1. inv H2. 2: { inv H1. }
        pose proof (match_pattern_list_map_vars (map (prod_map (λ x : Val, x.[ξ]ᵥ) (λ x : Val, x.[ξ]ᵥ)) ((v1,v2) :: l))).
        rewrite length_map in H1.
        destruct_scopes; econstructor; econstructor; auto; econstructor.
        apply H1.
        simpl; econstructor. auto. econstructor; simpl;
        constructor.
        cbn. auto.
        simpl. eassumption.
    }
Qed.

(** The body of a closed closure remains closed after substituting the
    closure list and the right number of closed arguments into it. *)
Local Lemma Clos_body_subst_closed :
  forall ext id b l ξ,
    VALCLOSED (VClos ext id (length l) b).[ξ]ᵥ -> Forall (fun v => VALCLOSED v) l ->
    EXPCLOSED b.[ξ >> list_subst (convert_to_closlist ext ++ l) idsubst].
Proof.
  intros ext id b l ξ Hcl Hl. simpl in Hcl. destruct_scopes. rewrite length_map in *.
  rewrite subst_comm, <- subst_comp_exp. simpl_convert_length.
  apply -> subst_preserves_scope_exp; eauto.
  apply scoped_list_subscoped_eq; auto.
  * by rewrite length_map, length_app, length_map.
  * rewrite map_app. fold (convert_to_closlist ext). rewrite convert_map.
    apply Forall_app. split.
    - apply closlist_scope. intros i Hi. rewrite length_map in Hi.
      rewrite length_map. by apply H2.
    - by rewrite map_ignores_sub_val.
Qed.

(** The bodies of CIU-related closures with the same arity and identifier
    are CIU-related, for any closing substitution and closed arguments. *)
Lemma CIU_Clos_compat_reverse :
  forall Γ b1 b2 ext1 ext2 id1 id2 p1 p2, p1 = p2 -> id1 = id2 ->
    CIU_open Γ (˝VClos ext1 id1 p1 b1) (˝VClos ext2 id2 p2 b2) ->
    forall ξ l, SUBSCOPE Γ ⊢ ξ ∷ 0 -> Forall (fun v => VALCLOSED v) l -> length l = p1 ->
      CIU (b1.[list_subst (convert_to_closlist ext1 ++ l) idsubst].[ξ])
          (b2.[list_subst (convert_to_closlist ext2 ++ l) idsubst].[ξ]).
Proof.
  intros Γ b1 b2 ext1 ext2 id1 id2 p1 p2 Hp Hid HCIU ξ l Hξ Hl Hlen. subst.
  assert (VALCLOSED (VClos ext1 id2 (length l) b1).[ξ]ᵥ /\
          VALCLOSED (VClos ext2 id2 (length l) b2).[ξ]ᵥ) as [Hcl1 Hcl2]. {
    apply CIU_open_scope in HCIU as [Hs1 Hs2].
    inversion Hs1 as [|? ? Hs1'| |]; inversion Hs2 as [|? ? Hs2'| |]; subst.
    inv Hs1'. inv Hs2'.
    split; apply -> subst_preserves_scope_val; eauto.
  }
  split. 2: split.
  (* scopes *)
  1-2: constructor; rewrite subst_comp_exp; by eapply Clos_body_subst_closed.
  (* evaluation *)
  intros F HF HD.
  apply HCIU in Hξ as [_ [_ Hrel]]. clear HCIU.
  unshelve (epose proof (Hrel (FApp1 (map VVal l) :: F) _ _)).
  {
    split.
    * constructor; auto. constructor. clear -Hl. induction l; simpl; inv Hl; constructor; auto.
      apply HF.
    * constructor. simpl. trivial. apply HF.
  }
  {
    destruct HD as [k D].
    simpl. destruct l.
    * eexists. constructor. auto. constructor. econstructor. congruence.
      reflexivity. simpl.
      rewrite subst_comp_exp, substcomp_list_eq, substcomp_id_l.
      rewrite subst_comp_exp in D. rewrite <- convert_map.
      2: simpl_convert_length;slia.
      rewrite scons_substcomp_list in D.
      rewrite app_nil_r in *. eassumption.
    * eexists. simpl. constructor; auto. constructor.
      constructor. congruence. inv Hl. constructor; auto.
      eapply step_term_term_plus. eapply params_eval_create.
      2: rewrite subst_comp_exp in D; rewrite scons_substcomp_list, substcomp_id_r in D; eassumption.
      simpl. rewrite Nat.eqb_refl.
      rewrite subst_comp_exp, substcomp_list_eq, substcomp_id_l.
      rewrite <- convert_map.
      2: simpl_convert_length;slia.
      rewrite map_app.
      rewrite (map_ignores_sub_val (v::l)).
      2: now constructor.
      reflexivity.
  }
  destruct H as [k D]. simpl in D. inv D. destruct l.
  * inv H1. inv H4. simpl in H3.
    rewrite subst_comp_exp, substcomp_list_eq, substcomp_id_l in H3.
    rewrite subst_comp_exp. rewrite <- convert_map in H3.
    2: simpl_convert_length;slia.
    rewrite scons_substcomp_list.
    rewrite app_nil_r in *. eexists. invSome. eassumption.
  * inv H1. inv H4. inv H7. eapply term_step_term in H1.
    2: eapply params_eval_create. eexists. eassumption.
    simpl. rewrite Nat.eqb_refl. f_equal. f_equal.
    do 2 rewrite subst_comp_exp. rewrite substcomp_list_eq, substcomp_id_l.
    rewrite <- convert_map.
    2: simpl_convert_length;slia.
    rewrite scons_substcomp_list, substcomp_id_r.
    rewrite map_app. rewrite (map_ignores_sub_val (v::l)).
    2: assumption. reflexivity.
Qed.

