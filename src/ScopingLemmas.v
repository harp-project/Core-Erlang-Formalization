(**
  This file includes a number of properties and their proofs about scoping and
  substitution.
 *)

From CoreErlang Require Export Manipulation.

(**
  The following tactics extract the transformation function from `map` (i.e., its
  first argument) into a new parameter.
*)
Ltac extract_map_fun F :=
  match goal with
  | |- context G [map ?f _] => remember f as F
  | [H : context G [map ?f _] |- _ ] =>  remember f as F
  end.

Tactic Notation "extract_map_fun" "in" constr(H) "as" ident(F) :=
  match type of H with 
  | context G [map ?f _] => remember f as F
  end.

Definition default_segment := Build_Segment PNil VNil 1 IntType Unsigned BigEndian.

(** An introduction rule for the scoping of `case` expressions with
    `Forall`-style premises (instead of the indexed premises of
    `scoped_case`). *)
Lemma scoped_case_Forall : forall Γ e l,
  EXP Γ ⊢ e ->
  Forall (fun '(p, g, b) => Forall (PatScoped Γ) p /\ EXP PatListVars p + Γ ⊢ g /\ EXP PatListVars p + Γ ⊢ b) l ->
  EXP Γ ⊢ ° ECase e l.
Proof.
  intros Γ e l He Hl.
  rewrite indexed_to_forall with (def := ([], ˝VNil, ˝VNil)) in Hl.
  do 2 constructor; auto.
  all: intros i Hi.
  all: specialize (Hl i Hi).
  all: assert (E1 : nth i (map (fst ∘ fst) l) [] = (fst ∘ fst) (nth i l ([], ˝VNil, ˝VNil))) by exact (map_nth (fst ∘ fst) l ([], ˝VNil, ˝VNil) i).
  all: assert (E2 : nth i (map (snd ∘ fst) l) (˝VNil) = (snd ∘ fst) (nth i l ([], ˝VNil, ˝VNil))) by exact (map_nth (snd ∘ fst) l ([], ˝VNil, ˝VNil) i).
  all: assert (E3 : nth i (map snd l) (˝VNil) = snd (nth i l ([], ˝VNil, ˝VNil))) by exact (map_nth snd l ([], ˝VNil, ˝VNil) i).
  all: rewrite ?E1, ?E2, ?E3.
  all: destruct (nth i l ([], ˝VNil, ˝VNil)) as [[p g] b]; simpl in *.
  - apply Hl.
  - apply Hl.
  - intros j Hj. destruct Hl as [Hpats _]. rewrite indexed_to_forall with (def := PNil) in Hpats.
    apply Hpats. exact Hj.
Qed.

(** An introduction rule for the scoping of `letrec` expressions with a
    `Forall`-style premise for the definitions (instead of the indexed
    premise of `scoped_letRec`). *)
Lemma scoped_letrec_Forall : forall Γ l e,
  Forall (fun '(vl, b) => EXP length l + vl + Γ ⊢ b) l ->
  EXP length l + Γ ⊢ e ->
  EXP Γ ⊢ ° ELetRec l e.
Proof.
  intros Γ l e Hl He.
  rewrite indexed_to_forall with (def := (0, ˝VNil)) in Hl.
  do 2 constructor; auto. intros i Hi.
  rewrite !map_nth with (d := (0, ˝VNil)).
  specialize (Hl i Hi). by destruct nth.
Qed.

(** An introduction rule for the scoping of map expressions with a
    `Forall`-style premise (instead of the indexed premises of
    `scoped_emap`). *)
Lemma scoped_map_Forall : forall Γ l,
  Forall (PBoth (fun e => EXP Γ ⊢ e)) l ->
  EXP Γ ⊢ ° EMap l.
Proof.
  intros Γ l Hl.
  apply PBoth_left in Hl as Hl1. apply PBoth_right in Hl as Hl2.
  rewrite indexed_to_forall, length_map in Hl1, Hl2.
  do 2 constructor; intros i Hi; [apply Hl1 in Hi|apply Hl2 in Hi]; eassumption.
Qed.

(** Scoped values are scoped as expressions. *)
Lemma Valscope_lift :
  forall Γ l, Forall (ValScoped Γ) l ->
    Forall (ExpScoped Γ) (map VVal l).
Proof.
  intros Γ l Hall. induction Hall; simpl; auto.
Qed.

(* TODO: develop lemmas like above with Forall-style premises for automatic
   scope-solving. We also need their opposite direction. *)

(** Conversion of the indexed scoping premises of closed `case` clauses
    (patterns scoped in the empty context) into the `Forall`-style form (used,
    e.g., by `FCLOSED (FCase1 l)`), and back. *)
Proposition clause_scope l :
  (forall i : nat,
  i < Datatypes.length l ->
  EXP PatListVars (nth i (map (fst ∘ fst) l) [])
  ⊢ nth i (map (snd ∘ fst) l) (˝ VNil)) ->
  (forall i : nat,
        i < Datatypes.length l ->
        EXP PatListVars (nth i (map (fst ∘ fst) l) [])
        ⊢ nth i (map snd l) (˝ VNil)) ->
  (forall i, i < length l -> forall j, j < length (nth i (map (fst ∘ fst) l) []) ->
    PAT 0 ⊢ nth j (nth i (map (fst ∘ fst) l) []) PNil) ->
   Forall (fun '(pl, g, b) => Forall (PatScoped 0) pl /\ EXP PatListVars pl ⊢ g /\ EXP PatListVars pl ⊢ b) l.
Proof.
  induction l as [|[[pl g] b] l IHl]; intros Hguard Hbody Hpats; auto.
  constructor.
  * split. 2: split.
    - specialize (Hpats 0 ltac:(slia)).
      rewrite indexed_to_forall. intros i Hi.
      setoid_rewrite map_nth with (d := ([], ˝VNil, ˝VNil)) in Hpats. cbn in Hpats.
      specialize (Hpats i ltac:(lia)).
      exact Hpats.
    - apply (Hguard 0). slia.
    - apply (Hbody 0). slia.
  * apply IHl; intros i Hi;
      (apply (Hguard (S i)) + apply (Hbody (S i)) + apply (Hpats (S i))); slia.
Qed.

Proposition clause_scope_rev l :
  Forall (fun '(pl, g, b) => Forall (PatScoped 0) pl /\ EXP PatListVars pl ⊢ g /\ EXP PatListVars pl ⊢ b) l
  ->
  (forall i : nat,
  i < Datatypes.length l ->
  EXP PatListVars (nth i (map (fst ∘ fst) l) [])
  ⊢ nth i (map (snd ∘ fst) l) (˝ VNil)) /\
  (forall i : nat,
        i < Datatypes.length l ->
        EXP PatListVars (nth i (map (fst ∘ fst) l) [])
        ⊢ nth i (map snd l) (˝ VNil)) /\
  (forall i, i < length l -> forall j, j < length (nth i (map (fst ∘ fst) l) []) ->
    PAT 0 ⊢ nth j (nth i (map (fst ∘ fst) l) []) PNil)
   .
Proof.
  intros Hall. induction Hall as [|[[pl g] b] l Hx Hl IH]; simpl; repeat split; intros i Hi;
    try lia; destruct_foralls.
  * destruct i.
    - now destruct Hx as [_ [Hg _]].
    - apply IH. lia.
  * destruct i.
    - now destruct Hx as [_ [_ Hb]].
    - apply IH. lia.
  * destruct i.
    - destruct Hx as [Hpl _].
      rewrite indexed_to_forall in Hpl.
      by apply Hpl.
    - apply IH; lia.
Qed.

(** 
  This definition states that all variables in Γ are preserved
  by the substitution.
*)
Definition subst_preserves (Γ : nat) (ξ : Substitution) : Prop :=
  forall v, v < Γ -> ξ v = inr v.

(** If Γ is preserved by a sustitution, then 1 + Γ is preserved by the shifted substitution. *)
Theorem subst_preserves_up : forall Γ ξ,
  subst_preserves Γ ξ -> subst_preserves (S Γ) (up_subst ξ).
Proof.
  intros Γ ξ Hξ. unfold subst_preserves in *. intros v Hv. unfold up_subst. destruct v; auto.
  apply Nat.succ_lt_mono in Hv. apply Hξ in Hv. unfold shift. rewrite Hv. auto.
Qed.

Global Hint Resolve subst_preserves_up : core.

(** 
This theorem is the iterated version of the previous one.

This corollary means that if for a given Γ (nat), Substitution ξ returns the input for every input that are smaller than Γ, than for (n + Γ) (nat that are n value bigger tan Γ) Substitution (upn n ξ) (ξ exept returns n value bigger numbers) will be in the same relation.*)
Corollary subst_preserves_upn : forall n Γ ξ,
  subst_preserves Γ ξ -> subst_preserves (n + Γ) (upn n ξ).
Proof.
  induction n as [|n IHn]; intros Γ ξ Hξ.
  * simpl. auto.
  * simpl. apply subst_preserves_up, IHn. auto.
Qed.

Global Hint Resolve subst_preserves_upn : core.

(** the empty set (0) is always preserved by any substitution *)
Theorem subst_preserves_empty ξ : subst_preserves 0 ξ.
Proof. intros v Hv. inversion Hv. Qed.

Global Hint Resolve subst_preserves_empty : core.

(** This theorem says that if an Exp is scoped in Γ then every substitution ξ that preserves this Γ, if e does not change when substituted with such a ξ Substitution.*)
Theorem Private_scoped_ignores_sub :
  (forall Γ e, EXP  Γ ⊢ e -> forall ξ, subst_preserves Γ ξ -> e.[ξ] = e) /\
  (forall Γ e, VAL  Γ ⊢ e -> forall ξ, subst_preserves Γ ξ -> e.[ξ]ᵥ = e) /\
  (forall Γ e, NVAL Γ ⊢ e -> forall ξ, subst_preserves Γ ξ -> e.[ξ]ₑ = e) /\
  (forall Γ p, PAT Γ ⊢ p -> forall ξ, subst_preserves Γ ξ -> p.[ξ]ₚ = p).
Proof.
  apply scoped_ind; try (intros; simpl; f_equal; now auto).
  (* Val *)
  * intros v n Hv ξ Hξ. simpl. rewrite Hξ; auto.
  * intros [v a] n Hv ξ Hξ. simpl. rewrite Hξ; auto.
  * intros l n Hl IHl ξ Hξ. simpl. erewrite map_ext_Forall with (g := id).
    - rewrite map_id. reflexivity.
    - rewrite indexed_to_forall with (def := VNil). intros i Hi. now apply IHl.
 (* This needed a rewrite afther the map fst l, type of rewrites in the scoping. The new proof is below.*)
  * intros l n Hfst IHfst Hsnd IHsnd ξ Hξ. simpl. erewrite map_ext_Forall with (g := id).
    - now rewrite map_id.
    - rewrite indexed_to_forall with (def := (VNil,VNil)). intros i Hi.
      destruct (nth i l (VNil, VNil)) as [v1 v2] eqn:Eq. unfold id.
      specialize (IHfst i Hi ξ Hξ).
      specialize (IHsnd i Hi ξ Hξ).
      simpl.
      f_equal.
      + replace VNil with (fst (VNil,VNil)) in IHfst by auto.
        rewrite map_nth, Eq in IHfst. now cbn in *.
      + replace VNil with (snd (VNil,VNil)) in IHsnd by auto.
        rewrite map_nth, Eq in IHsnd. now simpl in IHsnd.
  * intros ext id vl e n Hext IHext He IHe ξ Hξ. simpl.
    erewrite map_ext_Forall  with (g := Datatypes.id).
    - rewrite IHe, map_id. reflexivity.
      now apply subst_preserves_upn.
    - rewrite indexed_to_forall with (def := (0,0,VVal VNil)). intros i Hi.
      specialize (IHext i Hi).
      unfold Datatypes.id. destruct (nth i ext (0,0,VVal VNil)) as [[id' vl'] e'] eqn:Eq.
      simpl in *.
      specialize (IHext (upn (Datatypes.length ext + nth i (map (snd ∘ fst) ext) 0) ξ)).
      specialize (IHext (subst_preserves_upn _ _ _ Hξ)).
      replace (VVal VNil) with (snd (0,0,VVal VNil)) in IHext by auto.
      rewrite map_nth in IHext. rewrite Eq in IHext. simpl in IHext.
      replace (nth i (map (snd ∘ fst) ext) 0) with vl' in IHext.
      + rewrite IHext. auto.
      + replace 0 with ((snd ∘ fst) (0,0,VVal VNil)) by auto.
        rewrite map_nth. rewrite Eq. auto.
  (* NonVal *)
  * intros l n Hl IHl ξ Hξ. simpl. erewrite map_ext_Forall with (g := id).
    - rewrite map_id. reflexivity.
    - rewrite indexed_to_forall with (def := (VVal VNil)). intros i Hi.
      specialize (IHl i Hi). rewrite IHl.
      + unfold id. reflexivity.
      + assumption.
  * intros l n Hfst IHfst Hsnd IHsnd ξ Hξ. simpl. erewrite map_ext_Forall with (g := id).
    - rewrite map_id. reflexivity.
    - rewrite indexed_to_forall with (def := (VVal VNil,VVal VNil)). intros i Hi.
      specialize (IHfst i Hi). specialize (IHsnd i Hi).
      destruct (nth i l (VVal VNil,VVal VNil)) as [e1 e2] eqn:Eq. unfold id. simpl in *.
      f_equal.
      + specialize (IHfst ξ Hξ). replace (VVal VNil) with (fst (VVal VNil,VVal VNil)) in IHfst
        by auto. rewrite map_nth in IHfst. rewrite Eq in IHfst. simpl in IHfst. assumption.
      + specialize (IHsnd ξ Hξ). replace (VVal VNil) with (snd (VVal VNil,VVal VNil)) in IHsnd
        by auto. rewrite map_nth in IHsnd. rewrite Eq in IHsnd. simpl in IHsnd. assumption.
  * intros el n Hel IHel ξ Hξ. simpl. erewrite map_ext_Forall with (g := id).
    - rewrite map_id. reflexivity.
    - rewrite indexed_to_forall with (def := (VVal VNil)). intros i Hi. unfold id.
      specialize (IHel i Hi). rewrite IHel.
      + reflexivity.
      + assumption.
  * intros m f l n Hl IHl Hm IHm Hf IHf ξ Hξ. simpl.
    rewrite IHm, IHf; try assumption. erewrite map_ext_Forall with (g := id).
    - rewrite map_id. reflexivity.
    - rewrite indexed_to_forall with (def := (VVal VNil)). intros i Hi. unfold id.
      specialize (IHl i Hi). rewrite IHl.
      + reflexivity.
      + assumption.
  * intros f l n Hl IHl ξ Hξ. simpl. erewrite map_ext_Forall with (g := id).
    - rewrite map_id. reflexivity.
    - rewrite indexed_to_forall with (def := (VVal VNil)). intros i Hi. unfold id.
      specialize (IHl i Hi). rewrite IHl.
      + reflexivity.
      + assumption.
  * intros e l n He IHe Hl IHl ξ Hξ. simpl. erewrite map_ext_Forall with (g := id).
    - rewrite map_id. rewrite IHe.
      + reflexivity.
      + assumption.
    - rewrite indexed_to_forall with (def := (VVal VNil)). intros i Hi. unfold id.
      specialize (IHl i Hi). rewrite IHl.
      + reflexivity.
      + assumption.
  * intros e l n He IHe Hguard IHguard Hbody IHbody Hpats IHpats ξ Hξ. simpl.
    erewrite map_ext_Forall with (g := id).
    - rewrite map_id. rewrite IHe.
      + reflexivity.
      + assumption.
    - rewrite indexed_to_forall with (def := (nil,VVal VNil,VVal VNil)). intros i Hi. unfold id.
      specialize (IHguard i Hi). specialize (Hguard i Hi). specialize (IHbody i Hi).
      destruct (nth i l (nil,VVal VNil,VVal VNil)) as [[pl g] b] eqn:Eq. simpl in *.
      f_equal. f_equal.
      + specialize (IHpats i Hi).
        clear -IHpats Hξ Eq.
        setoid_rewrite map_nth with (d := ([], ˝VNil, ˝VNil)) in IHpats.
        rewrite Eq in IHpats. cbn in *. clear Eq.
        rewrite <- map_id. apply map_ext_in. intros p Hp.
        apply In_nth with (d := PNil) in Hp as [x [Hx Hnth]].
        specialize (IHpats x Hx _ Hξ). by rewrite <- Hnth.
      + specialize (IHguard (upn (PatListVars (nth i (map (fst ∘ fst) l) nil)) ξ)).
        specialize (IHguard (subst_preserves_upn _ _ _ Hξ)).
        replace (VVal VNil) with ((snd ∘ fst) (nil : list Pat, VVal VNil, VVal VNil)) in IHguard by auto.
        rewrite map_nth in IHguard. rewrite Eq in IHguard.
        replace nil with ((fst ∘ fst) (nil : list Pat, VVal VNil, VVal VNil)) in IHguard by auto.
        rewrite map_nth in IHguard. rewrite Eq in IHguard. simpl in IHguard. assumption.
      + specialize (IHbody (upn (PatListVars (nth i (map (fst ∘ fst) l) nil)) ξ)).
        specialize (IHbody (subst_preserves_upn _ _ _ Hξ)).
        replace (VVal VNil) with (snd((nil : list Pat, VVal VNil, VVal VNil))) in IHbody by auto.
        rewrite map_nth in IHbody. rewrite Eq in IHbody.
        replace nil with ((fst ∘ fst)(nil : list Pat, VVal VNil, VVal VNil)) in IHbody by auto.
        rewrite map_nth in IHbody. rewrite Eq in IHbody. simpl in IHbody. assumption.
  * intros l e n Hl IHl He IHe ξ Hξ. simpl. erewrite map_ext_Forall with (g := id).
    - rewrite map_id. rewrite IHe.
      + reflexivity.
      + apply subst_preserves_upn. assumption.
    - rewrite indexed_to_forall with (def := (0,VVal VNil)). intros i Hi. unfold id.
      specialize (IHl i Hi). specialize (Hl i Hi).
      destruct (nth i l (0,VVal VNil)) as [m x] eqn:Eq. simpl in *.
      f_equal. specialize (IHl (upn (Datatypes.length l + nth i (map fst l) 0) ξ)).
      specialize (IHl (subst_preserves_upn _ _ _ Hξ)).
      replace (VVal VNil) with (snd (0,VVal VNil)) in IHl by auto. rewrite map_nth in IHl.
      rewrite Eq in IHl. replace 0 with (fst(0,VVal VNil)) in IHl by auto. rewrite map_nth in IHl.
      rewrite Eq in IHl. simpl in IHl. assumption.
  * intros l n Hl IHl ξ Hξ. simpl. erewrite map_ext_Forall with (g := id).
    - rewrite map_id. reflexivity.
    - rewrite indexed_to_forall with (def := (VVal VNil)). intros i Hi. unfold id.
      specialize (IHl i Hi). rewrite IHl.
      + reflexivity.
      + assumption.
  * intros seg n Hval IHval Hsize IHsize ξ Hξ. destruct seg; simpl in *.
    by rewrite IHval, IHsize.
  (* Pattern *)
  * intros Γ l Hl IHl ξ Hξ. simpl. erewrite map_ext_Forall with (g := id).
    - rewrite map_id. reflexivity.
    - rewrite indexed_to_forall with (def := PNil). intros i Hi. unfold id.
      specialize (IHl i Hi). rewrite IHl.
      + reflexivity.
      + assumption.
  * intros Γ l Hfst IHfst Hsnd IHsnd ξ Hξ. simpl. erewrite map_ext_Forall with (g := id).
    - rewrite map_id. reflexivity.
    - rewrite indexed_to_forall with (def := (PNil, PNil)).
      intros i Hi. unfold id.
      specialize (IHfst i Hi _ Hξ). specialize (IHsnd i Hi _ Hξ).
      setoid_rewrite map_nth with (d := (PNil, PNil)) in IHfst.
      setoid_rewrite map_nth with (d := (PNil, PNil)) in IHsnd.
      destruct nth; simpl in *. by rewrite IHfst, IHsnd.
  * intros Γ l Hval IHval Hsize IHsize ξ Hξ. simpl. erewrite map_ext_Forall with (g := id).
    - rewrite map_id. reflexivity.
    - rewrite indexed_to_forall with (def := default_segment).
      intros i Hi. unfold id.
      specialize (IHval i Hi _ Hξ). specialize (IHsize i Hi _ Hξ).
      setoid_rewrite map_nth with (d := default_segment) in IHval.
      setoid_rewrite map_nth with (d := default_segment) in IHsize.
      destruct nth; simpl in *. by rewrite IHval, IHsize.
Qed.

(** This Corollary says that if an e Exp is is closed (has no free variables, i.e. it's scope is empty), then the application of any ξ Substitution will not change it. *)
Corollary closed_ignores_sub :
  forall e ξ,
  EXPCLOSED e -> subst ξ e = e.
Proof.
  intros. eapply Private_scoped_ignores_sub with (Γ := 0); auto.
Qed.


(** Same for values: *)
Corollary closed_ignores_sub_val :
  forall e ξ,
  VALCLOSED e -> substVal ξ e = e.
Proof.
  intros. pose proof Private_scoped_ignores_sub as [_ [Hs _]]. specialize (Hs 0 e). apply Hs.
  - assumption.
  - apply subst_preserves_empty.
Qed.

(** Same for non-values: *)
Corollary closed_ignores_sub_nonval :
  forall e ξ,
  NVALCLOSED e -> substNonVal ξ e = e.
Proof.
  intros. pose proof Private_scoped_ignores_sub as [_ [_ [Hs _]]]. specialize (Hs 0 e). apply Hs.
  - assumption.
  - apply subst_preserves_empty.
Qed.

(** Same for patterns: *)
Corollary closed_ignores_sub_pat :
  forall p ξ,
  PATCLOSED p -> substPat ξ p = p.
Proof.
  intros. pose proof Private_scoped_ignores_sub as [_ [_ [_ Hs]]]. specialize (Hs 0 p). apply Hs.
  - assumption.
  - apply subst_preserves_empty.
Qed.

Global Hint Resolve closed_ignores_sub : core.

Global Hint Resolve closed_ignores_sub_val : core.

Global Hint Resolve closed_ignores_sub_nonval : core.

Global Hint Resolve closed_ignores_sub_pat : core.

(** Substitution does not change a list of closed values. *)
Lemma map_ignores_sub_val :
  forall l ξ,
    Forall (fun x => VALCLOSED x) l ->
    map (substVal ξ) l = l.
Proof.
  induction l as [|v l IHl]; intros ξ Hall; simpl; auto. inv Hall.
  rewrite IHl. rewrite closed_ignores_sub_val. all: auto.
Qed.


(** This Theorem says that if an e Exp is scoped in Γ then it is also scoped in (S Γ), a one increment bigger value. So the scoping can be extended. *)
Theorem Private_scope_ext :
  (forall Γ e, EXP Γ ⊢ e  ->  EXP (S Γ) ⊢ e) /\
  (forall Γ e, VAL Γ ⊢ e  ->  VAL (S Γ) ⊢ e) /\
  (forall Γ e, NVAL Γ ⊢ e ->  NVAL (S Γ) ⊢ e) /\
  (forall Γ p, PAT Γ ⊢ p  ->  PAT (S Γ) ⊢ p).
Proof.
  eapply scoped_ind; try now (intros; constructor; auto).
  (* * intros. constructor. assumption. *)
  * intros ext id vl e n Hext IHext He IHe. constructor.
    - intros i Hi. specialize (IHext i Hi). rewrite Nat.add_succ_r. assumption.
    - rewrite Nat.add_succ_r. assumption.
  * intros vl e n He IHe. constructor. rewrite Nat.add_succ_r. assumption.
  * intros e l n He IHe Hguard IHguard Hbody IHbody Hpats IHpats. constructor.
    - assumption.
    - intros i Hi. rewrite Nat.add_succ_r. apply IHguard. assumption.
    - intros i Hi. rewrite Nat.add_succ_r. apply IHbody. assumption.
    - assumption.
  * intros l e1 e2 n He1 IHe1 He2 IHe2. constructor.
    - assumption.
    - rewrite Nat.add_succ_r. assumption.
  * intros l e n Hl IHl He IHe. constructor.
    - intros i Hi. rewrite Nat.add_succ_r. apply IHl. assumption.
    - rewrite Nat.add_succ_r. assumption.
  * intros e1 vl1 e2 vl2 e3 n He1 IHe1 He2 IHe2 He3 IHe3. constructor.
    - assumption.
    - rewrite Nat.add_succ_r. assumption.
    - rewrite Nat.add_succ_r. assumption.
Qed.


(** This corollary is a projection of the previous theorem for Exps *)
Corollary scope_ext : forall {e Γ},
    EXP Γ ⊢ e -> EXP S Γ ⊢ e.
Proof.
  intros.
  apply Private_scope_ext.
  auto.
Qed.

(** This corollary is a projection of the previous theorem for values *)
Corollary scope_ext_val : forall {e Γ},
    VAL Γ ⊢ e -> VAL S Γ ⊢ e.
Proof.
  intros.
  apply Private_scope_ext.
  auto.
Qed.

(** This corollary is a projection of the previous theorem for non-values *)
Corollary scope_ext_nonval : forall {e Γ},
    NVAL Γ ⊢ e -> NVAL S Γ ⊢ e.
Proof.
  intros.
  apply Private_scope_ext.
  auto.
Qed.

(** This corollary is a projection of the previous theorem for patterns *)
Corollary scope_ext_pat : forall {e Γ},
    PAT Γ ⊢ e -> PAT S Γ ⊢ e.
Proof.
  intros.
  apply Private_scope_ext.
  auto.
Qed.

(** This Corollary is the generalisation of the previous theorem.
    It says that the scope can be extended by any number. *)
Corollary Private_loosen_scope : forall Γ' Γ, Γ <= Γ' ->
  (forall e, VAL Γ ⊢ e -> VAL Γ' ⊢ e) /\
  (forall e, EXP Γ ⊢ e -> EXP Γ' ⊢ e) /\
  (forall e, NVAL Γ ⊢ e -> NVAL Γ' ⊢ e) /\
  (forall e, PAT Γ ⊢ e -> PAT Γ' ⊢ e).
Proof.
 intros Γ' Γ Hle. induction Hle as [|Γ' Hle IHle].
 * intuition.
 * split. 2: split. 3: split.
  - intros. now eapply scope_ext_val, IHle.
  - intros. now eapply scope_ext, IHle.
  - intros. now eapply scope_ext_nonval, IHle.
  - intros. now eapply scope_ext_pat, IHle.
Qed.

Corollary loosen_scope_val : forall Γ' Γ, Γ <= Γ' ->
  (forall e, VAL Γ ⊢ e -> VAL Γ' ⊢ e).
Proof.
  apply Private_loosen_scope.
Qed.

Corollary loosen_scope_exp : forall Γ' Γ, Γ <= Γ' ->
  (forall e, EXP Γ ⊢ e -> EXP Γ' ⊢ e).
Proof.
  apply Private_loosen_scope.
Qed.

Corollary loosen_scope_nonval : forall Γ' Γ, Γ <= Γ' ->
  (forall e, NVAL Γ ⊢ e -> NVAL Γ' ⊢ e).
Proof.
  apply Private_loosen_scope.
Qed.

Corollary loosen_scope_pat : forall Γ' Γ, Γ <= Γ' ->
  (forall e, PAT Γ ⊢ e -> PAT Γ' ⊢ e).
Proof.
  apply Private_loosen_scope.
Qed.

Corollary loosen_scope_red : forall Γ' Γ, Γ <= Γ' ->
  (forall r, RED Γ ⊢ r -> RED Γ' ⊢ r).
Proof.
  intros Γ' Γ Hle r Hr. inv Hr; auto.
  - constructor; eapply loosen_scope_exp; eassumption.
  - constructor; eapply loosen_scope_val; eassumption.
  - constructor. rename select (Forall _ _) into Hall. induction Hall; constructor; auto.
    eapply loosen_scope_val; eassumption.
Qed.

Ltac scope_solver_step_v1 :=
  match goal with 
  | |- EXP _ ⊢ _ => constructor; simpl; auto
  | |- VAL _ ⊢ _ => constructor; simpl; auto
  | |- RED _ ⊢ _ => constructor; simpl; auto
  | |- NVAL _ ⊢ _ => constructor; simpl; auto
  | |- PAT _ ⊢ _ => constructor; simpl; auto
  | |- forall i, i < _ -> _ => simpl; intros
  | |- Forall (fun v => VAL _ ⊢ v) _ => constructor; simpl
  | |- Forall (fun v => EXP _ ⊢ v) _ => constructor; simpl
  | |- Forall _ _ => constructor; simpl
  | |- _ /\ _ => split
  | [H : ?i < _ |- _] => inv H; simpl in *; auto; try lia
  | [H : ?i <= _ |- _] => inv H; simpl in *; auto; try lia
  | [H : EXP ?n1 ⊢ ?e |- EXP ?n2 ⊢ ?e] => try now (eapply (loosen_scope_exp n2 n1 ltac:(lia)) in H)
  | [H : VAL ?n1 ⊢ ?e |- VAL ?n2 ⊢ ?e] => try now (eapply (loosen_scope_val n2 n1 ltac:(lia)) in H)
  | [H : NVAL ?n1 ⊢ ?e |- NVAL ?n2 ⊢ ?e] => try now (eapply (loosen_scope_nonval n2 n1 ltac:(lia)) in H)
  | [H : PAT ?n1 ⊢ ?e |- PAT ?n2 ⊢ ?e] => try now (eapply (loosen_scope_pat n2 n1 ltac:(lia)) in H)
  end.
Ltac scope_solver_v1 := repeat scope_solver_step_v1; try lia.

(** This Lemma says that id maps scope Γ to Γ. *)
Lemma renscope_id Γ : RENSCOPE Γ ⊢ id ∷ Γ.
Proof.
  firstorder.
Qed.

Global Hint Resolve renscope_id : core.

(** This Lemma says that the idsubst maps Γ to Γ.*)
Lemma scope_idsubst Γ : SUBSCOPE Γ ⊢ idsubst ∷ Γ.
Proof.
  firstorder.
Qed.

Global Hint Resolve scope_idsubst : core.

(** This Lemma says that if a ξ renaming maps Γ to Γ', then the its shifing maps (S Γ) to (S Γ')*)
Lemma upren_scope : forall Γ Γ' ξ,
  RENSCOPE Γ ⊢ ξ ∷ Γ' ->
  RENSCOPE (S Γ) ⊢ upren ξ ∷ (S Γ').
Proof.
  intros Γ Γ' ξ Hξ.
  unfold renscoped in *.
  intros x Hx.
  revert ξ Γ Γ' Hξ Hx.
  induction x;
    intros ξ Γ Γ' Hξ Hx;
    simpl;
    firstorder using Nat.succ_lt_mono.
    lia.
  apply -> Nat.succ_lt_mono. apply Hξ. lia.
Qed.

(** This corollary is the generalisation of the previous lemma. *)
Corollary uprenn_scope : forall Γ'' Γ Γ' ξ,
  RENSCOPE Γ ⊢ ξ ∷ Γ' ->
  RENSCOPE (Γ'' + Γ) ⊢ uprenn Γ'' ξ ∷ (Γ'' + Γ').
Proof.
  induction Γ'' as [|Γ'' IHΓ'']; intros Γ Γ' ξ Hξ.
  * repeat rewrite Nat.add_0_l. apply Hξ.
  * repeat rewrite Nat.add_succ_l. apply upren_scope. apply IHΓ''. auto.
Qed.

Global Hint Resolve upren_scope : core.
Global Hint Resolve uprenn_scope : core.



(** This Lemma says that if an e Exp is scoped in Γ then, if a ξ renaming maps Γ to Γ', then e renamed with this ξ is scoped in Γ', and vica versa. *)
Lemma ren_preserves_scope :
    (forall e Γ, EXP Γ ⊢ e <->
     forall Γ' ξ,
       RENSCOPE Γ ⊢ ξ ∷ Γ' ->
       EXP Γ' ⊢ rename ξ e) /\

    (forall e Γ, NVAL Γ ⊢ e <->
     forall Γ' ξ,
       RENSCOPE Γ ⊢ ξ ∷ Γ' ->
       NVAL Γ' ⊢ renameNonVal ξ e) /\

    (forall e Γ, VAL Γ ⊢ e <->
     forall Γ' ξ,
       RENSCOPE Γ ⊢ ξ ∷ Γ' ->
       VAL Γ' ⊢ renameVal ξ e) /\

    (forall p Γ, PAT Γ ⊢ p <->
     forall Γ' ξ,
       RENSCOPE Γ ⊢ ξ ∷ Γ' ->
       PAT Γ' ⊢ renamePat ξ p).
Proof.
   eapply Exp_ind with
    (QV := fun l => Forall (fun e => forall Γ, VAL Γ ⊢ e <->
    forall (Γ' : nat) (ξ : Renaming),
    RENSCOPE Γ ⊢ ξ ∷ Γ' -> VAL Γ' ⊢ renameVal ξ e) l)
  (RV := fun l => forall i, i < length l -> 
    (forall Γ, VAL Γ ⊢ (nth i (map fst l) VNil) <->
      forall (Γ' : nat) (ξ : Renaming), RENSCOPE Γ ⊢ ξ ∷ Γ' -> VAL Γ' ⊢ renameVal ξ    (nth i (map fst l) VNil))
    /\ 
    (forall Γ, VAL Γ ⊢  (nth i (map snd l) VNil) <->
     forall (Γ' : nat) (ξ : Renaming), RENSCOPE Γ ⊢ ξ ∷ Γ' -> VAL Γ' ⊢ renameVal ξ  (nth i (map snd l) VNil)))
  (VV := fun l => 
	forall i, i < length l -> 
    (forall Γ, EXP Γ ⊢ (nth i (map snd l) (VVal VNil)) <->
      forall (Γ' : nat) (ξ : Renaming), RENSCOPE Γ ⊢ ξ ∷ Γ' -> EXP Γ' ⊢ rename ξ (nth i (map snd l) (VVal VNil)))
)
  (Q := fun l => forall i, i < length l -> (forall Γ, EXP Γ ⊢ (nth i l (VVal VNil)) <-> forall Γ' ξ, RENSCOPE Γ ⊢ ξ ∷ Γ' -> EXP Γ' ⊢ rename ξ (nth i l (VVal VNil))))
  (R := fun l => forall i, i < length l -> 
    (forall Γ, EXP Γ ⊢ (nth i (map fst l) (VVal VNil)) <->
      forall (Γ' : nat) (ξ : Renaming), RENSCOPE Γ ⊢ ξ ∷ Γ' -> EXP Γ' ⊢ rename ξ (nth i (map fst l) (VVal VNil)))
    /\ 
    (forall Γ, EXP Γ ⊢  (nth i (map snd l) (VVal VNil)) <->
     forall (Γ' : nat) (ξ : Renaming), RENSCOPE Γ ⊢ ξ ∷ Γ' -> EXP Γ' ⊢ rename ξ (nth i (map snd l) (VVal VNil))))
  (W := fun l => forall i, i < length l ->
    (forall j, j < length (nth i (map (fst ∘ fst) l) []) ->
       forall Γ, PAT Γ ⊢ nth j (nth i (map (fst ∘ fst) l) []) PNil <->
         forall Γ' ξ, RENSCOPE Γ ⊢ ξ ∷ Γ' -> PAT Γ' ⊢ renamePat ξ (nth j (nth i (map (fst ∘ fst) l) []) PNil))
    /\
    (forall Γ, EXP Γ ⊢ (nth i (map (snd ∘ fst) l) (VVal VNil)) <->
      forall (Γ' : nat) (ξ : Renaming), RENSCOPE Γ ⊢ ξ ∷ Γ' -> EXP Γ' ⊢ rename ξ (nth i (map (snd ∘ fst) l) (VVal VNil)))
    /\ 
    (forall Γ, EXP Γ ⊢  (nth i (map snd l) (VVal VNil)) <->
     forall (Γ' : nat) (ξ : Renaming), RENSCOPE Γ ⊢ ξ ∷ Γ' -> EXP Γ' ⊢ rename ξ (nth i (map snd l) (VVal VNil))))
  (Z := fun l =>  forall i, i < length l ->  (forall Γ, EXP Γ ⊢ (nth i (map snd l) (VVal VNil)) <->
      forall (Γ' : nat) (ξ : Renaming), RENSCOPE Γ ⊢ ξ ∷ Γ' -> EXP Γ' ⊢ rename ξ (nth i (map snd l) (VVal VNil))))
  (PQ := fun l => forall i, i < length l ->
     (forall Γ, PAT Γ ⊢ nth i l PNil <-> forall (Γ' : nat) (ξ : Renaming), RENSCOPE Γ ⊢ ξ ∷ Γ' -> PAT Γ' ⊢ renamePat ξ (nth i l PNil)))
  (PR := fun l => forall i, i < length l ->
     (forall Γ, PAT Γ ⊢ nth i (map fst l) PNil <-> forall (Γ' : nat) (ξ : Renaming), RENSCOPE Γ ⊢ ξ ∷ Γ' -> PAT Γ' ⊢ renamePat ξ (nth i (map fst l) PNil)) /\
     (forall Γ, PAT Γ ⊢ nth i (map snd l) PNil <-> forall (Γ' : nat) (ξ : Renaming), RENSCOPE Γ ⊢ ξ ∷ Γ' -> PAT Γ' ⊢ renamePat ξ (nth i (map snd l) PNil)))
  (PT := fun l => forall i, i < length l ->
     (forall Γ, PAT Γ ⊢ nth i (map seg_val l) PNil <-> forall (Γ' : nat) (ξ : Renaming), RENSCOPE Γ ⊢ ξ ∷ Γ' -> PAT Γ' ⊢ renamePat ξ (nth i (map seg_val l) PNil)) /\
     (forall Γ, VAL Γ ⊢ nth i (map seg_size l) VNil <-> forall (Γ' : nat) (ξ : Renaming), RENSCOPE Γ ⊢ ξ ∷ Γ' -> VAL Γ' ⊢ renameVal ξ (nth i (map seg_size l) VNil)))
  ; try now (intros; simpl; split; constructor; auto).
  * intros e IH Γ. simpl. split.
    - intros Hscope Γ' ξ Hξ. inversion Hscope; subst.
      specialize (IH Γ) as [IH _]. constructor. now apply IH.
    - intros Hren. constructor. specialize (IH Γ) as [_ IH]. apply IH.
      intros Γ' ξ Hξ. apply Hren in Hξ. now inversion Hξ.
  * intros e IH Γ. simpl. split.
    - intros Hscope Γ' ξ Hξ. inversion Hscope; subst.
      specialize (IH Γ) as [IH _]. constructor. now apply IH.
    - intros Hren. constructor. specialize (IH Γ) as [_ IH]. apply IH.
      intros Γ' ξ Hξ. apply Hren in Hξ. now inversion Hξ.
  * intros hd IHhd tl IHtl Γ. simpl. split.
    - intros Hscope Γ' ξ Hξ. inversion Hscope; subst. constructor.
      + specialize (IHhd Γ) as [IHhd _]. now apply IHhd.
      + specialize (IHtl Γ) as [IHtl _]. now apply IHtl.
    - intros Hren. constructor.
      + specialize (IHhd Γ) as [_ IHhd]. apply IHhd. intros Γ' ξ Hξ.
        specialize (Hren _ _ Hξ). now inversion Hren.
      + specialize (IHtl Γ) as [_ IHtl]. apply IHtl. intros Γ' ξ Hξ.
        specialize (Hren _ _ Hξ). now inversion Hren.
  * intros l IH Γ. split.
    - intros Hscope Γ' ξ Hξ. simpl. constructor. intros i Hi.
      inversion Hscope; subst.
      rewrite indexed_to_forall with (def := VNil) in IH. rewrite length_map in Hi.
      specialize (IH i Hi Γ) as [IH _].
      replace VNil with (renameVal ξ VNil) by auto. rewrite map_nth.
      apply IH; auto.
    - intros Hren. constructor. rewrite indexed_to_forall with (def := VNil) in IH.
      intros i Hi. specialize (IH i Hi Γ) as [_ IH]. apply IH. intros Γ' ξ Hξ.
      specialize (Hren _ _ Hξ). simpl in Hren.
      inversion Hren; subst. rewrite length_map in *.
      rewrite <- map_nth. auto.
  * intros l IH Γ. split.
    - intros Hscope Γ' ξ Hξ.
      inversion Hscope; subst.
      simpl. constructor.
        + intros i Hi. rewrite length_map in Hi. specialize (IH i Hi) as [IHfst _].
          specialize (IHfst Γ) as [IHfst _].
          specialize (IHfst ltac:(auto) Γ' ξ Hξ).
          rewrite map_map. rewrite <- map_nth in IHfst. simpl in IHfst. rewrite map_map in IHfst.
          (* you can prove the eqvivalence of these functions. *)
          replace ((fun x : Val * Val =>
          fst (let '(x0, y) := x in (renameVal ξ x0, renameVal ξ y)))) with
          (fun x : Val * Val => renameVal ξ (fst x)).
        ** assumption.
        ** apply functional_extensionality. intros x. destruct x. simpl. auto.
      + intros i Hi. rewrite length_map in Hi. specialize (IH i Hi) as [_ IHsnd].
        specialize (IHsnd Γ) as [IHsnd _].
        specialize (IHsnd ltac:(auto) Γ' ξ Hξ).
        rewrite map_map. rewrite <- map_nth in IHsnd. simpl in IHsnd.
        rewrite map_map in IHsnd.
        replace ((fun x : Val * Val =>
        snd (let '(x0, y) := x in (renameVal ξ x0, renameVal ξ y)))) with
        (fun x : Val * Val => renameVal ξ (snd x)).
        ** assumption.
        ** apply functional_extensionality. intros x. destruct x. simpl. auto.
    - intros Hren. constructor.
      + intros i Hi. specialize (IH i Hi) as [IHfst _]. specialize (IHfst Γ) as [_ IHfst].
        apply IHfst. intros Γ' ξ Hξ. specialize (Hren _ _ Hξ). simpl in Hren.
        inversion Hren; subst. rewrite length_map in *.
        rewrite <- map_nth. rewrite <- map_nth. simpl.
        rewrite map_nth. rewrite map_map in *. auto.
      + intros i Hi. specialize (IH i Hi) as [_ IHsnd]. specialize (IHsnd Γ) as [_ IHsnd].
        apply IHsnd. intros Γ' ξ Hξ. specialize (Hren _ _ Hξ). simpl in Hren.
        inversion Hren; subst. rewrite length_map in *.
        rewrite <- map_nth. rewrite <- map_nth. simpl.
        rewrite map_nth. rewrite map_map in *. auto.
  * intros n Γ. split.
    - intros Hscope Γ' ξ Hξ. simpl. inversion Hscope; subst. constructor. auto.
    - intros Hren. specialize (Hren Γ id). simpl in *.
      apply Hren. apply renscope_id.
  * intros n Γ. split.
    - intros Hscope Γ' ξ Hξ. simpl. destruct n as [n a]. constructor.
      apply Hξ. now inversion Hscope.
    - intros Hren. specialize (Hren Γ id). simpl in *.
      destruct n. apply Hren. apply renscope_id.

  * intros ext IHext id vl e IHe Γ. split.
    - intros Hscope Γ' ξ Hξ. simpl.
      inversion Hscope; subst.
      constructor.
      + intros i Hi. rewrite length_map. rewrite length_map in Hi.
        clear IHe. specialize (IHext i Hi).
        specialize (IHext (Datatypes.length ext + (nth i (map (snd ∘ fst) ext) 0) + Γ)) as [IHext _].
        clear Hscope. specialize (IHext ltac:(auto)).
        pose proof uprenn_scope as Hup.
        specialize (Hup (Datatypes.length ext + (nth i (map (snd ∘ fst) ext) 0)) Γ Γ' ξ Hξ).
        specialize (IHext (Datatypes.length ext + (nth i (map (snd ∘ fst) ext) 0) + Γ')
        (uprenn (Datatypes.length ext + nth i (map (snd ∘ fst) ext) 0) ξ)).
        specialize (IHext Hup). clear Hup.
        remember (fun x : nat * nat * Exp => (snd ∘ fst) x) as Fsf.
        replace 0 with (Fsf (0,0,VVal VNil)) in IHext by (subst;auto).
        replace (VVal VNil) with (snd (0,0,VVal VNil)) in IHext by auto.
        do 2 rewrite map_nth in IHext.
        do 2 rewrite map_map.
        extract_map_fun FSF.
        replace 0 with (FSF (0,0,VVal VNil)) by (subst;auto).
        rewrite map_nth.
        extract_map_fun FS.
        replace (VVal VNil) with (FS (0,0,VVal VNil)) by (subst;auto).
        rewrite map_nth. subst FS FSF Fsf. cbn in *.
        destruct (nth i ext (0, 0, ˝ VNil)) as [[i' ls] x]; now cbn in *.
      + clear IHext.
        specialize (IHe (Datatypes.length ext + vl + Γ)) as [IHe _].
        pose proof uprenn_scope as Hup.
        specialize (Hup (Datatypes.length ext + vl) Γ Γ' ξ Hξ).
        specialize (IHe ltac:(auto) (Datatypes.length ext + vl + Γ')
        (uprenn (Datatypes.length ext + vl) ξ)). specialize (IHe Hup).
        rewrite length_map. assumption.
    - clear IHext IHe. intros Hren. pose proof idrenaming_is_id as [_ [_ [Hid _]]].
      specialize (Hren Γ Datatypes.id). specialize (Hren (renscope_id Γ)).
      rewrite Hid in Hren. assumption.
  * intros n e IH Γ. split.
    - intros Hscope Γ' ξ Hξ. simpl. constructor.
      inversion Hscope; subst.
      specialize (IH (n+Γ)) as [IH _].
      apply IH; auto.
    - intros Hren. constructor. specialize (Hren Γ id). specialize (Hren (renscope_id Γ)).
      inversion Hren; subst.
      pose proof idrenaming_is_id as [Hid _].
      rewrite idrenaming_upn, Hid in *. assumption.
  * intros el IH Γ. split.
    - intros Hscope Γ' ξ Hξ. simpl. constructor. intros i Hi. rewrite length_map in Hi.
      inversion Hscope; subst.
      specialize (IH i Hi Γ) as [IH _].
      replace (VVal VNil) with (rename ξ (VVal VNil)) by auto.
      rewrite map_nth. apply IH; auto.
    - intros Hren. constructor. intros i Hi. specialize (IH i Hi Γ) as [_ IH].
      apply IH. intros Γ' ξ Hξ. specialize (Hren Γ' ξ Hξ).
      inversion Hren; subst. rewrite length_map in *.
      rewrite <- map_nth. auto.
  * intros hd IHhd tl IHtl Γ. split.
    - intros Hscope Γ' ξ Hξ. simpl.
      inversion Hscope; subst.
      constructor.
      + specialize (IHhd Γ) as [IHhd _]. now apply IHhd.
      + specialize (IHtl Γ) as [IHtl _]. now apply IHtl.
    - intros Hren. constructor.
      + specialize (IHhd Γ) as [_ IHhd]. apply IHhd. intros Γ' ξ Hξ.
        specialize (Hren Γ' ξ Hξ). now inversion Hren.
      + specialize (IHtl Γ) as [_ IHtl]. apply IHtl. intros Γ' ξ Hξ.
        specialize (Hren Γ' ξ Hξ). now inversion Hren.
  * intros l IH Γ. split.
    - intros Hscope Γ' ξ Hξ. simpl. constructor. intros i Hi. rewrite length_map in Hi.
      inversion Hscope; subst.
      replace (VVal VNil) with (rename ξ (VVal VNil)) by auto. rewrite map_nth.
      specialize (IH i Hi Γ) as [IH _]. apply IH; auto.
    - intros Hren. constructor. intros i Hi. specialize (IH i Hi Γ) as [_ IH].
      apply IH. intros Γ' ξ Hξ. specialize (Hren Γ' ξ Hξ).
      inversion Hren; subst. rewrite length_map in *.
      rewrite <- map_nth. auto.
  * intros l IH Γ. split.
    - intros Hscope Γ' ξ Hξ. simpl.
      inversion Hscope; subst.
      constructor.
      + intros i Hi. rewrite length_map in Hi. specialize (IH i Hi) as [IHfst _].
        specialize (IHfst Γ) as [IHfst _].
        specialize (IHfst ltac:(auto) Γ' ξ Hξ). rewrite <- map_nth in IHfst.
        rewrite map_map in *; simpl in *. assumption.
      + intros i Hi. rewrite length_map in Hi. specialize (IH i Hi) as [_ IHsnd].
        specialize (IHsnd Γ) as [IHsnd _].
        specialize (IHsnd ltac:(auto) Γ' ξ Hξ). rewrite <- map_nth in IHsnd.
        rewrite map_map in *; simpl in *. assumption.
    - intros Hren. constructor.
      + intros i Hi. specialize (IH i Hi) as [IHfst _]. specialize (IHfst Γ) as [_ IHfst].
        apply IHfst. intros Γ' ξ Hξ. specialize (Hren Γ' ξ Hξ).
        inversion Hren; subst. rewrite length_map in *. rewrite <- map_nth.
        rewrite map_map in *; simpl in *. auto.
      + intros i Hi. specialize (IH i Hi) as [_ IHsnd]. specialize (IHsnd Γ) as [_ IHsnd].
        apply IHsnd. intros Γ' ξ Hξ. specialize (Hren Γ' ξ Hξ).
        inversion Hren; subst. rewrite length_map in *. rewrite <- map_nth.
        rewrite map_map in *; simpl in *. auto.
  * intros m f l IHm IHf IHl Γ. split.
    - intros Hscope Γ' ξ Hξ. simpl.
      inversion Hscope; subst.
      constructor.
      + intros i Hi. rewrite length_map in Hi.
        specialize (IHl i Hi Γ) as [IHl _].
        replace (VVal VNil) with (rename ξ (VVal VNil)) by auto. rewrite map_nth.
        apply IHl; auto.
      + specialize (IHm Γ) as [IHm _]. now apply IHm.
      + specialize (IHf Γ) as [IHf _]. now apply IHf.
    - intros Hren. constructor.
      + intros i Hi. specialize (IHl i Hi Γ) as [_ IHl].
        apply IHl. intros Γ' ξ Hξ. specialize (Hren Γ' ξ Hξ).
        inversion Hren; subst. rewrite length_map in *.
        rewrite <- map_nth. auto.
      + specialize (IHm Γ) as [_ IHm]. apply IHm. intros Γ' ξ Hξ.
        specialize (Hren Γ' ξ Hξ). now inversion Hren.
      + specialize (IHf Γ) as [_ IHf]. apply IHf. intros Γ' ξ Hξ.
        specialize (Hren Γ' ξ Hξ). now inversion Hren.
  * intros f l IH Γ. split.
    - intros Hscope Γ' ξ Hξ. simpl. constructor. intros i Hi. rewrite length_map in Hi.
      inversion Hscope; subst.
      specialize (IH i Hi Γ) as [IH _].
      replace (VVal VNil) with (rename ξ (VVal VNil)) by auto. rewrite map_nth.
      apply IH; auto.
    - intros Hren. constructor. intros i Hi. specialize (IH i Hi Γ) as [_ IH].
      apply IH. intros Γ' ξ Hξ. specialize (Hren Γ' ξ Hξ).
      inversion Hren; subst. rewrite length_map in *.
      rewrite <- map_nth. auto.
  * intros e IHe l IHl Γ. split.
    - intros Hscope Γ' ξ Hξ. simpl.
      inversion Hscope; subst.
      constructor.
      + specialize (IHe Γ) as [IHe _]. now apply IHe.
      + intros i Hi. rewrite length_map in Hi.
        specialize (IHl i Hi Γ) as [IHl _].
        replace (VVal VNil) with (rename ξ (VVal VNil)) by auto. rewrite map_nth.
        apply IHl; auto.
    - intros Hren. constructor.
      + specialize (IHe Γ) as [_ IHe]. apply IHe. intros Γ' ξ Hξ.
        specialize (Hren Γ' ξ Hξ). now inversion Hren.
      + intros i Hi. specialize (IHl i Hi Γ) as [_ IHl].
        apply IHl. intros Γ' ξ Hξ. specialize (Hren Γ' ξ Hξ).
        inversion Hren; subst. rewrite length_map in *.
        rewrite <- map_nth. auto.
  * intros e IHe l IHl Γ. split.
    - intros Hscope Γ' ξ Hξ. simpl.
      inversion Hscope; subst.
      constructor.
      + specialize (IHe Γ) as [IHe _]. now apply IHe.
      + rewrite length_map. repeat rewrite map_map.
        intros i Hi.
        specialize (IHl i Hi) as [_ [HG _]].
        specialize (HG (PatListVars (nth i (map (fst ∘ fst) l) []) + Γ)) as [HG _].
        specialize (HG ltac:(auto)).
        setoid_rewrite map_nth with (d := ([], ˝VNil, ˝VNil)).
        setoid_rewrite map_nth with (d := ([], ˝VNil, ˝VNil)) in HG.
        destruct nth as [[pl guard] exp]; simpl in *.
        apply HG.
        rewrite PatListVars_rename.
        by apply uprenn_scope.
      + rewrite length_map. repeat rewrite map_map.
        intros i Hi.
        specialize (IHl i Hi) as [_ [_ HE]].
        specialize (HE (PatListVars (nth i (map (fst ∘ fst) l) []) + Γ)) as [HE _].
        specialize (HE ltac:(auto)).
        setoid_rewrite map_nth with (d := ([], ˝VNil, ˝VNil)).
        setoid_rewrite map_nth with (d := ([], ˝VNil, ˝VNil)) in HE.
        destruct nth as [[pl guard] exp]; simpl in *.
        apply HE.
        rewrite PatListVars_rename.
        by apply uprenn_scope.
      + rewrite length_map. repeat rewrite map_map.
        intros i Hi j Hj.
        specialize (IHl i Hi) as [HP _].
        pose proof (fun j Hj => proj1 (HP j Hj Γ) ltac:(auto)) as HP'. clear HP.
        setoid_rewrite map_nth with (d := ([], ˝VNil, ˝VNil)).
        setoid_rewrite map_nth with (d := ([], ˝VNil, ˝VNil)) in HP'.
        setoid_rewrite map_nth with (d := ([], ˝VNil, ˝VNil)) in Hj.
        destruct (nth i l) as [[pl guard] exp]; simpl in *.
        rewrite length_map in Hj.
        setoid_rewrite map_nth with (d := PNil).
        now apply HP'.
    - intros Hren. specialize (Hren Γ id (renscope_id Γ)).
      pose proof idrenaming_is_id as [_ [Hid _]].
      rewrite Hid in Hren. assumption.
  * intros l e1 IHe1 e2 IHe2 Γ. split.
    - intros Hscope Γ' ξ Hξ. simpl.
      inversion Hscope; subst.
      constructor.
      + specialize (IHe1 Γ) as [IHe1 _]. now apply IHe1.
      + specialize (IHe2 (l + Γ)) as [IHe2 _].
        pose proof (uprenn_scope l Γ Γ' ξ Hξ) as Hup.
        apply IHe2; auto.
    - intros Hren. specialize (Hren Γ id (renscope_id Γ)).
      inversion Hren; subst. pose proof idrenaming_is_id as [Hid _].
      rewrite idrenaming_upn, Hid in *. now constructor.
  * intros e1 IHe1 e2 IHe2 Γ. split.
    - intros Hscope Γ' ξ Hξ. simpl.
      inversion Hscope; subst.
      constructor.
      + specialize (IHe1 Γ) as [IHe1 _]. now apply IHe1.
      + specialize (IHe2 Γ) as [IHe2 _]. now apply IHe2.
    - intros Hren. constructor.
      + specialize (IHe1 Γ) as [_ IHe1]. apply IHe1. intros Γ' ξ Hξ.
        specialize (Hren Γ' ξ Hξ). now inversion Hren.
      + specialize (IHe2 Γ) as [_ IHe2]. apply IHe2. intros Γ' ξ Hξ.
        specialize (Hren Γ' ξ Hξ). now inversion Hren.
  * intros l e IHe IHl Γ. split.
    - intros Hscope Γ' ξ Hξ. simpl. constructor.
      + intros i Hi. rewrite length_map in Hi. clear IHe. specialize (IHl i Hi).
        inversion Hscope; subst.
        specialize (IHl (Datatypes.length l + nth i (map fst l) 0 + Γ)) as [IHl _].
        specialize (IHl ltac:(auto)). clear Hscope Hi.
        pose proof uprenn_scope as Hup.
        specialize (Hup (Datatypes.length l + nth i (map fst l) 0) Γ Γ' ξ Hξ).
        clear Hξ. specialize (IHl (Datatypes.length l + nth i (map fst l) 0 + Γ')
        (uprenn (Datatypes.length l + nth i (map fst l) 0) ξ)). specialize (IHl Hup).
        clear Hup. replace 0 with (fst (0,VVal VNil)) in IHl by auto.
        replace (VVal VNil) with (snd (0, VVal VNil)) in IHl by auto.
        do 2 rewrite map_nth in IHl. simpl in *. rewrite length_map.
        do 2 rewrite map_map.
        remember (fun x : nat * Exp =>
          fst
            (let
             '(n, x0) := x in
              (n, rename (uprenn (Datatypes.length l + n) ξ) x0))) as FF.
        remember (fun x : nat * Exp =>
        snd
          (let
           '(n, x0) := x in
            (n, rename (uprenn (Datatypes.length l + n) ξ) x0))) as FS.
        replace 0 with (FF (0, VVal VNil)) by (subst;auto).
        replace (VVal VNil) with (FS (0, VVal VNil)) by (subst;auto).
        do 2 rewrite map_nth. replace (FF (nth i l (0, FS (0, VVal VNil))))
        with (fst (nth i l (0, VVal VNil))).
        ** replace (FS (nth i l (0, VVal VNil))) with
           (rename (uprenn (Datatypes.length l + fst (nth i l (0, VVal VNil))) ξ)
           (snd (nth i l (0, VVal VNil)))).
           -- assumption.
           -- clear IHl. subst. simpl. destruct (nth i l (0, VVal VNil)).
              simpl. reflexivity.
        ** clear IHl. subst. simpl. destruct (nth i l (0, VVal VNil)).
           simpl. reflexivity.
      + inversion Hscope; subst.
        rewrite length_map. clear IHl.
        specialize (IHe ((Datatypes.length l) + Γ)) as [IHe _].
        specialize (IHe ltac:(auto)). pose proof uprenn_scope as Hup.
        specialize (Hup (Datatypes.length l) Γ Γ' ξ Hξ).
        specialize (IHe (Datatypes.length l + Γ') (uprenn (Datatypes.length l) ξ)).
        specialize (IHe Hup). clear Hup. assumption.
    - intros Hren. specialize (Hren Γ id (renscope_id Γ)).
      pose proof idrenaming_is_id as [_ [Hid _]]. rewrite Hid in Hren. assumption.
  * intros e1 IHe1 vl1 e2 IHe2 vl2 e3 IHe3 Γ. split.
    - intros Hscope Γ' ξ Hξ. simpl.
      inversion Hscope; subst.
      constructor.
      + specialize (IHe1 Γ) as [IHe1 _]. now apply IHe1.
      + specialize (IHe2 (vl1 + Γ)) as [IHe2 _].
        pose proof (uprenn_scope vl1 Γ Γ' ξ Hξ) as Hup.
        apply IHe2; auto.
      + specialize (IHe3 (vl2 + Γ)) as [IHe3 _].
        pose proof (uprenn_scope vl2 Γ Γ' ξ Hξ) as Hup.
        apply IHe3; auto.
    - intros Hren. specialize (Hren Γ id (renscope_id Γ)).
      inversion Hren; subst. pose proof idrenaming_is_id as [Hid _].
      rewrite idrenaming_upn, Hid in *. now constructor.

  * intros l IH Γ. split.
    - intros Hscope Γ' ξ Hξ. simpl. constructor. intros i Hi. rewrite length_map in Hi.
      inversion Hscope; subst.
      specialize (IH i Hi Γ) as [IH _].
      replace (VVal VNil) with (rename ξ (VVal VNil)) by auto.
      rewrite map_nth. apply IH; auto.
    - intros Hren. constructor. intros i Hi. specialize (IH i Hi Γ) as [_ IH].
      apply IH. intros Γ' ξ Hξ. specialize (Hren Γ' ξ Hξ).
      inversion Hren; subst. rewrite length_map in *.
      rewrite <- map_nth. auto.
  * intros seg IHval IHsize Γ. split.
    - intros Hscope Γ' ξ Hξ. destruct seg; simpl in *. inversion Hscope; subst. constructor.
      + specialize (IHval Γ) as [IHval _]. now apply IHval.
      + specialize (IHsize Γ) as [IHsize _]. now apply IHsize.
    - intros Hren. destruct seg; simpl in *. constructor.
      + specialize (IHval Γ) as [_ IHval]. apply IHval. intros Γ' ξ Hξ.
        specialize (Hren Γ' ξ Hξ). now inversion Hren.
      + specialize (IHsize Γ) as [_ IHsize]. apply IHsize. intros Γ' ξ Hξ.
        specialize (Hren Γ' ξ Hξ). now inversion Hren.
  * intros hd IHhd tl IHtl Γ. split.
    - intros Hscope Γ' ξ Hξ. simpl. inversion Hscope; subst. constructor.
      + specialize (IHhd Γ) as [IHhd _]. now apply IHhd.
      + specialize (IHtl Γ) as [IHtl _]. now apply IHtl.
    - intros Hren. constructor.
      + specialize (IHhd Γ) as [_ IHhd]. apply IHhd. intros Γ' ξ Hξ.
        specialize (Hren Γ' ξ Hξ). now inversion Hren.
      + specialize (IHtl Γ) as [_ IHtl]. apply IHtl. intros Γ' ξ Hξ.
        specialize (Hren Γ' ξ Hξ). now inversion Hren.
  * intros l IH Γ. split.
    - intros Hscope Γ' ξ Hξ. simpl. constructor. intros i Hi. rewrite length_map in Hi.
      inversion Hscope; subst.
      specialize (IH i Hi Γ) as [IH _].
      replace PNil with (renamePat ξ PNil) by auto.
      rewrite map_nth. apply IH; auto.
    - intros Hren. constructor. intros i Hi. specialize (IH i Hi Γ) as [_ IH].
      apply IH. intros Γ' ξ Hξ. specialize (Hren Γ' ξ Hξ).
      inversion Hren; subst. rewrite length_map in *.
      rewrite <- map_nth. auto.
  * intros l IH Γ. split.
    - intros Hscope Γ' ξ Hξ.
      inversion Hscope; subst.
      simpl. constructor; rewrite length_map.
      + intros i Hi. specialize (IH i Hi) as [IHfst _].
        specialize (IHfst Γ) as [IHfst _]. specialize (IHfst ltac:(auto) Γ' ξ Hξ).
        rewrite map_map. simpl.
        rewrite map_nth with (d := (PNil, PNil)).
        by rewrite map_nth with (d := (PNil, PNil)) in IHfst.
      + intros i Hi. specialize (IH i Hi) as [_ IHsnd].
        specialize (IHsnd Γ) as [IHsnd _]. specialize (IHsnd ltac:(auto) Γ' ξ Hξ).
        rewrite map_map. simpl.
        rewrite map_nth with (d := (PNil, PNil)).
        by rewrite map_nth with (d := (PNil, PNil)) in IHsnd.
    - intros Hren. specialize (Hren Γ id (renscope_id _)).
      by rewrite (proj2 (proj2 (proj2 (idrenaming_is_id)))) in Hren.
  * intros l IH Γ. split.
    - intros Hscope Γ' ξ Hξ.
      inversion Hscope; subst.
      simpl. constructor; rewrite length_map.
      + intros i Hi. specialize (IH i Hi) as [IHval _].
        specialize (IHval Γ) as [IHval _]. specialize (IHval ltac:(auto) Γ' ξ Hξ).
        rewrite map_map. simpl.
        rewrite map_nth with (d := default_segment).
        rewrite map_nth with (d := default_segment) in IHval.
        simpl. by case_match.
      + intros i Hi. specialize (IH i Hi) as [_ IHsize].
        specialize (IHsize Γ) as [IHsize _]. specialize (IHsize ltac:(auto) Γ' ξ Hξ).
        rewrite map_map. simpl.
        rewrite map_nth with (d := default_segment).
        rewrite map_nth with (d := default_segment) in IHsize.
        simpl. by case_match.
    - intros Hren. specialize (Hren Γ id (renscope_id _)).
      by rewrite (proj2 (proj2 (proj2 (idrenaming_is_id)))) in Hren.
  * intros i Hi. inversion Hi.
  * intros e IHe el IHel i Hi Γ. split.
    - intros Hscope Γ' ξ Hξ. destruct i as [|i].
      + simpl in *. specialize (IHe Γ) as [IHe _]. now apply IHe.
      + simpl in *. specialize (IHel i ltac:(slia) Γ) as [IHel _]. now apply IHel.
    - intros Hren. specialize (Hren Γ id (renscope_id Γ)).
      pose proof idrenaming_is_id as [Hid _]. now rewrite Hid in Hren.
  * constructor.
  * intros v IHv vl IHvl. by constructor.
  * intros e1 IHe1 e2 IHe2 el IHel i Hi. split.
    - intros Γ. simpl in Hi. destruct i as [|i].
      + simpl. specialize (IHe1 Γ). assumption.
      + simpl. specialize (IHel i ltac:(slia)) as [IHel _].
        specialize (IHel Γ). assumption.
    - intros Γ. simpl in Hi. destruct i as [|i].
      + simpl. specialize (IHe2 Γ). assumption.
      + simpl. specialize (IHel i ltac:(slia)) as [_ IHel].
        specialize (IHel Γ). assumption.
  * intros v1 IHv1 v2 IHv2 vl IHvl i Hi. split.
    - intros Γ. simpl in Hi. destruct i as [|i].
      + simpl. specialize (IHv1 Γ). assumption.
      + simpl. specialize (IHvl i ltac:(slia)) as [IHvl _].
        specialize (IHvl Γ). assumption.
    - intros Γ. simpl in Hi. destruct i as [|i].
      + simpl. specialize (IHv2 Γ). assumption.
      + simpl. specialize (IHvl i ltac:(slia)) as [_ IHvl].
        specialize (IHvl Γ). assumption.
  * intros i Hi. inversion Hi.
  * intros n m e IHe el IHel i Hi Γ. split.
    - intros Hscope Γ' ξ Hξ. simpl in Hi. destruct i as [|i].
      + simpl. simpl in Hscope. eapply IHe; eassumption.
      + simpl. specialize (IHel i ltac:(slia) Γ) as [IHel _]. by apply IHel.
    - intros Hren. simpl in Hi. destruct i as [|i].
      + simpl. specialize (IHe Γ). by apply IHe.
      + simpl. specialize (IHel i ltac:(slia) Γ) as [_ IHel]. by apply IHel.
  * intros pl IHpl e1 IHe1 e2 IHe2 lv IHlv i Hi. destruct i as [|i].
    - simpl. split.
      + exact IHpl.
      + split; assumption.
    - simpl in *. apply IHlv. lia.
  * intros i Hi. inversion Hi.
  * intros n e IHe el IHel i Hi. destruct i as [|i].
    - simpl. apply IHe.
    - simpl in *. apply IHel. lia.
  * intros i Hi. inversion Hi.
  * intros p IHp pl IHpl i Hi. destruct i as [|i].
    - simpl. apply IHp.
    - simpl in *. apply IHpl. lia.
  * intros p1 IHp1 p2 IHp2 pl IHpl i Hi. destruct i as [|i].
    - simpl. split; assumption.
    - simpl in *. apply IHpl. lia.
  * intros seg IHval IHsize l IHl i Hi. destruct i as [|i].
    - simpl. split; assumption.
    - simpl in *. apply IHl. lia.
Qed.

(** This corollary is the projection of the previous one for expressions. *)
Corollary ren_preserves_scope_exp : forall Γ e,
    (EXP Γ ⊢ e <->
     forall Γ' ξ,
       RENSCOPE Γ ⊢ ξ ∷ Γ' ->
       EXP Γ' ⊢ rename ξ e).
Proof.
  intros.
  apply ren_preserves_scope.
Qed.

(** This corollary is the projection of the previous one for values. *)
Corollary ren_preserves_scope_val : forall Γ e,
    (VAL Γ ⊢ e <->
     forall Γ' ξ,
       RENSCOPE Γ ⊢ ξ ∷ Γ' ->
       VAL Γ' ⊢ renameVal ξ e).
Proof.
  intros.
  apply ren_preserves_scope.
Qed.

(** This corollary is the projection of the previous one for non-values. *)
Corollary ren_preserves_scope_nval : forall Γ e,
    (NVAL Γ ⊢ e <->
     forall Γ' ξ,
       RENSCOPE Γ ⊢ ξ ∷ Γ' ->
       NVAL Γ' ⊢ renameNonVal ξ e).
Proof.
  intros.
  apply ren_preserves_scope.
Qed.


(** This corollary is the projection of the previous one for patterns. *)
Corollary ren_preserves_scope_pat : forall Γ p,
    (PAT Γ ⊢ p <->
     forall Γ' ξ,
       RENSCOPE Γ ⊢ ξ ∷ Γ' ->
       PAT Γ' ⊢ renamePat ξ p).
Proof.
  intros.
  apply ren_preserves_scope.
Qed.

(**********************
  TODO: continue commenting from here
**********************)

Lemma up_val : forall Γ v (ξ : Substitution),
  match ξ v with
  | inl exp => VAL Γ ⊢ exp
  | inr num => num < Γ
  end ->
  match up_subst ξ (S v) with
  | inl exp => VAL S Γ ⊢ exp
  | inr num => num < S Γ
  end.
Proof.
  intros Γ v ξ Hv. unfold up_subst.
  destruct (ξ v) as [e | n] eqn:Hξv.
  * unfold shift. rewrite Hξv. apply -> ren_preserves_scope_val; eauto.
    intros x Hx. lia.
  * unfold shift. rewrite Hξv. lia.
Qed.

Lemma up_scope : forall Γ Γ' ξ,
  SUBSCOPE Γ ⊢ ξ ∷ Γ' ->
  SUBSCOPE (S Γ) ⊢ up_subst ξ ∷ (S Γ').
Proof.
  intros Γ Γ' ξ Hξ.
  unfold subscoped in *.
  intros x Hx.
  destruct x as [|x].
  * simpl. lia.
  * simpl. unfold shift. specialize (Hξ x ltac:(lia)).
    destruct (ξ x) as [v | n]; simpl.
    - eapply ren_preserves_scope_val with (Γ := Γ'); eauto. intros y Hy. lia.
    - lia.
Qed.

Global Hint Resolve up_scope : core.

Lemma upn_scope : forall n Γ Γ' ξ,
  SUBSCOPE Γ ⊢ ξ ∷ Γ' ->
  SUBSCOPE (n + Γ) ⊢ upn n ξ ∷ (n + Γ').
Proof.
  induction n as [|n IHn]; intros Γ Γ' ξ Hξ.
  * repeat rewrite Nat.add_0_l. apply Hξ.
  * repeat rewrite Nat.add_succ_l. apply up_scope. apply IHn. auto.
Qed.

Global Hint Resolve upn_scope : core.

Lemma cons_scope : forall v Γ Γ' ξ,
    VAL Γ' ⊢ v ->
    SUBSCOPE Γ ⊢ ξ ∷ Γ' ->
    SUBSCOPE (S Γ) ⊢ v.:ξ ∷ Γ'.
Proof.
  intros v Γ Γ' ξ Hv Hξ.
  unfold subscoped in *.
  intros x Hx. destruct x.
  * simpl. auto.
  * simpl. apply Hξ. lia.
Qed.


Lemma consn_scope : forall (vals : list Val) Γ Γ' (ξ : Substitution),
    Forall (fun v => VAL Γ' ⊢ v) vals ->
    SUBSCOPE Γ ⊢ ξ ∷ Γ' ->
    SUBSCOPE length vals + Γ ⊢ fold_right (fun v acc => v .: acc) ξ vals ∷ Γ'.
Proof.
  induction vals as [|v vals IHvals]; intros Γ Γ' ξ Hall Hξ.
  * simpl. auto.
  * simpl. inversion Hall. apply cons_scope; auto.
Qed.

Corollary closed_ignores_ren_val v ρ:
  VALCLOSED v ->
  renameVal ρ v = v.
Proof.
  intros. rewrite (proj1 (proj2 (proj2 renaming_is_subst))).
  now apply closed_ignores_sub_val.
Qed.

Global Hint Resolve cons_scope : core.
Global Hint Resolve consn_scope : core.

Lemma subst_preserves_scope :
    (forall e Γ, EXP Γ ⊢ e <->
     forall Γ' ξ,
       SUBSCOPE Γ ⊢ ξ ∷ Γ' ->
       EXP Γ' ⊢ e.[ξ]) /\
       
     (forall e Γ, NVAL Γ ⊢ e <->
     forall Γ' ξ,
       SUBSCOPE Γ ⊢ ξ ∷ Γ' ->
       NVAL Γ' ⊢ e.[ξ]ₑ) /\
       
    (forall e Γ, VAL Γ ⊢ e <->
     forall Γ' ξ,
       SUBSCOPE Γ ⊢ ξ ∷ Γ' ->
       VAL Γ' ⊢ e.[ξ]ᵥ) /\

    (forall p Γ, PAT Γ ⊢ p <->
     forall Γ' ξ,
       SUBSCOPE Γ ⊢ ξ ∷ Γ' ->
       PAT Γ' ⊢ p.[ξ]ₚ).
Proof.
  eapply Exp_ind with
  (QV := fun l => forall i, i < length l -> (forall Γ, VAL Γ ⊢ (nth i l VNil) <-> forall Γ' ξ, SUBSCOPE Γ ⊢ ξ ∷ Γ' -> VAL Γ' ⊢ (nth i l VNil) .[ξ]ᵥ))
  (RV := fun l => forall i, i < length l -> (forall Γ, VAL Γ ⊢ (nth i (map fst l) VNil) <-> forall Γ' ξ, SUBSCOPE Γ ⊢ ξ ∷ Γ' -> VAL Γ' ⊢ (nth i (map fst l) VNil) .[ξ]ᵥ) /\
					  (forall Γ, VAL Γ ⊢ (nth i (map snd l) VNil) <-> forall Γ' ξ, SUBSCOPE Γ ⊢ ξ ∷ Γ' -> VAL Γ' ⊢ (nth i (map snd l) VNil) .[ξ]ᵥ))
  (VV := fun l =>  forall i, i < length l ->  (forall Γ, EXP Γ ⊢ (nth i (map snd l) (VVal VNil)) <-> forall Γ' ξ, SUBSCOPE Γ ⊢ ξ ∷ Γ' -> EXP Γ' ⊢ (nth i (map snd l) (VVal VNil)).[ξ]))
  (Q := fun l => forall i, i < length l -> (forall Γ, EXP Γ ⊢ (nth i l (VVal VNil)) <-> forall Γ' ξ, SUBSCOPE Γ ⊢ ξ ∷ Γ' -> EXP Γ' ⊢ (nth i l (VVal VNil)).[ξ]))
  (R := fun l => forall i, i < length l -> (forall Γ, EXP Γ ⊢ (nth i (map fst l) (VVal VNil)) <-> forall Γ' ξ, SUBSCOPE Γ ⊢ ξ ∷ Γ' -> EXP Γ' ⊢ (nth i (map fst l) (VVal VNil)) .[ξ]) /\
					 (forall Γ, EXP Γ ⊢ (nth i (map snd l) (VVal VNil)) <-> forall Γ' ξ, SUBSCOPE Γ ⊢ ξ ∷ Γ' -> EXP Γ' ⊢ (nth i (map snd l) (VVal VNil)) .[ξ]))
  (W := fun l => forall i, i < length l ->
    (forall j, j < length (nth i (map (fst ∘ fst) l) []) ->
       forall Γ, PAT Γ ⊢ nth j (nth i (map (fst ∘ fst) l) []) PNil <->
         forall Γ' ξ, SUBSCOPE Γ ⊢ ξ ∷ Γ' -> PAT Γ' ⊢ (nth j (nth i (map (fst ∘ fst) l) []) PNil).[ξ]ₚ)
    /\
    (forall Γ, EXP Γ ⊢ (nth i (map (snd ∘ fst) l) (VVal VNil)) <-> forall Γ' ξ, SUBSCOPE Γ ⊢ ξ ∷ Γ' -> EXP Γ' ⊢ (nth i (map (snd ∘ fst) l) (VVal VNil)) .[ξ]) /\
					 (forall Γ, EXP Γ ⊢ (nth i (map snd l) (VVal VNil)) <-> forall Γ' ξ, SUBSCOPE Γ ⊢ ξ ∷ Γ' -> EXP Γ' ⊢ (nth i (map snd l) (VVal VNil)) .[ξ]))
  (Z := fun l =>  forall i, i < length l ->  (forall Γ, EXP Γ ⊢ (nth i (map snd l) (VVal VNil)) <-> forall Γ' ξ, SUBSCOPE Γ ⊢ ξ ∷ Γ' -> EXP Γ' ⊢ (nth i (map snd l) (VVal VNil)).[ξ]))
  (PQ := fun l => forall i, i < length l -> (forall Γ, PAT Γ ⊢ (nth i l PNil) <-> forall Γ' ξ, SUBSCOPE Γ ⊢ ξ ∷ Γ' -> PAT Γ' ⊢ (nth i l PNil).[ξ]ₚ))
  (PR := fun l => forall i, i < length l -> (forall Γ, PAT Γ ⊢ (nth i (map fst l) PNil) <-> forall Γ' ξ, SUBSCOPE Γ ⊢ ξ ∷ Γ' -> PAT Γ' ⊢ (nth i (map fst l) PNil).[ξ]ₚ) /\
                                             (forall Γ, PAT Γ ⊢ (nth i (map snd l) PNil) <-> forall Γ' ξ, SUBSCOPE Γ ⊢ ξ ∷ Γ' -> PAT Γ' ⊢ (nth i (map snd l) PNil).[ξ]ₚ))
  (PT := fun l => forall i, i < length l -> (forall Γ, PAT Γ ⊢ (nth i (map seg_val l) PNil) <-> forall Γ' ξ, SUBSCOPE Γ ⊢ ξ ∷ Γ' -> PAT Γ' ⊢ (nth i (map seg_val l) PNil).[ξ]ₚ) /\
                                             (forall Γ, VAL Γ ⊢ (nth i (map seg_size l) VNil) <-> forall Γ' ξ, SUBSCOPE Γ ⊢ ξ ∷ Γ' -> VAL Γ' ⊢ (nth i (map seg_size l) VNil).[ξ]ᵥ))
  .
  * intros e IH Γ. split.
    - intros Hscope Γ' ξ Hξ. inversion Hscope; subst.
      specialize (IH Γ) as [IH _]. simpl. constructor. now apply IH.
    - intros Hsubst. specialize (IH Γ) as [_ IH]. constructor. apply IH. intros Γ' ξ Hξ.
      specialize (Hsubst _ _ Hξ). simpl in Hsubst. now inversion Hsubst.
  * intros e IH Γ. split.
    - intros Hscope Γ' ξ Hξ. inversion Hscope; subst.
      specialize (IH Γ) as [IH _]. simpl. constructor. now apply IH.
    - intros Hsubst. constructor. specialize (IH Γ) as [_ IH]. apply IH. intros Γ' ξ Hξ.
      specialize (Hsubst Γ' ξ Hξ). now inversion Hsubst.
  * intros. split.
    - intros. simpl. constructor.
    - intros. constructor.
  * intros. split.
    - intros. simpl. constructor.
    - intros. constructor.
  * intros. split.
    - intros. simpl. constructor.
    - intros. constructor.
  * intros hd IHhd tl IHtl Γ. split.
    - intros Hscope Γ' ξ Hξ. simpl.
      inversion Hscope; subst.
      constructor.
      + specialize (IHhd Γ) as [IHhd _]. now apply IHhd.
      + specialize (IHtl Γ) as [IHtl _]. now apply IHtl.
    - intros Hsubst. constructor.
      + specialize (IHhd Γ) as [_ IHhd]. apply IHhd. intros Γ' ξ Hξ.
        specialize (Hsubst Γ' ξ Hξ). now inversion Hsubst.
      + specialize (IHtl Γ) as [_ IHtl]. apply IHtl. intros Γ' ξ Hξ.
        specialize (Hsubst Γ' ξ Hξ). now inversion Hsubst.
  * intros l IH Γ. split.
    - intros Hscope Γ' ξ Hξ. simpl. constructor. intros i Hi. rewrite length_map in Hi.
      inversion Hscope; subst.
      specialize (IH i Hi Γ) as [IH _].
      replace VNil with (VNil.[ξ]ᵥ) by auto.
      rewrite map_nth. apply IH; auto.
    - clear IH. intros Hsubst. specialize (Hsubst Γ idsubst (scope_idsubst _)).
      pose proof idsubst_is_id as [_ [_ [Hid _]]]. rewrite Hid in Hsubst. assumption.
  * intros l IH Γ. split.
    - intros Hscope Γ' ξ Hξ. simpl.
      inversion Hscope; subst.
      constructor.
      + intros i Hi. rewrite length_map in Hi. specialize (IH i Hi) as [IHfst _].
        specialize (IHfst Γ) as [IHfst _].
        specialize (IHfst ltac:(auto) Γ' ξ Hξ).
        rewrite map_map. simpl. rewrite map_nth with (d := (VNil, VNil)). simpl.
        rewrite <- (map_nth fst l (VNil,VNil)).
        assumption.
      + intros i Hi. rewrite length_map in Hi. specialize (IH i Hi) as [_ IHsnd].
        specialize (IHsnd Γ) as [IHsnd _].
        specialize (IHsnd ltac:(auto) Γ' ξ Hξ).
        rewrite map_map. simpl. rewrite map_nth with (d := (VNil, VNil)). simpl.
        rewrite <- (map_nth snd l (VNil,VNil)).
        assumption.
    - clear IH. intros Hsubst. specialize (Hsubst Γ idsubst (scope_idsubst _)).
      pose proof idsubst_is_id as [_ [_ [Hid _]]]. rewrite Hid in Hsubst. assumption.
  * intros n Γ. split.
    (*- intros. simpl. inversion H. subst. constructor. auto.*)
    - intros Hscope Γ' ξ Hξ. simpl. unfold subscoped in Hξ.
      inversion Hscope; subst.
      specialize (Hξ n ltac:(auto)). destruct (ξ n).
      + assumption.
      + constructor. assumption.
    - intros Hsubst. specialize (Hsubst Γ idsubst (scope_idsubst _)).
      pose proof idsubst_is_id as [_ [_ [Hid _]]]. rewrite Hid in Hsubst. assumption.
  * intros n Γ. split.
    - intros Hscope Γ' ξ Hξ. destruct n as [n a]. simpl. unfold subscoped in Hξ.
      inversion Hscope; subst.
      specialize (Hξ n ltac:(auto)). destruct (ξ n).
      + assumption.
      + constructor. assumption.
    - intros Hsubst. specialize (Hsubst Γ idsubst (scope_idsubst _)).
      pose proof idsubst_is_id as [_ [_ [Hid _]]]. rewrite Hid in Hsubst. assumption.
  * intros ext IHext id vl e IHe Γ. split.
    - intros Hscope Γ' ξ Hξ. simpl.
      inversion Hscope; subst.
      constructor.
      + do 2 rewrite map_map. intros i Hi. rewrite length_map in Hi.
        specialize (IHext i Hi (Datatypes.length ext + nth i (map (snd ∘ fst) ext) 0 + Γ))
          as [IHext _].
        specialize (IHext ltac:(auto) (Datatypes.length ext + nth i (map (snd ∘ fst)
        ext) 0 + Γ')). pose proof upn_scope as Hup. specialize (Hup (Datatypes.length ext +
        nth i (map (snd ∘ fst) ext) 0) Γ Γ' ξ Hξ). specialize (IHext (upn
        (Datatypes.length ext + nth i (map (snd ∘ fst) ext) 0) ξ) Hup).
        clear IHe Hscope Hξ Hi Hup. rewrite length_map.
        remember (fun x : nat * nat * Exp => (snd ∘ fst) x) as Fsf.
        replace 0 with (Fsf (0,0,VVal VNil)) in IHext by (subst;auto). rewrite map_nth in IHext.
        replace (VVal VNil) with (snd (0,0,VVal VNil))in IHext by auto. rewrite map_nth in IHext.
        simpl in *. remember (fun x : nat * nat * Exp =>
        Fsf
          (let
           '(y, x0) := x in
            let
            '(i0, ls) := y in
             (i0, ls, x0.[upn (Datatypes.length ext + ls) ξ]))) as FSF.
        replace 0 with (FSF (0,0,VVal VNil)) by (subst;auto). rewrite map_nth.
        remember (fun x : nat * nat * Exp => snd (let '(i0, ls, x0) := x in
        (i0, ls, x0.[upn (Datatypes.length ext + ls) ξ]))) as FS.
        replace (VVal VNil) with (FS (0,0,VVal VNil)) by (subst;auto).
        rewrite map_nth. replace (FSF (nth i ext (0, 0, FS (0, 0, VVal VNil)))) with
        (Fsf (nth i ext (0, 0, VVal VNil))).
        ** replace (FS (nth i ext (0, 0, VVal VNil))) with 
           ((snd (nth i ext (0, 0, VVal VNil))).[upn (Datatypes.length ext +
           Fsf (nth i ext (0, 0, VVal VNil))) ξ]).
           -- assumption.
           -- clear IHext. subst. destruct (nth i ext (0, 0, VVal VNil)) as [[i' ls] x].
              simpl. reflexivity.
        ** clear IHext. subst. simpl. destruct (nth i ext (0, 0, VVal VNil)) as [[i' ls] x].
           simpl. reflexivity.
      + rewrite length_map. clear IHext.
        specialize (IHe (Datatypes.length ext + vl + Γ)) as [IHe _]. specialize (IHe ltac:(auto)).
        pose proof upn_scope as Hup. specialize (Hup (Datatypes.length ext + vl) Γ Γ' ξ Hξ).
        specialize (IHe (Datatypes.length ext + vl + Γ') (upn (Datatypes.length ext + vl) ξ)).
        specialize (IHe Hup). assumption.
    - clear IHext IHe. intros Hsubst. specialize (Hsubst Γ idsubst (scope_idsubst _)).
      pose proof idsubst_is_id as [_ [_ [Hid _]]]. rewrite Hid in Hsubst. assumption.
  * intros. split.
    - intros. simpl. constructor.
    - intros. constructor.
  * intros n e IH Γ. split.
    - intros Hscope Γ' ξ Hξ. simpl. constructor.
      inversion Hscope; subst.
      specialize (IH (n + Γ)) as [IH _]. specialize (IH ltac:(auto) (n + Γ') (upn n ξ)).
      pose proof upn_scope as Hup. specialize (Hup n Γ Γ' ξ Hξ). specialize (IH Hup).
      assumption.
    - clear. intros Hsubst. specialize (Hsubst Γ idsubst (scope_idsubst _)).
      pose proof idsubst_is_id as [_ [Hid _]]. rewrite Hid in Hsubst. assumption.
  * intros el IH Γ. split.
    - intros Hscope Γ' ξ Hξ. simpl. constructor. intros i Hi. rewrite length_map in Hi.
      inversion Hscope; subst.
      specialize (IH i Hi Γ) as [IH _].
      replace (VVal VNil) with ((VVal VNil).[ξ]) by auto. rewrite map_nth.
      apply IH; auto.
    - clear. intros Hsubst. specialize (Hsubst Γ idsubst (scope_idsubst _)).
      pose proof idsubst_is_id as [_ [Hid _]]. rewrite Hid in Hsubst. assumption.
  * intros hd IHhd tl IHtl Γ. split.
    - intros Hscope Γ' ξ Hξ. simpl.
      inversion Hscope; subst.
      constructor.
      + specialize (IHhd Γ) as [IHhd _]. now apply IHhd.
      + specialize (IHtl Γ) as [IHtl _]. now apply IHtl.
    - clear. intros Hsubst. specialize (Hsubst Γ idsubst (scope_idsubst _)).
      pose proof idsubst_is_id as [_ [Hid _]]. rewrite Hid in Hsubst. assumption.
  * intros l IH Γ. split.
    - intros Hscope Γ' ξ Hξ. simpl. constructor. intros i Hi. rewrite length_map in Hi.
      inversion Hscope; subst.
      specialize (IH i Hi Γ) as [IH _].
      replace (VVal VNil) with ((VVal VNil).[ξ]) by auto. rewrite map_nth.
      apply IH; auto.
    - clear. intros Hsubst. specialize (Hsubst Γ idsubst (scope_idsubst _)).
      pose proof idsubst_is_id as [_ [Hid _]]. rewrite Hid in Hsubst. assumption.
  * intros l IH Γ. split.
    - intros Hscope Γ' ξ Hξ. simpl.
      inversion Hscope; subst.
      constructor.
      + intros i Hi. rewrite length_map in Hi. specialize (IH i Hi) as [IHfst _].
        specialize (IHfst Γ) as [IHfst _].
        specialize (IHfst ltac:(auto) Γ' ξ Hξ).
        rewrite map_map. simpl. rewrite map_nth with (d := (VVal VNil, VVal VNil)). simpl.
        rewrite <- (map_nth fst l (VVal VNil, VVal VNil)).
        assumption.
      + intros i Hi. rewrite length_map in Hi. specialize (IH i Hi) as [_ IHsnd].
        specialize (IHsnd Γ) as [IHsnd _].
        specialize (IHsnd ltac:(auto) Γ' ξ Hξ).
        rewrite map_map. simpl. rewrite map_nth with (d := (VVal VNil, VVal VNil)). simpl.
        rewrite <- (map_nth snd l (VVal VNil, VVal VNil)).
        assumption.
    - clear. intros Hsubst. specialize (Hsubst Γ idsubst (scope_idsubst _)).
      pose proof idsubst_is_id as [_ [Hid _]]. rewrite Hid in Hsubst. assumption.
  * intros m f l IHm IHf IHl Γ. split.
    - intros Hscope Γ' ξ Hξ. simpl.
      inversion Hscope; subst.
      constructor.
      + intros i Hi. rewrite length_map in Hi.
        specialize (IHl i Hi Γ) as [IHl _].
        replace (VVal VNil) with ((VVal VNil).[ξ]) by auto. rewrite map_nth.
        apply IHl; auto.
      + specialize (IHm Γ) as [IHm _]. now apply IHm.
      + specialize (IHf Γ) as [IHf _]. now apply IHf.
    - clear. intros Hsubst. specialize (Hsubst Γ idsubst (scope_idsubst _)).
      pose proof idsubst_is_id as [_ [Hid _]]. rewrite Hid in Hsubst. assumption.
  * intros f l IH Γ. split.
    - intros Hscope Γ' ξ Hξ. simpl. constructor. intros i Hi. rewrite length_map in Hi.
      inversion Hscope; subst.
      specialize (IH i Hi Γ) as [IH _].
      replace (VVal VNil) with ((VVal VNil).[ξ]) by auto. rewrite map_nth.
      apply IH; auto.
    - clear. intros Hsubst. specialize (Hsubst Γ idsubst (scope_idsubst _)).
      pose proof idsubst_is_id as [_ [Hid _]]. rewrite Hid in Hsubst. assumption.
  * intros e IHe l IHl Γ. split.
    - intros Hscope Γ' ξ Hξ. simpl.
      inversion Hscope; subst.
      constructor.
      + specialize (IHe Γ) as [IHe _]. now apply IHe.
      + intros i Hi. rewrite length_map in Hi.
        specialize (IHl i Hi Γ) as [IHl _].
        replace (VVal VNil) with ((VVal VNil).[ξ]) by auto. rewrite map_nth.
        apply IHl; auto.
    - clear. intros Hsubst. specialize (Hsubst Γ idsubst (scope_idsubst _)).
      pose proof idsubst_is_id as [_ [Hid _]]. rewrite Hid in Hsubst. assumption.
  * intros e IHe l IHl Γ. split.
    - intros Hscope Γ' ξ Hξ. simpl.
      inversion Hscope; subst.
      constructor.
      + specialize (IHe Γ) as [IHe _]. now apply IHe.
      + rewrite length_map. repeat rewrite map_map.
        intros i Hi.
        specialize (IHl i Hi) as [_ [HG _]].
        specialize (HG (PatListVars (nth i (map (fst ∘ fst) l) []) + Γ)) as [HG _].
        specialize (HG ltac:(auto)).
        setoid_rewrite map_nth with (d := ([], ˝VNil, ˝VNil)).
        setoid_rewrite map_nth with (d := ([], ˝VNil, ˝VNil)) in HG.
        destruct nth as [[pl guard] exp]; simpl in *.
        apply HG.
        rewrite PatListVars_subst.
        by apply upn_scope.
      + rewrite length_map. repeat rewrite map_map.
        intros i Hi.
        specialize (IHl i Hi) as [_ [_ HE]].
        specialize (HE (PatListVars (nth i (map (fst ∘ fst) l) []) + Γ)) as [HE _].
        specialize (HE ltac:(auto)).
        setoid_rewrite map_nth with (d := ([], ˝VNil, ˝VNil)).
        setoid_rewrite map_nth with (d := ([], ˝VNil, ˝VNil)) in HE.
        destruct nth as [[pl guard] exp]; simpl in *.
        apply HE.
        rewrite PatListVars_subst.
        by apply upn_scope.
      + rewrite length_map. repeat rewrite map_map.
        intros i Hi j Hj.
        specialize (IHl i Hi) as [HP _].
        pose proof (fun j Hj => proj1 (HP j Hj Γ) ltac:(auto)) as HP'. clear HP.
        setoid_rewrite map_nth with (d := ([], ˝VNil, ˝VNil)).
        setoid_rewrite map_nth with (d := ([], ˝VNil, ˝VNil)) in HP'.
        setoid_rewrite map_nth with (d := ([], ˝VNil, ˝VNil)) in Hj.
        destruct (nth i l) as [[pl guard] exp]; simpl in *.
        rewrite length_map in Hj.
        setoid_rewrite map_nth with (d := PNil).
        now apply HP'.
    - clear. intros Hsubst. specialize (Hsubst Γ idsubst (scope_idsubst _)).
      pose proof idsubst_is_id as [_ [Hid _]]. rewrite Hid in Hsubst. assumption.
  * intros l e1 IHe1 e2 IHe2 Γ. split.
    - intros Hscope Γ' ξ Hξ. simpl.
      inversion Hscope; subst.
      constructor.
      + specialize (IHe1 Γ) as [IHe1 _]. now apply IHe1.
      + specialize (IHe2 (l + Γ)) as [IHe2 _].
        pose proof (upn_scope l Γ Γ' ξ Hξ) as Hup.
        apply IHe2; auto.
    - clear. intros Hsubst. specialize (Hsubst Γ idsubst (scope_idsubst _)).
      pose proof idsubst_is_id as [_ [Hid _]]. rewrite Hid in Hsubst. assumption.
  * intros e1 IHe1 e2 IHe2 Γ. split.
    - intros Hscope Γ' ξ Hξ. simpl.
      inversion Hscope; subst.
      constructor.
      + specialize (IHe1 Γ) as [IHe1 _]. now apply IHe1.
      + specialize (IHe2 Γ) as [IHe2 _]. now apply IHe2.
    - clear. intros Hsubst. specialize (Hsubst Γ idsubst (scope_idsubst _)).
      pose proof idsubst_is_id as [_ [Hid _]]. rewrite Hid in Hsubst. assumption.
  * intros l e IHe IHl Γ. split.
    - intros Hscope Γ' ξ Hξ. simpl.
      inversion Hscope; subst.
      constructor.
      + intros i Hi. rewrite length_map in Hi. clear IHe.
        specialize (IHl i Hi (Datatypes.length l + nth i (map fst l) 0 + Γ)) as [IHl _].
        specialize (IHl ltac:(auto) (Datatypes.length l + nth i (map fst l) 0
        +  Γ') (upn (Datatypes.length l + nth i (map fst l) 0) ξ)). pose proof upn_scope as Hup.
        specialize (Hup (Datatypes.length l + nth i (map fst l) 0) Γ Γ' ξ Hξ).
        specialize (IHl Hup). clear Hup Hscope Hξ Hi. do 2 rewrite map_map. rewrite length_map.
        replace 0 with (fst (0, VVal VNil)) in IHl by auto. replace (VVal VNil) with
        (snd (0, VVal VNil)) in IHl by auto. do 2 rewrite map_nth in IHl.
        remember (fun x : nat * Exp => fst (let '(n, x0) := x in 
        (n, x0.[upn (Datatypes.length l + n) ξ]))) as FF.
        remember (fun x : nat * Exp => snd (let '(n, x0) := x in 
        (n, x0.[upn (Datatypes.length l + n) ξ]))) as FS.
        replace 0 with (FF (0, VVal VNil)) by (subst;auto).
        replace (VVal VNil) with (FS (0, VVal VNil)) by (subst;auto).
        do 2 rewrite map_nth. replace (FF (nth i l (0, FS (0, VVal VNil)))) with
        (fst (nth i l (0, snd (0, VVal VNil)))).
        ** replace (FS (nth i l (0, VVal VNil))) with ((snd (nth i l (0, VVal VNil)))
           .[upn (Datatypes.length l + fst (nth i l (0, snd (0, VVal VNil)))) ξ]).
           -- assumption.
           -- subst. clear. simpl. destruct (nth i l (0, VVal VNil)). simpl. reflexivity.
        ** subst. clear. simpl. destruct (nth i l (0, VVal VNil)). simpl. reflexivity.
      + clear IHl. rewrite length_map.
        specialize (IHe (Datatypes.length l + Γ)) as [IHe _].
        specialize (IHe ltac:(auto) (Datatypes.length l + Γ') (upn (Datatypes.length l) ξ)).
        pose proof upn_scope as Hup. specialize (Hup (Datatypes.length l) Γ Γ' ξ Hξ).
        specialize (IHe Hup). assumption.
    - clear. intros Hsubst. specialize (Hsubst Γ idsubst (scope_idsubst _)).
      pose proof idsubst_is_id as [_ [Hid _]]. rewrite Hid in Hsubst. assumption.
  * intros e1 IHe1 vl1 e2 IHe2 vl2 e3 IHe3 Γ. split.
    - intros Hscope Γ' ξ Hξ. simpl.
      inversion Hscope; subst.
      constructor.
      + specialize (IHe1 Γ) as [IHe1 _]. now apply IHe1.
      + specialize (IHe2 (vl1 + Γ)) as [IHe2 _].
        pose proof (upn_scope vl1 Γ Γ' ξ Hξ) as Hup.
        apply IHe2; auto.
      + specialize (IHe3 (vl2 + Γ)) as [IHe3 _].
        pose proof (upn_scope vl2 Γ Γ' ξ Hξ) as Hup.
        apply IHe3; auto.
    - clear. intros Hsubst. specialize (Hsubst Γ idsubst (scope_idsubst _)).
      pose proof idsubst_is_id as [_ [Hid _]]. rewrite Hid in Hsubst. assumption.

  * intros l IH Γ. split.
    - intros Hscope Γ' ξ Hξ. simpl. constructor. intros i Hi. rewrite length_map in Hi.
      inversion Hscope; subst.
      specialize (IH i Hi Γ) as [IH _].
      replace (VVal VNil) with ((VVal VNil).[ξ]) by auto. rewrite map_nth.
      apply IH; auto.
    - clear. intros Hsubst. specialize (Hsubst Γ idsubst (scope_idsubst _)).
      pose proof idsubst_is_id as [_ [Hid _]]. rewrite Hid in Hsubst. assumption.
  * intros seg IHval IHsize Γ. split.
    - intros Hscope Γ' ξ Hξ. destruct seg; simpl in *. inversion Hscope; subst. constructor.
      + specialize (IHval Γ) as [IHval _]. now apply IHval.
      + specialize (IHsize Γ) as [IHsize _]. now apply IHsize.
    - intros Hsubst. destruct seg; simpl in *. constructor.
      + specialize (IHval Γ) as [_ IHval]. apply IHval. intros Γ' ξ Hξ.
        specialize (Hsubst Γ' ξ Hξ). now inversion Hsubst.
      + specialize (IHsize Γ) as [_ IHsize]. apply IHsize. intros Γ' ξ Hξ.
        specialize (Hsubst Γ' ξ Hξ). now inversion Hsubst.

  * intros. split.
    - intros. simpl. constructor.
    - intros. constructor.
  * intros. split.
    - intros. simpl. constructor.
    - intros. constructor.
  * intros. split.
    - intros. simpl. constructor.
    - intros. constructor.
  * intros hd IHhd tl IHtl Γ. split.
    - intros Hscope Γ' ξ Hξ. simpl. inversion Hscope; subst. constructor.
      + specialize (IHhd Γ) as [IHhd _]. now apply IHhd.
      + specialize (IHtl Γ) as [IHtl _]. now apply IHtl.
    - intros Hsubst. constructor.
      + specialize (IHhd Γ) as [_ IHhd]. apply IHhd. intros Γ' ξ Hξ.
        specialize (Hsubst Γ' ξ Hξ). now inversion Hsubst.
      + specialize (IHtl Γ) as [_ IHtl]. apply IHtl. intros Γ' ξ Hξ.
        specialize (Hsubst Γ' ξ Hξ). now inversion Hsubst.
  * intros l IH Γ. split.
    - intros Hscope Γ' ξ Hξ. simpl. constructor. intros i Hi. rewrite length_map in Hi.
      inversion Hscope; subst.
      specialize (IH i Hi Γ) as [IH _].
      replace PNil with (PNil.[ξ]ₚ) by auto.
      rewrite map_nth. apply IH; auto.
    - intros Hsubst. constructor. intros i Hi. specialize (IH i Hi Γ) as [_ IH].
      apply IH. intros Γ' ξ Hξ. specialize (Hsubst Γ' ξ Hξ).
      inversion Hsubst; subst. rewrite length_map in *.
      rewrite <- map_nth. auto.
  * intros l IH Γ. split.
    - intros Hscope Γ' ξ Hξ. simpl.
      inversion Hscope; subst.
      constructor.
      + intros i Hi. rewrite length_map in Hi. specialize (IH i Hi) as [IHfst _].
        specialize (IHfst Γ) as [IHfst _].
        specialize (IHfst ltac:(auto) Γ' ξ Hξ).
        rewrite map_map. simpl. rewrite map_nth with (d := (PNil, PNil)). simpl.
        rewrite <- (map_nth fst l (PNil,PNil)).
        assumption.
      + intros i Hi. rewrite length_map in Hi. specialize (IH i Hi) as [_ IHsnd].
        specialize (IHsnd Γ) as [IHsnd _].
        specialize (IHsnd ltac:(auto) Γ' ξ Hξ).
        rewrite map_map. simpl. rewrite map_nth with (d := (PNil, PNil)). simpl.
        rewrite <- (map_nth snd l (PNil,PNil)).
        assumption.
    - clear IH. intros Hsubst. specialize (Hsubst Γ idsubst (scope_idsubst _)).
      pose proof idsubst_is_id as [_ [_ [_ Hid]]]. rewrite Hid in Hsubst. assumption.
  * intros l IH Γ. split.
    - intros Hscope Γ' ξ Hξ.
      inversion Hscope; subst.
      simpl. constructor; rewrite length_map.
      + intros i Hi. specialize (IH i Hi) as [IHval _].
        specialize (IHval Γ) as [IHval _]. specialize (IHval ltac:(auto) Γ' ξ Hξ).
        rewrite map_map. simpl.
        rewrite map_nth with (d := default_segment).
        rewrite map_nth with (d := default_segment) in IHval.
        simpl. by case_match.
      + intros i Hi. specialize (IH i Hi) as [_ IHsize].
        specialize (IHsize Γ) as [IHsize _]. specialize (IHsize ltac:(auto) Γ' ξ Hξ).
        rewrite map_map. simpl.
        rewrite map_nth with (d := default_segment).
        rewrite map_nth with (d := default_segment) in IHsize.
        simpl. by case_match.
    - intros Hsubst. specialize (Hsubst Γ idsubst (scope_idsubst _)).
      pose proof idsubst_is_id as [_ [_ [_ Hid]]]. rewrite Hid in Hsubst.
      assumption.
  * intros i Hi. inversion Hi.
  * intros e IHe el IHel i Hi. destruct i as [|i].
    - simpl. apply IHe.
    - simpl in *. apply IHel. lia.
  * intros i Hi. inversion Hi.
  * intros v IHv vl IHvl i Hi. destruct i as [|i].
    - simpl. apply IHv.
    - simpl in *. apply IHvl. lia.
  * intros i Hi. inversion Hi.
  * intros e1 IHe1 e2 IHe2 el IHel i Hi. destruct i as [|i].
    - simpl. split.
      + apply IHe1.
      + apply IHe2.
    - simpl in *. apply IHel. lia.
  * intros i Hi. inversion Hi.
  * intros v1 IHv1 v2 IHv2 vl IHvl i Hi. destruct i as [|i].
    - simpl. split.
      + apply IHv1.
      + apply IHv2.
    - simpl in *. apply IHvl. lia.
  * intros i Hi. inversion Hi.
  * intros n m e IHe el IHel i Hi. destruct i as [|i].
    - simpl. apply IHe.
    - simpl in *. apply IHel. lia.
  * intros i Hi. inversion Hi.
  * intros pl IHpl e1 IHe1 e2 IHe2 lv IHlv i Hi. destruct i as [|i].
    - simpl. split; [apply IHpl | split; [apply IHe1 | apply IHe2]].
    - simpl in *. apply IHlv. lia.
  * intros i Hi. inversion Hi.
  * intros n e IHe el IHel i Hi. destruct i as [|i].
    - simpl. apply IHe.
    - simpl in *. apply IHel. lia.
  * intros i Hi. inversion Hi.
  * intros p IHp pl IHpl i Hi. destruct i as [|i].
    - simpl. apply IHp.
    - simpl in *. apply IHpl. lia.
  * intros i Hi. inversion Hi.
  * intros p1 IHp1 p2 IHp2 pl IHpl i Hi. destruct i as [|i].
    - simpl. split.
      + apply IHp1.
      + apply IHp2.
    - simpl in *. apply IHpl. lia.
  * intros i Hi. inversion Hi.
  * intros seg IHval IHsize l IHl i Hi. destruct i as [|i].
    - simpl. split; [apply IHval | apply IHsize].
    - simpl in *. apply IHl. lia.
Qed.

Lemma subst_preserves_scope_exp : forall Γ e,
    EXP Γ ⊢ e <->
    forall Γ' ξ,
      SUBSCOPE Γ ⊢ ξ ∷ Γ' ->
      EXP Γ' ⊢ e.[ξ].
Proof.
  intros.
  apply subst_preserves_scope.
Qed.

Lemma subst_preserves_scope_val : forall Γ e,
    VAL Γ ⊢ e <->
    forall Γ' ξ,
      SUBSCOPE Γ ⊢ ξ ∷ Γ' ->
      VAL Γ' ⊢ e.[ξ]ᵥ.
Proof.
  intros.
  apply subst_preserves_scope.
Qed.

Lemma subst_preserves_scope_nval : forall Γ e,
    NVAL Γ ⊢ e <->
    forall Γ' ξ,
      SUBSCOPE Γ ⊢ ξ ∷ Γ' ->
      NVAL Γ' ⊢ e.[ξ]ₑ.
Proof.
  intros.
  apply subst_preserves_scope.
Qed.

Lemma subst_preserves_scope_pat : forall Γ p,
    PAT Γ ⊢ p <->
    forall Γ' ξ,
      SUBSCOPE Γ ⊢ ξ ∷ Γ' ->
      PAT Γ' ⊢ p.[ξ]ₚ.
Proof.
  intros.
  apply subst_preserves_scope.
Qed.

(** *)
Module SUB_IMPLIES_SCOPE.
  Definition magic_ξ (Γ Γ' : nat) (a : Val) (n : nat) : Val + nat :=
    if Compare_dec.lt_dec n Γ
    then if Compare_dec.lt_dec n Γ'
         then inr n
         else inl a
    else inr Γ'.

  Lemma magic_ξ_scope : forall Γ Γ' a,
    VAL Γ' ⊢ a ->
    SUBSCOPE Γ ⊢ magic_ξ Γ Γ' a ∷ Γ'.
  Proof.
    unfold subscoped.
    intros.
    unfold magic_ξ.
    repeat destruct Compare_dec.lt_dec; try congruence.
  Qed.

  Lemma up_magic Γ Γ' a:
    up_subst (magic_ξ Γ Γ' a) = 
    magic_ξ (S Γ) (S Γ') (renameVal S a).
  Proof.
    extensionality x.
    unfold magic_ξ, up_subst.
    destruct x; cbn; auto.
    unfold shift.
    repeat break_match_goal; repeat break_match_hyp;
      try congruence; auto; try lia.
  Qed.

  Lemma upn_magic : forall n Γ Γ' a,
    upn n (magic_ξ Γ Γ' a) =
    magic_ξ (n + Γ) (n + Γ') (renameVal (fun m => n + m) a).
  Proof.
    induction n; intros; simpl; auto.
    * replace (fun m => m) with (id : nat -> nat) by auto.
      now rewrite (proj1 (proj2 (proj2 idrenaming_is_id))).
    * replace (fun m : nat => S (n + m)) with (S ∘ fun m => n + m) by auto.
      rewrite <- (proj1 (proj2 (proj2 rename_comp))).
      now rewrite <- up_magic, IHn.
  Qed.

  Lemma magic_ξ_implies_scope :
      (forall e Γ Γ' a, VALCLOSED a -> EXP Γ' ⊢ e.[magic_ξ Γ Γ' a] ->
       EXP Γ ⊢ e) /\
      (forall e Γ Γ' a, VALCLOSED a -> NVAL Γ' ⊢ e.[magic_ξ Γ Γ' a]ₑ ->
       NVAL Γ ⊢ e) /\
      (forall e Γ Γ' a, VALCLOSED a -> VAL Γ' ⊢ e.[magic_ξ Γ Γ' a]ᵥ ->
       VAL Γ ⊢ e) /\
      (forall p Γ Γ' a, VALCLOSED a -> PAT Γ' ⊢ p.[magic_ξ Γ Γ' a]ₚ ->
       PAT Γ ⊢ p).
  Proof.
    eapply Exp_ind with
    (QV := fun l => forall i, i < length l -> (forall Γ Γ' a, VALCLOSED a -> VAL Γ' ⊢ (nth i l VNil).[magic_ξ Γ Γ' a]ᵥ -> VAL Γ ⊢ (nth i l VNil)))
    (RV := fun l => forall i, i < length l -> (forall Γ Γ' a, VALCLOSED a -> VAL Γ' ⊢ (nth i (map fst l) VNil).[magic_ξ Γ Γ' a]ᵥ -> VAL Γ ⊢ (nth i (map fst l) VNil))  /\
(forall Γ Γ' a, VALCLOSED a -> VAL Γ' ⊢ (nth i (map snd l) VNil).[magic_ξ Γ Γ' a]ᵥ -> VAL Γ ⊢ (nth i (map snd l) VNil)))
    (VV := fun l => forall i, i < length l -> (forall Γ Γ' a, VALCLOSED a -> EXP Γ' ⊢ (nth i (map snd l) (VVal VNil)).[magic_ξ Γ Γ' a] -> EXP Γ ⊢ (nth i (map snd l) (VVal VNil))))
    (Q := fun l => forall i, i < length l -> (forall Γ Γ' a, VALCLOSED a -> EXP Γ' ⊢ (nth i l (VVal VNil)).[magic_ξ Γ Γ' a] -> EXP Γ ⊢ (nth i l (VVal VNil))))
    (R := fun l => forall i, i < length l -> (forall Γ Γ' a, VALCLOSED a -> EXP Γ' ⊢ (nth i (map fst l) (VVal VNil)).[magic_ξ Γ Γ' a] -> EXP Γ ⊢ (nth i (map fst l) (VVal VNil))) /\
(forall Γ Γ' a, VALCLOSED a -> EXP Γ' ⊢ (nth i (map snd l) (VVal VNil)).[magic_ξ Γ Γ' a] -> EXP Γ ⊢ (nth i (map snd l) (VVal VNil))))
    (W := fun l => forall i, i < length l -> (forall j, j < length (nth i (map (fst ∘ fst) l) []) -> forall Γ Γ' a, VALCLOSED a -> PAT Γ' ⊢ (nth j (nth i (map (fst ∘ fst) l) []) PNil).[magic_ξ Γ Γ' a]ₚ -> PAT Γ ⊢ (nth j (nth i (map (fst ∘ fst) l) []) PNil)) /\ 
    (forall Γ Γ' a, VALCLOSED a -> EXP Γ' ⊢ (nth i (map (snd ∘ fst) l) (VVal VNil)).[magic_ξ Γ Γ' a] -> EXP Γ ⊢ (nth i (map (snd ∘ fst) l) (VVal VNil))) /\
(forall Γ Γ' a, VALCLOSED a -> EXP Γ' ⊢ (nth i (map snd l) (VVal VNil)).[magic_ξ Γ Γ' a] -> EXP Γ ⊢ (nth i (map snd l) (VVal VNil))))
    (Z := fun l => forall i, i < length l -> (forall Γ Γ' a, VALCLOSED a -> EXP Γ' ⊢ (nth i (map snd l) (VVal VNil)).[magic_ξ Γ Γ' a] -> EXP Γ ⊢ (nth i (map snd l) (VVal VNil))))
    (PQ := fun l => forall i, i < length l -> forall Γ Γ' a, VALCLOSED a -> 
          PAT Γ' ⊢ (nth i l PNil).[magic_ξ Γ Γ' a]ₚ -> PAT Γ ⊢ nth i l PNil)
    (PR := fun l => forall i, i < length l -> (forall Γ Γ' a, VALCLOSED a -> 
          PAT Γ' ⊢ (nth i (map fst l) PNil).[magic_ξ Γ Γ' a]ₚ -> PAT Γ ⊢ nth i (map fst l) PNil) /\
          (forall Γ Γ' a, VALCLOSED a -> 
          PAT Γ' ⊢ (nth i (map snd l) PNil).[magic_ξ Γ Γ' a]ₚ -> PAT Γ ⊢ nth i (map snd l) PNil))
    (PT := fun l => forall i, i < length l -> (forall Γ Γ' a, VALCLOSED a -> 
          PAT Γ' ⊢ (nth i (map seg_val l) PNil).[magic_ξ Γ Γ' a]ₚ -> PAT Γ ⊢ nth i (map seg_val l) PNil) /\
          (forall Γ Γ' a, VALCLOSED a -> 
          VAL Γ' ⊢ (nth i (map seg_size l) VNil).[magic_ξ Γ Γ' a]ᵥ -> VAL Γ ⊢ nth i (map seg_size l) VNil))
    .
    * intros e IH Γ Γ' a Ha Hscope. constructor. inv Hscope.
      now apply (IH Γ Γ' a).
    * intros e IH Γ Γ' a Ha Hscope. constructor. inv Hscope.
      now apply (IH Γ Γ' a).
    (* Val *)
    * intros. constructor.
    * intros. constructor.
    * intros. constructor.
    * intros hd IHhd tl IHtl Γ Γ' a Ha Hscope. inv Hscope. constructor.
      - now apply (IHhd Γ Γ' a).
      - now apply (IHtl Γ Γ' a).
    * intros l IH Γ Γ' a Ha Hscope. constructor. intros i Hi. inv Hscope.
      apply (IH i Hi Γ Γ' a Ha). rewrite length_map in *.
      rewrite <- map_nth. auto.
    * intros l IH Γ Γ' a Ha Hscope. inv Hscope. rewrite length_map in *. constructor.
      - intros i Hi. specialize (IH i Hi) as [IHfst _]. apply (IHfst Γ Γ' a Ha).
        rewrite <- map_nth. rewrite map_map in *; simpl in *. auto.
      - intros i Hi. specialize (IH i Hi) as [_ IHsnd]. apply (IHsnd Γ Γ' a Ha).
        rewrite <- map_nth. rewrite map_map in *; simpl in *. auto.
    * intros n Γ Γ' a Ha Hscope. constructor. simpl in Hscope. unfold magic_ξ in Hscope.
      destruct (Compare_dec.lt_dec n Γ) as [Hlt | Hge] in Hscope.
      - assumption.
      - inv Hscope. lia.
    * intros [n ar] Γ Γ' a Ha Hscope. constructor. simpl in Hscope. unfold magic_ξ in Hscope.
      destruct (Compare_dec.lt_dec n Γ) as [Hlt | Hge] in Hscope.
      - assumption.
      - inv Hscope. cbn in *. lia.
    * intros ext IHext id vl e IHe Γ Γ' a Ha Hscope. inv Hscope. rewrite length_map in *.
      constructor.
      - intros i Hi.
        rename select (forall i, i < length ext -> EXP _ ⊢ _) into Hext.
        specialize (Hext i Hi). do 2 rewrite map_map in Hext.
        do 2 rewrite map_nth with (d := (0,0,VVal VNil)) in Hext.
        do 2 rewrite map_nth with (d := (0,0,VVal VNil)).
        specialize (IHext i Hi). rewrite map_nth with (d := (0,0,VVal VNil)) in IHext.
        destruct (nth i ext (0, 0, ˝ VNil)) as [[id' vl'] x]; cbn in *.
        rewrite upn_magic, closed_ignores_ren_val in Hext; auto.
        now apply (IHext (length ext + vl' + Γ) (length ext + vl' + Γ') a).
      - rewrite upn_magic, closed_ignores_ren_val in *; auto.
        now apply (IHe (length ext + vl + Γ) (length ext + vl + Γ') a).
    * intros. constructor.
    (* Exp *)
    * intros n e IH Γ Γ' a Ha Hscope. constructor. inv Hscope.
      rewrite upn_magic, closed_ignores_ren_val in *; auto.
      now apply (IH (n + Γ) (n + Γ') a).
    * intros el IH Γ Γ' a Ha Hscope. constructor. intros i Hi. inv Hscope.
      apply (IH i Hi Γ Γ' a Ha). rewrite length_map in *.
      rewrite <- map_nth. auto.
    * intros hd IHhd tl IHtl Γ Γ' a Ha Hscope. inv Hscope. constructor.
      - now apply (IHhd Γ Γ' a).
      - now apply (IHtl Γ Γ' a).
    * intros l IH Γ Γ' a Ha Hscope. constructor. intros i Hi. inv Hscope.
      apply (IH i Hi Γ Γ' a Ha). rewrite length_map in *.
      rewrite <- map_nth. auto.
    * intros l IH Γ Γ' a Ha Hscope. inv Hscope. rewrite length_map in *. constructor.
      - intros i Hi. specialize (IH i Hi) as [IHfst _]. apply (IHfst Γ Γ' a Ha).
        rewrite <- map_nth. rewrite map_map in *; simpl in *. auto.
      - intros i Hi. specialize (IH i Hi) as [_ IHsnd]. apply (IHsnd Γ Γ' a Ha).
        rewrite <- map_nth. rewrite map_map in *; simpl in *. auto.
    * intros m f l IHm IHf IHl Γ Γ' a Ha Hscope. inv Hscope. constructor.
      - intros i Hi. apply (IHl i Hi Γ Γ' a Ha). rewrite length_map in *.
        rewrite <- map_nth. auto.
      - now apply (IHm Γ Γ' a).
      - now apply (IHf Γ Γ' a).
    * intros f l IH Γ Γ' a Ha Hscope. constructor. intros i Hi. inv Hscope.
      apply (IH i Hi Γ Γ' a Ha). rewrite length_map in *.
      rewrite <- map_nth. auto.
    * intros e IHe l IHl Γ Γ' a Ha Hscope. inv Hscope. constructor.
      - now apply (IHe Γ Γ' a).
      - intros i Hi. apply (IHl i Hi Γ Γ' a Ha). rewrite length_map in *.
        rewrite <- map_nth. auto.
    * intros e IHe l IHl Γ Γ' a Ha Hscope. inv Hscope. rewrite length_map in *. constructor.
      - now apply (IHe Γ Γ' a).
      - intros i Hi. specialize (IHl i Hi) as [_ [IHguard _]].
        rename select (forall i, i < length l -> EXP _ ⊢ nth i (map (snd ∘ fst) _) _)
          into Hguard.
        specialize (Hguard i Hi). repeat rewrite map_map in Hguard.
        rewrite map_nth with (d := (nil, ˝VNil, ˝VNil)) in Hguard.
        setoid_rewrite map_nth with (d := (nil, ˝VNil, ˝VNil)) in Hguard.
        setoid_rewrite map_nth with (d := (nil, ˝VNil, ˝VNil)).
        setoid_rewrite map_nth with (d := (nil, ˝VNil, ˝VNil)) in IHguard.
        destruct nth as [[pl guard] body]; cbn in *.
        rewrite upn_magic, closed_ignores_ren_val in Hguard; auto.
        rewrite PatListVars_subst in Hguard. now apply IHguard in Hguard.
      - intros i Hi. specialize (IHl i Hi) as [_ [_ IHbody]].
        rename select (forall i, i < length l -> EXP _ ⊢ nth i (map snd _) _) into Hbody.
        specialize (Hbody i Hi). repeat rewrite map_map in Hbody.
        rewrite map_nth with (d := (nil, ˝VNil, ˝VNil)) in Hbody.
        setoid_rewrite map_nth with (d := (nil, ˝VNil, ˝VNil)) in Hbody.
        setoid_rewrite map_nth with (d := (nil, ˝VNil, ˝VNil)).
        setoid_rewrite map_nth with (d := (nil, ˝VNil, ˝VNil)) in IHbody.
        destruct nth as [[pl guard] body]; cbn in *.
        rewrite upn_magic, closed_ignores_ren_val in Hbody; auto.
        rewrite PatListVars_subst in Hbody. now apply IHbody in Hbody.
      - intros i Hi j Hj. specialize (IHl i Hi) as [IHpats _].
        rename select (forall i, i < length l -> forall j, _) into Hpats.
        specialize (Hpats i Hi). repeat rewrite map_map in Hpats.
        rewrite map_nth with (d := (nil, ˝VNil, ˝VNil)) in Hpats.
        setoid_rewrite map_nth with (d := (nil, ˝VNil, ˝VNil)) in Hj.
        setoid_rewrite map_nth with (d := (nil, ˝VNil, ˝VNil)).
        setoid_rewrite map_nth with (d := (nil, ˝VNil, ˝VNil)) in IHpats.
        destruct (nth i l) as [[pl guard] body]; cbn in *.
        rewrite length_map in Hpats. specialize (Hpats j Hj). specialize (IHpats j Hj).
        setoid_rewrite map_nth with (d := PNil) in Hpats.
        now apply IHpats in Hpats.
    * intros l e1 IHe1 e2 IHe2 Γ Γ' a Ha Hscope. inv Hscope.
      rewrite upn_magic, closed_ignores_ren_val in *; auto. constructor.
      - now apply (IHe1 Γ Γ' a).
      - now apply (IHe2 (l + Γ) (l + Γ') a).
    * intros e1 IHe1 e2 IHe2 Γ Γ' a Ha Hscope. inv Hscope. constructor.
      - now apply (IHe1 Γ Γ' a).
      - now apply (IHe2 Γ Γ' a).
    * intros l e IHe IHl Γ Γ' a Ha Hscope. inv Hscope. rewrite length_map in *. constructor.
      - intros i Hi. specialize (IHl i Hi).
        rename select (forall i, i < length l -> EXP _ ⊢ _) into Hl.
        specialize (Hl i Hi). do 2 rewrite map_map in Hl.
        do 2 rewrite map_nth with (d := (0, ˝VNil)) in Hl.
        do 2 rewrite map_nth with (d := (0, ˝VNil)).
        rewrite map_nth with (d := (0, ˝VNil)) in IHl.
        destruct nth as [n x]; cbn in *.
        rewrite upn_magic, closed_ignores_ren_val in Hl; auto.
        now apply IHl in Hl.
      - rewrite upn_magic, closed_ignores_ren_val in *; auto.
        now apply (IHe (length l + Γ) (length l + Γ') a).
    * intros e1 IHe1 vl1 e2 IHe2 vl2 e3 IHe3 Γ Γ' a Ha Hscope. inv Hscope.
      rewrite upn_magic, closed_ignores_ren_val in *; auto. constructor.
      - now apply (IHe1 Γ Γ' a).
      - now apply (IHe2 (vl1 + Γ) (vl1 + Γ') a).
      - now apply (IHe3 (vl2 + Γ) (vl2 + Γ') a).
    * intros l IH Γ Γ' a Ha Hscope. constructor. intros i Hi. inv Hscope.
      apply (IH i Hi Γ Γ' a Ha). rewrite length_map in *.
      rewrite <- map_nth. auto.
    * intros seg IHval IHsize Γ Γ' a Ha Hscope. destruct seg. simpl in *. inv Hscope.
      constructor; simpl.
      - now apply (IHval Γ Γ' a).
      - now apply (IHsize Γ Γ' a).
    (* Pattern *)
    * constructor.
    * constructor.
    * constructor.
    * intros hd IHhd tl IHtl Γ Γ' a Ha Hscope. inv Hscope. constructor.
      - now apply (IHhd Γ Γ' a).
      - now apply (IHtl Γ Γ' a).
    * intros l IH Γ Γ' a Ha Hscope. constructor. intros i Hi. inv Hscope.
      apply (IH i Hi Γ Γ' a Ha). rewrite length_map in *.
      rewrite <- map_nth. auto.
    * intros l IH Γ Γ' a Ha Hscope. inv Hscope. rewrite length_map in *. constructor.
      - intros i Hi. specialize (IH i Hi) as [IHfst _]. apply (IHfst Γ Γ' a Ha).
        rewrite <- map_nth. rewrite map_map in *; simpl in *. auto.
      - intros i Hi. specialize (IH i Hi) as [_ IHsnd]. apply (IHsnd Γ Γ' a Ha).
        rewrite <- map_nth. rewrite map_map in *; simpl in *. auto.
    * intros l IH Γ Γ' a Ha Hscope. inv Hscope. rewrite length_map in *. constructor.
      - intros i Hi. specialize (IH i Hi) as [IHval _]. apply (IHval Γ Γ' a Ha).
        rename select (forall i, i < length l -> PAT _ ⊢ _) into Hval.
        specialize (Hval i Hi). rewrite map_map in Hval.
        rewrite map_nth with (d := default_segment) in Hval.
        rewrite map_nth with (d := default_segment).
        destruct nth; cbn in *. assumption.
      - intros i Hi. specialize (IH i Hi) as [_ IHsize]. apply (IHsize Γ Γ' a Ha).
        rename select (forall i, i < length l -> VAL _ ⊢ _) into Hsize.
        specialize (Hsize i Hi). rewrite map_map in Hsize.
        rewrite map_nth with (d := default_segment) in Hsize.
        rewrite map_nth with (d := default_segment).
        destruct nth; cbn in *. assumption.

    (*List*)
    * intros i Hi. inversion Hi.
    * intros e IHe el IHel i Hi. destruct i as [|i].
      - simpl. apply IHe.
      - simpl in *. apply IHel. lia.
    * intros i Hi. inversion Hi.
    * intros v IHv vl IHvl i Hi. destruct i as [|i].
      - simpl. apply IHv.
      - simpl in *. apply IHvl. lia.
    * intros i Hi. inversion Hi.
    * intros e1 IHe1 e2 IHe2 el IHel i Hi. destruct i as [|i].
      - simpl. split.
        + apply IHe1.
        + apply IHe2.
      - simpl in *. apply IHel. lia.
    * intros i Hi. inversion Hi.
    * intros v1 IHv1 v2 IHv2 vl IHvl i Hi. destruct i as [|i].
      - simpl. split.
        + apply IHv1.
        + apply IHv2.
      - simpl in *. apply IHvl. lia.
    * intros i Hi. inversion Hi.
    * intros n m e IHe el IHel i Hi. destruct i as [|i].
      - simpl. apply IHe.
      - simpl in *. apply IHel. lia.
    * intros i Hi. inversion Hi.
    * intros pl IHpl e1 IHe1 e2 IHe2 lv IHlv i Hi. destruct i as [|i].
      - simpl. split; [|split].
        + apply IHpl.
        + apply IHe1.
        + apply IHe2.
      - simpl in *. apply IHlv. lia.
    * intros i Hi. inversion Hi.
    * intros n e IHe el IHel i Hi. destruct i as [|i].
      - simpl. apply IHe.
      - simpl in *. apply IHel. lia.
    * intros i Hi. inversion Hi.
    * intros p IHp pl IHpl i Hi. destruct i as [|i].
      - simpl. apply IHp.
      - simpl in *. apply IHpl. lia.
    * intros i Hi. inversion Hi.
    * intros p1 IHp1 p2 IHp2 pl IHpl i Hi. destruct i as [|i].
      - simpl. split.
        + apply IHp1.
        + apply IHp2.
      - simpl in *. apply IHpl. lia.
    * intros i Hi. inversion Hi.
    * intros seg IHval IHsize l IHl i Hi. destruct i as [|i].
      - simpl. split.
        + apply IHval.
        + apply IHsize.
      - simpl in *. apply IHl. lia.
  Qed.

  Lemma sub_implies_scope_exp : forall e Γ Γ',
      (forall ξ, SUBSCOPE Γ ⊢ ξ ∷ Γ' -> EXP Γ' ⊢ e.[ξ]) ->
      EXP Γ ⊢ e.
  Proof.
    intros e Γ Γ' Hsub.
    eapply magic_ξ_implies_scope with (a := VNil); auto.
    apply Hsub.
    apply magic_ξ_scope. now auto.
  Qed.

  Lemma sub_implies_scope_nval : forall e Γ Γ',
      (forall ξ, SUBSCOPE Γ ⊢ ξ ∷ Γ' -> NVAL Γ' ⊢ e.[ξ]ₑ) ->
      NVAL Γ ⊢ e.
  Proof.
    intros e Γ Γ' Hsub.
    eapply magic_ξ_implies_scope with (a := VNil); auto.
    apply Hsub;
    apply magic_ξ_scope. now auto.
  Qed.

  Lemma sub_implies_scope_val : forall e Γ Γ',
      (forall ξ, SUBSCOPE Γ ⊢ ξ ∷ Γ' -> VAL Γ' ⊢ e.[ξ]ᵥ) ->
      VAL Γ ⊢ e.
  Proof.
    intros e Γ Γ' Hsub.
    eapply magic_ξ_implies_scope with (a := VNil); auto.
    apply Hsub;
    apply magic_ξ_scope. now auto.
  Qed.


  Lemma sub_implies_scope_pat : forall p Γ Γ',
      (forall ξ, SUBSCOPE Γ ⊢ ξ ∷ Γ' -> PAT Γ' ⊢ p.[ξ]ₚ) ->
      PAT Γ ⊢ p.
  Proof.
    intros p Γ Γ' Hsub.
    eapply magic_ξ_implies_scope with (a := VNil); auto.
    apply Hsub;
    apply magic_ξ_scope. now auto.
  Qed.

  Definition magic_ξ_2 Γ' a :=
    fun n =>
      if Compare_dec.lt_dec n Γ'
      then idsubst n
      else if Nat.eq_dec n Γ'
           then inl a
           else idsubst (pred n).

  Lemma up_magic_2 : forall Γ a,
      up_subst (magic_ξ_2 Γ a) = magic_ξ_2 (S Γ) (renameVal S a).
  Proof.
    intros.
    unfold magic_ξ_2.
    extensionality x.
    unfold up_subst, shift, idsubst.
    destruct x; auto.
    simpl.
    unfold Init.Nat.pred.
    repeat destruct Compare_dec.lt_dec; auto; destruct Nat.eq_dec; auto; try lia.
    f_equiv. destruct x; lia.
  Qed.

  Lemma upn_magic_2 : forall n Γ a,
    upn n (magic_ξ_2 Γ a) = magic_ξ_2 (n + Γ) (renameVal (fun m => n + m) a).
  Proof.
    induction n; intros; cbn; auto.
    * replace (fun m => m) with (id : nat -> nat) by reflexivity.
      now rewrite (proj1 (proj2 (proj2 idrenaming_is_id))).
    * replace (fun m : nat => S (n + m)) with (S ∘ fun m => n + m) by auto.
      rewrite <- (proj1 (proj2 (proj2 rename_comp))).
      now rewrite <- up_magic_2, IHn.
  Qed.

  Lemma magic_const a : magic_ξ_2 0 a = a .: idsubst.
  Proof.
    unfold magic_ξ_2.
    extensionality x.
    destruct Compare_dec.lt_dec; unfold idsubst. inversion l.
    destruct Nat.eq_dec; subst; auto.
    destruct x; cbn; auto. lia.
  Qed.

  Lemma upn_lt n : forall ξ x, x < n -> upn n ξ x = inr x.
  Proof.
    induction n; intros; try lia.
    * simpl. destruct x; auto. cbn. unfold shift. rewrite IHn; auto. lia. 
  Qed.

  Lemma upn_eq : forall n a ξ, upn n (a .: ξ) n = inl (renameVal (fun m => n + m) a).
  Proof.
    induction n; intros; cbn.
    * now rewrite (proj1 (proj2 (proj2 idrenaming_is_id))).
    * unfold shift. rewrite IHn. now rewrite (proj1 (proj2 (proj2 rename_comp))).
  Qed.

  Lemma magic_const_ind a Γ :
    magic_ξ_2 Γ (renameVal (fun n => Γ + n) a) = upn Γ (a .: idsubst).
  Proof.
    unfold magic_ξ_2.
    extensionality x.
    destruct Compare_dec.lt_dec; unfold idsubst.
    * now rewrite upn_lt.
    * break_match_goal. subst. now rewrite upn_eq.
      generalize dependent x.
      induction Γ; intros; cbn.
      - destruct x. lia. now simpl.
      - destruct x. lia. simpl. unfold shift. rewrite <- IHΓ. 2-3: lia.
        destruct x; f_equal; try lia.
  Qed.

  Lemma magic_ξ_magic_ξ_2 :
      (forall e Γ' a, VALCLOSED a -> EXP Γ' ⊢ e.[magic_ξ_2 Γ' a] ->
       e.[magic_ξ (S Γ') Γ' a] = e.[magic_ξ_2 Γ' a]) /\
      (forall e Γ' a, VALCLOSED a -> NVAL Γ' ⊢ e.[magic_ξ_2 Γ' a]ₑ ->
       e.[magic_ξ (S Γ') Γ' a]ₑ = e.[magic_ξ_2 Γ' a]ₑ) /\
      (forall e Γ' a, VALCLOSED a -> VAL Γ' ⊢ e.[magic_ξ_2 Γ' a]ᵥ ->
       e.[magic_ξ (S Γ') Γ' a]ᵥ = e.[magic_ξ_2 Γ' a]ᵥ) /\
       (forall p Γ' a, VALCLOSED a -> PAT Γ' ⊢ p.[magic_ξ_2 Γ' a]ₚ ->
       p.[magic_ξ (S Γ') Γ' a]ₚ = p.[magic_ξ_2 Γ' a]ₚ).
  Proof.
    eapply Exp_ind with
    (QV := fun l => forall i, i < length l -> (forall Γ' a, VALCLOSED a -> VAL Γ' ⊢ (nth i l VNil).[magic_ξ_2 Γ' a]ᵥ -> (nth i l VNil).[magic_ξ (S Γ') Γ' a]ᵥ = (nth i l VNil).[magic_ξ_2 Γ' a]ᵥ))
    (RV := fun l => forall i, i < length l -> (forall Γ' a, VALCLOSED a -> VAL Γ' ⊢ (nth i (map fst l) VNil).[magic_ξ_2 Γ' a]ᵥ -> (nth i (map fst l) VNil).[magic_ξ (S Γ') Γ' a]ᵥ = (nth i (map fst l) VNil).[magic_ξ_2 Γ' a]ᵥ) /\
(forall Γ' a, VALCLOSED a -> VAL Γ' ⊢ (nth i (map snd l) VNil).[magic_ξ_2 Γ' a]ᵥ -> (nth i (map snd l) VNil).[magic_ξ (S Γ') Γ' a]ᵥ = (nth i (map snd l) VNil).[magic_ξ_2 Γ' a]ᵥ))
    (VV := fun l => forall i, i < length l -> (forall Γ' a, VALCLOSED a -> EXP Γ' ⊢ (nth i (map snd l) (VVal VNil)).[magic_ξ_2 Γ' a] -> (nth i (map snd l) (VVal VNil)).[magic_ξ (S Γ') Γ' a] = (nth i (map snd l) (VVal VNil)).[magic_ξ_2 Γ' a]))
    (Q := fun l => forall i, i < length l -> (forall Γ' a, VALCLOSED a -> EXP Γ' ⊢ (nth i l (VVal VNil)).[magic_ξ_2 Γ' a] -> (nth i l (VVal VNil)).[magic_ξ (S Γ') Γ' a] = (nth i l (VVal VNil)).[magic_ξ_2 Γ' a]))
    (R := fun l => forall i, i < length l -> (forall Γ' a, VALCLOSED a -> EXP Γ' ⊢ (nth i (map fst l) (VVal VNil)).[magic_ξ_2 Γ' a] -> (nth i (map fst l) (VVal VNil)).[magic_ξ (S Γ') Γ' a] = (nth i (map fst l) (VVal VNil)).[magic_ξ_2 Γ' a]) /\
(forall Γ' a, VALCLOSED a -> EXP Γ' ⊢ (nth i (map snd l) (VVal VNil)).[magic_ξ_2 Γ' a] -> (nth i (map snd l) (VVal VNil)).[magic_ξ (S Γ') Γ' a] = (nth i (map snd l) (VVal VNil)).[magic_ξ_2 Γ' a]))
    (W := fun l => forall i, i < length l -> (forall Γ' a, VALCLOSED a -> forall j, j < length (nth i (map (fst ∘ fst) l) []) -> PAT Γ' ⊢ (nth j (nth i (map (fst ∘ fst) l) []) PNil).[magic_ξ_2 Γ' a]ₚ -> (nth j (nth i (map (fst ∘ fst) l) []) PNil).[magic_ξ (S Γ') Γ' a]ₚ = (nth j (nth i (map (fst ∘ fst) l) []) PNil).[magic_ξ_2 Γ' a]ₚ ) /\
    (forall Γ' a, VALCLOSED a -> EXP Γ' ⊢ (nth i (map (snd ∘ fst) l) (VVal VNil)).[magic_ξ_2 Γ' a] -> (nth i (map (snd ∘ fst) l) (VVal VNil)).[magic_ξ (S Γ') Γ' a] = (nth i (map (snd ∘ fst) l) (VVal VNil)).[magic_ξ_2 Γ' a]) /\
(forall Γ' a, VALCLOSED a -> EXP Γ' ⊢ (nth i (map snd l) (VVal VNil)).[magic_ξ_2 Γ' a] -> (nth i (map snd l) (VVal VNil)).[magic_ξ (S Γ') Γ' a] = (nth i (map snd l) (VVal VNil)).[magic_ξ_2 Γ' a]))
    (Z := fun l => forall i, i < length l -> (forall Γ' a, VALCLOSED a -> EXP Γ' ⊢ (nth i (map snd l) (VVal VNil)).[magic_ξ_2 Γ' a] -> (nth i (map snd l) (VVal VNil)).[magic_ξ (S Γ') Γ' a] = (nth i (map snd l) (VVal VNil)).[magic_ξ_2 Γ' a]))
    (PQ := fun l => forall i, i < length l -> (forall Γ' a, VALCLOSED a -> PAT Γ' ⊢ (nth i l PNil).[magic_ξ_2 Γ' a]ₚ -> (nth i l PNil).[magic_ξ (S Γ') Γ' a]ₚ = (nth i l PNil).[magic_ξ_2 Γ' a]ₚ))
    (PR := fun l => forall i, i < length l -> (forall Γ' a, VALCLOSED a -> PAT Γ' ⊢ (nth i (map fst l) PNil).[magic_ξ_2 Γ' a]ₚ -> (nth i (map fst l) PNil).[magic_ξ (S Γ') Γ' a]ₚ = (nth i (map fst l) PNil).[magic_ξ_2 Γ' a]ₚ) /\
      (forall Γ' a, VALCLOSED a -> PAT Γ' ⊢ (nth i (map snd l) PNil).[magic_ξ_2 Γ' a]ₚ -> (nth i (map snd l) PNil).[magic_ξ (S Γ') Γ' a]ₚ = (nth i (map snd l) PNil).[magic_ξ_2 Γ' a]ₚ))
    (PT := fun l => forall i, i < length l -> (forall Γ' a, VALCLOSED a -> PAT Γ' ⊢ (nth i (map seg_val l) PNil).[magic_ξ_2 Γ' a]ₚ -> (nth i (map seg_val l) PNil).[magic_ξ (S Γ') Γ' a]ₚ = (nth i (map seg_val l) PNil).[magic_ξ_2 Γ' a]ₚ) /\
      (forall Γ' a, VALCLOSED a -> VAL Γ' ⊢ (nth i (map seg_size l) VNil).[magic_ξ_2 Γ' a]ᵥ -> (nth i (map seg_size l) VNil).[magic_ξ (S Γ') Γ' a]ᵥ = (nth i (map seg_size l) VNil).[magic_ξ_2 Γ' a]ᵥ))
    .
    * intros e IH Γ' a Ha Hscope. simpl. f_equal. inv Hscope. now apply IH.
    * intros e IH Γ' a Ha Hscope. simpl. f_equal. inv Hscope. now apply IH.
    (* Val *)
    * intros. simpl. reflexivity.
    * intros. simpl. reflexivity.
    * intros. simpl. reflexivity.
    * intros hd IHhd tl IHtl Γ' a Ha Hscope. simpl. inv Hscope. f_equal.
      - now apply IHhd.
      - now apply IHtl.
    * intros l IH Γ' a Ha Hscope. inv Hscope. simpl. f_equal. rewrite length_map in *.
      apply mapeq_if_ntheq with (d := VNil). intros i Hi.
      do 2 rewrite map_nth with (d := VNil).
      apply (IH i Hi Γ' a Ha). rewrite <- map_nth. auto.
    * intros l IH Γ' a Ha Hscope. inv Hscope.
      rename select (forall i, _ -> VAL _ ⊢ nth i (map fst _) _) into Hfst.
      rename select (forall i, _ -> VAL _ ⊢ nth i (map snd _) _) into Hsnd.
      simpl. rewrite length_map, map_map in *. f_equal.
      apply mapeq_if_ntheq with (d := (VNil, VNil)). intros i Hi.
      specialize (Hfst i Hi). specialize (Hsnd i Hi).
      specialize (IH i Hi) as [IHfst IHsnd].
      repeat rewrite map_nth with (d := (VNil, VNil)) in *.
      destruct nth; cbn in *.
      now rewrite (IHfst Γ' a Ha Hfst), (IHsnd Γ' a Ha Hsnd).
    * intros n Γ' a Ha Hscope. simpl in *. unfold magic_ξ_2, magic_ξ, idsubst in *.
      destruct Compare_dec.lt_dec.
      - inv Hscope. destruct Compare_dec.lt_dec.
        + reflexivity.
        + lia.
      - destruct Compare_dec.lt_dec.
        + destruct Nat.eq_dec.
          ** reflexivity.
          ** lia.
        + destruct Nat.eq_dec.
          ** lia.
          ** inv Hscope. lia.
    * intros [n ar] Γ' a Ha Hscope. simpl in *. unfold magic_ξ_2, magic_ξ, idsubst in *.
      destruct Compare_dec.lt_dec.
      - inv Hscope. destruct Compare_dec.lt_dec.
        + reflexivity.
        + lia.
      - destruct Compare_dec.lt_dec.
        + destruct Nat.eq_dec.
          ** reflexivity.
          ** lia.
        + destruct Nat.eq_dec.
          ** lia.
          ** inv Hscope. simpl in *. lia.
    * intros ext IHext id vl e IHe Γ' a Ha Hscope. simpl in *. inv Hscope.
      rename select (forall i, _ -> EXP _ ⊢ _) into Hext.
      rename select (EXP _ ⊢ _) into He.
      rewrite length_map, map_map in *.
      rewrite upn_magic_2, closed_ignores_ren_val in He; auto.
      apply IHe in He; auto. f_equal.
      - clear He. apply mapeq_if_ntheq with (d := (0, 0, ˝VNil)). intros i Hi.
        specialize (Hext i Hi). specialize (IHext i Hi).
        repeat rewrite map_nth with (d := (0, 0, ˝VNil)) in *.
        destruct nth as [[id' vl'] x]; cbn in *.
        rewrite upn_magic_2 in *. rewrite upn_magic.
        rewrite closed_ignores_ren_val in *; auto.
        apply IHext in Hext; auto.
        replace (length ext + vl' + S Γ') with (S (length ext + vl' + Γ')) by lia.
        now rewrite Hext.
      - rewrite upn_magic, upn_magic_2, closed_ignores_ren_val; auto.
        now replace (length ext + vl + S Γ') with (S (length ext + vl + Γ')) by lia.
    * intros. simpl. reflexivity.
    (* Exp *) 
    * intros vl e IH Γ' a Ha Hscope. simpl. inv Hscope. f_equal.
      rewrite upn_magic_2 in *. rewrite upn_magic.
      rewrite closed_ignores_ren_val in *; auto.
      rewrite <- plus_n_Sm. now apply IH.
    * intros el IH Γ' a Ha Hscope. inv Hscope. simpl. f_equal. rewrite length_map in *.
      apply mapeq_if_ntheq with (d := ˝VNil). intros i Hi.
      do 2 rewrite map_nth with (d := ˝VNil).
      apply (IH i Hi Γ' a Ha). rewrite <- map_nth. auto.
    * intros hd IHhd tl IHtl Γ' a Ha Hscope. simpl. inv Hscope. f_equal.
      - now apply IHhd.
      - now apply IHtl.
    * intros l IH Γ' a Ha Hscope. inv Hscope. simpl. f_equal. rewrite length_map in *.
      apply mapeq_if_ntheq with (d := ˝VNil). intros i Hi.
      do 2 rewrite map_nth with (d := ˝VNil).
      apply (IH i Hi Γ' a Ha). rewrite <- map_nth. auto.
    * intros l IH Γ' a Ha Hscope. inv Hscope.
      rename select (forall i, _ -> EXP _ ⊢ nth i (map fst _) _) into Hfst.
      rename select (forall i, _ -> EXP _ ⊢ nth i (map snd _) _) into Hsnd.
      simpl. rewrite length_map, map_map in *. f_equal.
      apply mapeq_if_ntheq with (d := (˝VNil, ˝VNil)). intros i Hi.
      specialize (Hfst i Hi). specialize (Hsnd i Hi).
      specialize (IH i Hi) as [IHfst IHsnd].
      repeat rewrite map_nth with (d := (˝VNil, ˝VNil)) in *.
      destruct nth; cbn in *.
      now rewrite (IHfst Γ' a Ha Hfst), (IHsnd Γ' a Ha Hsnd).
    * intros m f l IHm IHf IHl Γ' a Ha Hscope. inv Hscope. simpl. f_equal.
      - now apply IHm.
      - now apply IHf.
      - rewrite length_map in *.
        apply mapeq_if_ntheq with (d := ˝VNil). intros i Hi.
        do 2 rewrite map_nth with (d := ˝VNil).
        apply (IHl i Hi Γ' a Ha). rewrite <- map_nth. auto.
    * intros f l IH Γ' a Ha Hscope. inv Hscope. simpl. f_equal. rewrite length_map in *.
      apply mapeq_if_ntheq with (d := ˝VNil). intros i Hi.
      do 2 rewrite map_nth with (d := ˝VNil).
      apply (IH i Hi Γ' a Ha). rewrite <- map_nth. auto.
    * intros e IHe l IHl Γ' a Ha Hscope. inv Hscope. simpl. f_equal.
      - now apply IHe.
      - rewrite length_map in *.
        apply mapeq_if_ntheq with (d := ˝VNil). intros i Hi.
        do 2 rewrite map_nth with (d := ˝VNil).
        apply (IHl i Hi Γ' a Ha). rewrite <- map_nth. auto.
    * intros e IHe l IHl Γ' a Ha Hscope. inv Hscope.
      rename select (forall i, _ -> EXP _ ⊢ nth i (map (snd ∘ fst) _) _) into Hguard.
      rename select (forall i, _ -> EXP _ ⊢ nth i (map snd _) _) into Hbody.
      rename select (forall i, _ -> forall j, _) into Hpats.
      rewrite length_map in *. simpl. f_equal.
      - now apply IHe.
      - clear -Ha IHl Hguard Hbody Hpats.
        apply mapeq_if_ntheq with (d := (nil, ˝VNil, ˝VNil)). intros i Hi.
        specialize (Hguard i Hi). specialize (Hbody i Hi). specialize (Hpats i Hi).
        specialize (IHl i Hi) as [IHpats [IHguard IHbody]].
        do 2 rewrite map_map in *.
        repeat rewrite map_nth with (d := (nil, ˝VNil, ˝VNil)) in *.
        destruct nth as [[pl guard] body]; cbn in *.
        rewrite upn_magic_2 in *. rewrite upn_magic.
        rewrite closed_ignores_ren_val in *; auto.
        rewrite PatListVars_subst in *.
        apply IHguard in Hguard; auto. apply IHbody in Hbody; auto. rewrite <- plus_n_Sm.
        rewrite Hguard, Hbody. f_equal. f_equal.
        (* patterns *)
        apply mapeq_if_ntheq with (d := PNil). intros j Hj.
        rewrite length_map in *.
        specialize (Hpats j Hj). specialize (IHpats Γ' a Ha j Hj).
        setoid_rewrite map_nth with (d := PNil) in Hpats.
        setoid_rewrite map_nth with (d := PNil).
        by apply IHpats in Hpats.
    * intros l e1 IHe1 e2 IHe2 Γ' a Ha Hscope. simpl. inv Hscope.
      rewrite upn_magic_2 in *. rewrite upn_magic.
      rewrite closed_ignores_ren_val in *; auto.
      rewrite <- plus_n_Sm. f_equal.
      - now apply IHe1.
      - now apply IHe2.
    * intros e1 IHe1 e2 IHe2 Γ' a Ha Hscope. simpl. inv Hscope. f_equal.
      - now apply IHe1.
      - now apply IHe2.
    * intros l e IHe IHl Γ' a Ha Hscope. inv Hscope.
      rename select (forall i, _ -> EXP _ ⊢ _) into Hl.
      rewrite length_map, map_map in *. simpl. f_equal.
      - clear IHe. apply mapeq_if_ntheq with (d := (0, ˝VNil)). intros i Hi.
        specialize (Hl i Hi). specialize (IHl i Hi).
        repeat rewrite map_nth with (d := (0, ˝VNil)) in *.
        destruct nth as [n x]. simpl in *.
        rewrite upn_magic_2 in *. rewrite upn_magic.
        rewrite closed_ignores_ren_val in *; auto.
        apply IHl in Hl; auto. now rewrite <- plus_n_Sm, Hl.
      - clear Hl IHl.
        rewrite upn_magic_2 in *. rewrite upn_magic.
        rewrite closed_ignores_ren_val in *; auto.
        rewrite <- plus_n_Sm. now apply IHe.
    * intros e1 IHe1 vl1 e2 IHe2 vl2 e3 IHe3 Γ' a Ha Hscope. simpl. inv Hscope.
      do 2 rewrite upn_magic.
      do 2 rewrite <- plus_n_Sm. do 2 rewrite upn_magic_2 in *.
      do 2 rewrite closed_ignores_ren_val in *; auto. f_equal.
      - now apply IHe1.
      - now apply IHe2.
      - now apply IHe3.
    * intros l IH Γ' a Ha Hscope. inv Hscope. simpl. f_equal. rewrite length_map in *.
      apply mapeq_if_ntheq with (d := ˝VNil). intros i Hi.
      do 2 rewrite map_nth with (d := ˝VNil).
      apply (IH i Hi Γ' a Ha). rewrite <- map_nth. auto.
    * intros seg IHval IHsize Γ' a Ha Hscope. simpl. destruct seg. inv Hscope; simpl in *.
      f_equal. f_equal.
      - now apply IHval.
      - now apply IHsize.
    (* Patterns *)
    * intros. simpl. reflexivity.
    * intros. simpl. reflexivity.
    * intros. simpl. reflexivity.
    * intros hd IHhd tl IHtl Γ' a Ha Hscope. simpl. inv Hscope. f_equal.
      - now apply IHhd.
      - now apply IHtl.
    * intros l IH Γ' a Ha Hscope. inv Hscope. simpl. f_equal. rewrite length_map in *.
      apply mapeq_if_ntheq with (d := PNil). intros i Hi.
      do 2 rewrite map_nth with (d := PNil).
      apply (IH i Hi Γ' a Ha). rewrite <- map_nth. auto.
    * intros l IH Γ' a Ha Hscope. inv Hscope.
      rename select (forall i, _ -> PAT _ ⊢ nth i (map fst _) _) into Hfst.
      rename select (forall i, _ -> PAT _ ⊢ nth i (map snd _) _) into Hsnd.
      simpl. rewrite length_map, map_map in *. f_equal.
      apply mapeq_if_ntheq with (d := (PNil, PNil)). intros i Hi.
      specialize (Hfst i Hi). specialize (Hsnd i Hi).
      specialize (IH i Hi) as [IHfst IHsnd].
      repeat rewrite map_nth with (d := (PNil, PNil)) in *.
      destruct nth; cbn in *.
      now rewrite (IHfst Γ' a Ha Hfst), (IHsnd Γ' a Ha Hsnd).
    * intros l IH Γ' a Ha Hscope. inv Hscope.
      rename select (forall i, _ -> PAT _ ⊢ _) into Hval.
      rename select (forall i, _ -> VAL _ ⊢ _) into Hsize.
      simpl. rewrite length_map, map_map in *. f_equal.
      apply mapeq_if_ntheq with (d := default_segment). intros i Hi.
      specialize (Hval i Hi). specialize (Hsize i Hi).
      specialize (IH i Hi) as [IHval IHsize].
      repeat rewrite map_nth with (d := default_segment) in *.
      destruct nth; cbn in *.
      now rewrite (IHval Γ' a Ha Hval), (IHsize Γ' a Ha Hsize).
    (* Lists *)
    * intros i Hi. inversion Hi.
    * intros e IHe el IHel i Hi. destruct i as [|i].
      - simpl. apply IHe.
      - simpl in *. apply IHel. lia.
    * intros i Hi. inversion Hi.
    * intros v IHv vl IHvl i Hi. destruct i as [|i].
      - simpl. apply IHv.
      - simpl in *. apply IHvl. lia.
    * intros i Hi. inversion Hi.
    * intros e1 IHe1 e2 IHe2 el IHel i Hi. destruct i as [|i].
      - simpl. split.
        + apply IHe1.
        + apply IHe2.
      - simpl in *. apply IHel. lia.
    * intros i Hi. inversion Hi.
    * intros v1 IHv1 v2 IHv2 vl IHvl i Hi. destruct i as [|i].
      - simpl. split.
        + apply IHv1.
        + apply IHv2.
      - simpl in *. apply IHvl. lia.
    * intros i Hi. inversion Hi.
    * intros n m e IHe el IHel i Hi. destruct i as [|i].
      - simpl. apply IHe.
      - simpl in *. apply IHel. lia.
    * intros i Hi. inversion Hi.
    * intros pl IHpl e1 IHe1 e2 IHe2 lv IHlv i Hi. destruct i as [|i].
      - simpl. split; [|split].
        + intros Γ' a Ha j Hj Hscope. now apply (IHpl j Hj Γ' a Ha).
        + apply IHe1.
        + apply IHe2.
      - simpl in *. apply IHlv. lia.
    * intros i Hi. inversion Hi.
    * intros n e IHe el IHel i Hi. destruct i as [|i].
      - simpl. apply IHe.
      - simpl in *. apply IHel. lia.
    * intros i Hi. inversion Hi.
    * intros p IHp pl IHpl i Hi. destruct i as [|i].
      - simpl. apply IHp.
      - simpl in *. apply IHpl. lia.
    * intros i Hi. inversion Hi.
    * intros p1 IHp1 p2 IHp2 pl IHpl i Hi. destruct i as [|i].
      - simpl. split.
        + apply IHp1.
        + apply IHp2.
      - simpl in *. apply IHpl. lia.
    * intros i Hi. inversion Hi.
    * intros seg IHval IHsize l IHl i Hi. destruct i as [|i].
      - simpl. split.
        + apply IHval.
        + apply IHsize.
      - simpl in *. apply IHl. lia.
  Qed.

  Lemma magic_ξ_magic_ξ_2_closed : 
      (forall e a, VALCLOSED a -> EXPCLOSED e.[ a /] ->
      e.[magic_ξ 1 0 a] = e.[a /]) /\
      (forall e a, VALCLOSED a -> NVALCLOSED e.[ a /]ₑ ->
      e.[magic_ξ 1 0 a]ₑ = e.[a /]ₑ) /\
      (forall e a, VALCLOSED a -> VALCLOSED e.[ a /]ᵥ ->
      e.[magic_ξ 1 0 a]ᵥ = e.[a /]ᵥ)/\
      (forall p a, VALCLOSED a -> PATCLOSED p.[ a /]ₚ ->
      p.[magic_ξ 1 0 a]ₚ = p.[a /]ₚ).
  Proof.
    split. 2: split. 3: split. all: intros.
    * rewrite <- magic_const, (proj1 magic_ξ_magic_ξ_2); auto.
      now rewrite magic_const.
    * rewrite <- magic_const, (proj1 (proj2 magic_ξ_magic_ξ_2)); auto.
      now rewrite magic_const.
    * rewrite <- magic_const, (proj1 (proj2 (proj2 magic_ξ_magic_ξ_2))); auto.
      now rewrite magic_const.
    * rewrite <- magic_const, (proj2 (proj2 (proj2 magic_ξ_magic_ξ_2))); auto.
      now rewrite magic_const.
  Qed.

  Lemma sub_implies_scope_exp_1 : forall e a,
    VALCLOSED a ->
    EXPCLOSED e.[ a /] ->
    EXP 1 ⊢ e.
  Proof.
    intros. eapply magic_ξ_implies_scope. eassumption.
    pose proof magic_ξ_magic_ξ_2_closed as [HH [_ _]].
    now rewrite HH.
  Qed.

  Lemma sub_implies_scope_val_1 : forall e a,
    VALCLOSED a ->
    VALCLOSED e.[ a /]ᵥ ->
    VAL 1 ⊢ e.
  Proof.
    intros e a Ha Hcl. eapply magic_ξ_implies_scope. exact Ha. (* do NOT use eassumption here *)
    pose proof magic_ξ_magic_ξ_2_closed as [_ [_ [HH _]]].
    now rewrite HH.
  Qed.

  Lemma sub_implies_scope_nval_1 : forall e a,
    VALCLOSED a ->
    NVALCLOSED e.[ a /]ₑ ->
    NVAL 1 ⊢ e.
  Proof.
    intros. eapply magic_ξ_implies_scope. eassumption.
    pose proof magic_ξ_magic_ξ_2_closed as [_ [HH _]].
    now rewrite HH.
  Qed.

  Lemma sub_implies_scope_pat_1 : forall p a,
    VALCLOSED a ->
    PATCLOSED p.[ a /]ₚ ->
    PAT 1 ⊢ p.
  Proof.
    intros. eapply magic_ξ_implies_scope. eassumption.
    pose proof magic_ξ_magic_ξ_2_closed as [_ [_ [_ HH]]].
    now rewrite HH.
  Qed.

  (* NOTE: this only holds for EXPCLOSED e.[list_subst vl idsubst], it
     cannot be generalized to EXP Γ ⊢ e.[list_subst vl idsubst]!!! *)
  Corollary subst_implies_list_scope :
    forall vl e, Forall (fun v => VALCLOSED v) vl ->
    EXPCLOSED e.[list_subst vl idsubst] ->
    EXP length vl ⊢ e.
  Proof.
    induction vl as [vl IH] using list_length_ind.
    destruct (length vl) as [|n] eqn:P; simpl; intros e Hall Hcl.
    * apply length_zero_iff_nil in P. subst. now rewrite idsubst_is_id_exp in Hcl.
    * destruct (exists_last (l := vl) ltac:(intros ->; discriminate P)) as [l [x EQ]]. subst.
      apply Forall_app in Hall as [Hl Hx]. apply Forall_inv in Hx.
      rewrite list_subst_app_2 in Hcl; auto. rewrite <- subst_comp_exp in Hcl.
      cbn in Hcl.
      apply IH in Hcl; auto. 2: rewrite length_app in P; simpl in P; lia.
      rewrite <- magic_const_ind in Hcl. rewrite closed_ignores_ren_val in Hcl; auto.
      rewrite <- (proj1 magic_ξ_magic_ξ_2) in Hcl; auto.
      replace n with (length l) . 2: {
        rewrite length_app in P; simpl in P. lia.
      }
      eapply (proj1 magic_ξ_implies_scope); eassumption.
  Qed.

End SUB_IMPLIES_SCOPE.

Add Search Blacklist "SUB_IMPLIES_SCOPE".

Definition subst_implies_scope_exp := SUB_IMPLIES_SCOPE.sub_implies_scope_exp.
Definition subst_implies_scope_val := SUB_IMPLIES_SCOPE.sub_implies_scope_val.
Definition subst_implies_scope_nval := SUB_IMPLIES_SCOPE.sub_implies_scope_nval.
Definition subst_implies_scope_pat := SUB_IMPLIES_SCOPE.sub_implies_scope_pat.
Definition subst_implies_scope_exp_1 := SUB_IMPLIES_SCOPE.sub_implies_scope_exp_1.
Definition subst_implies_scope_val_1 := SUB_IMPLIES_SCOPE.sub_implies_scope_val_1.
Definition subst_implies_scope_nval_1 := SUB_IMPLIES_SCOPE.sub_implies_scope_nval_1.
Definition subst_implies_scope_pat_1 := SUB_IMPLIES_SCOPE.sub_implies_scope_pat_1.
Definition subst_implies_list_scope := SUB_IMPLIES_SCOPE.subst_implies_list_scope.

Corollary upn_ignores_sub :
     (forall e Γ ξ,  EXP Γ ⊢ e -> e.[upn Γ ξ]  = e) /\
     (forall e Γ ξ, NVAL Γ ⊢ e -> e.[upn Γ ξ]ₑ = e) /\
     (forall e Γ ξ,  VAL Γ ⊢ e -> e.[upn Γ ξ]ᵥ = e) /\
     (forall p Γ ξ,  PAT Γ ⊢ p -> p.[upn Γ ξ]ₚ = p).
Proof.
  repeat split.
  all: intros; eapply Private_scoped_ignores_sub; eauto; intro; intros; apply upn_Var; auto.
Qed.

Lemma scoped_ignores_sub : forall e Γ ξ,
    EXP Γ ⊢ e -> e.[upn Γ ξ] = e.
Proof.
  intros e Γ ξ Hscope.
  eapply upn_ignores_sub in Hscope.
  eauto.
Qed.
Global Hint Resolve scoped_ignores_sub : core.

Lemma scoped_ignores_sub_val : forall e Γ ξ,
    VAL Γ ⊢ e -> e.[upn Γ ξ]ᵥ = e.
Proof.
  intros e Γ ξ Hscope.
  eapply upn_ignores_sub in Hscope.
  eauto.
Qed.

Global Hint Resolve scoped_ignores_sub_val : core.

Lemma scoped_ignores_sub_nonval : forall e Γ ξ,
    NVAL Γ ⊢ e -> e.[upn Γ ξ]ₑ = e.
Proof.
  intros e Γ ξ Hscope.
  eapply upn_ignores_sub in Hscope.
  eauto.
Qed.

Global Hint Resolve scoped_ignores_sub_nonval : core.

Lemma scoped_ignores_sub_pat : forall p Γ ξ,
    PAT Γ ⊢ p -> p.[upn Γ ξ]ₚ = p.
Proof.
  intros p Γ ξ Hscope.
  eapply upn_ignores_sub in Hscope.
  eauto.
Qed.

Global Hint Resolve scoped_ignores_sub_pat : core.

Lemma closed_sub_closed : forall v ξ,
    EXPCLOSED v -> EXPCLOSED v.[ξ].
Proof.
  intros.
  rewrite closed_ignores_sub;
    auto.
Qed.
Global Hint Resolve closed_sub_closed : core.

Lemma closed_sub_closed_val : forall v ξ,
    VALCLOSED v -> VALCLOSED v.[ξ]ᵥ.
Proof.
  intros.
  rewrite closed_ignores_sub_val;
    auto.
Qed.
Global Hint Resolve closed_sub_closed_val : core.

Lemma closed_sub_closed_nonval : forall v ξ,
    NVALCLOSED v -> NVALCLOSED v.[ξ]ₑ.
Proof.
  intros.
  rewrite closed_ignores_sub_nonval;
    auto.
Qed.
Global Hint Resolve closed_sub_closed_nonval : core.

Lemma closed_sub_closed_pat : forall v ξ,
    PATCLOSED v -> PATCLOSED v.[ξ]ₚ.
Proof.
  intros.
  rewrite closed_ignores_sub_pat;
    auto.
Qed.
Global Hint Resolve closed_sub_closed_pat : core.

Lemma scoped_list_subscoped :
  forall vals Γ ξ Γ', Forall (fun v => VAL Γ ⊢ v) vals -> SUBSCOPE Γ' ⊢ ξ ∷ Γ ->
  SUBSCOPE length vals + Γ' ⊢ list_subst vals ξ ∷ Γ.
Proof.
  induction vals as [|v vals IHvals]; intros Γ ξ Γ' Hall Hξ; simpl; auto.
  simpl. inversion Hall. intros y Hy. subst. destruct y.
  * simpl. assumption.
  * simpl. specialize (IHvals Γ ξ Γ' ltac:(auto) Hξ y). apply IHvals. lia.
Qed.

Corollary scoped_list_subscoped_eq :
  forall vals Γ ξ Γ' n,
  n = length vals ->
  Forall (fun v => VAL Γ ⊢ v) vals ->
  SUBSCOPE Γ' ⊢ ξ ∷ Γ ->
  SUBSCOPE n + Γ' ⊢ list_subst vals ξ ∷ Γ.
Proof.
  intros. subst. now apply scoped_list_subscoped.
Qed.

Lemma scoped_list_idsubst :
  forall vals Γ, Forall (fun v => VAL Γ ⊢ v) vals ->
  SUBSCOPE length vals ⊢ list_subst vals idsubst ∷ Γ.
Proof.
  induction vals as [|v vals IHvals]; intros Γ Hall. simpl.
  unfold idsubst. intros x Hx. inversion Hx.
  simpl. inversion Hall; subst. intros y Hy. destruct y.
  * simpl. assumption.
  * simpl. apply IHvals; auto. lia.
Qed.

Lemma substcomp_scoped :
  forall ξ σ Γ Δ Ω, SUBSCOPE Γ ⊢ ξ ∷ Δ -> SUBSCOPE Δ ⊢ σ ∷ Ω
->
  SUBSCOPE Γ ⊢ σ >> ξ ∷ Ω.
Proof.
  intros ξ σ Γ Δ Ω Hξ Hσ x Hx. unfold subscoped in Hξ.
  unfold ">>".
  specialize (Hξ x Hx).
  destruct (ξ x) as [v | n] eqn:D1.
  * apply -> subst_preserves_scope_val; eassumption.
  * specialize (Hσ n Hξ). auto.
Qed.

Lemma closlist_scope Γ ext :
  (forall i : nat,
  i < length ext ->
  EXP length ext + nth i (map (snd ∘ fst) ext) 0 + Γ
  ⊢ nth i (map snd ext) (˝ VNil))
  ->
  Forall (fun v : Val => VAL Γ ⊢ v) (convert_to_closlist ext).
Proof.
  intros Hext. rewrite indexed_to_forall. Unshelve. 2: exact VNil.
  intros i Hi.
  unfold convert_to_closlist in *.
  rewrite length_map in Hi. apply Hext in Hi as He.
  replace 0 with ((snd ∘ fst) (0, 0, ˝VNil)) in He by auto.
  replace (˝VNil) with (snd (0, 0, ˝VNil)) in He by auto.
  do 2 rewrite map_nth in He. simpl in He.
  rewrite nth_indep with (d' := VClos ext 0 0 (˝VNil)).
  2: now rewrite length_map.
  remember (fun '(y, e) => let '(id, vc) := y in VClos ext id vc e) as F.
  replace (VClos ext 0 0 (˝VNil)) with (F (0, 0, ˝VNil)) by (subst;auto).
  rewrite map_nth. subst.
  destruct (nth i ext (0, 0, ˝ VNil)) as [[id vl] e]; cbn in *.
  constructor; auto.
Qed.

Corollary subst_implies_scope_red : forall (r : Redex) (Γ Γ' : nat),
  (forall ξ : Substitution, SUBSCOPE Γ ⊢ ξ ∷ Γ' -> RED Γ' ⊢ r.[ξ]ᵣ) ->
  RED Γ ⊢ r.
Proof.
  intros r Γ Γ' Hsub. destruct r; try constructor.
  * eapply subst_implies_scope_exp. intros ξ Hξ. apply Hsub in Hξ. now inv Hξ.
  * induction vs as [|v vs IHvs]; constructor; auto.
    - eapply subst_implies_scope_val. intros ξ Hξ. apply Hsub in Hξ.
      inversion Hξ as [| | | ? ? Hvs]; subst. now inv Hvs.
    - apply IHvs. intros ξ Hξ. apply Hsub in Hξ.
      inversion Hξ as [| | | ? ? Hvs]; subst. constructor. now inv Hvs.
  * destruct e as [[class reason] details]. simpl in Hsub.
    constructor; eapply subst_implies_scope_val;
    intros ξ Hξ; eapply Hsub in Hξ; now inv Hξ.
Qed.

Corollary subst_preserves_scope_red : forall (Γ : nat) (r : Redex),
  RED Γ ⊢ r <->
  (forall (Γ' : nat) (ξ : Substitution),
  SUBSCOPE Γ ⊢ ξ ∷ Γ' -> RED Γ' ⊢ r.[ξ]ᵣ).
Proof.
  intros Γ r. split.
  {
    destruct r; intros Hscope Γ' ξ Hξ; destruct_redex_scopes; simpl; auto.
    * constructor. apply -> subst_preserves_scope_exp; eauto.
    * induction vs; constructor; simpl; auto.
      destruct_foralls.
      constructor.
      - eapply (proj1 (subst_preserves_scope_val _ _)); eauto.
      - assert (RED Γ' ⊢ RValSeq (map (substVal ξ) vs)) as Hrest by (apply IHvs; assumption).
        now inv Hrest.
    * constructor; apply -> subst_preserves_scope_val; eauto.
  }
  {
    intros Hsub.
    specialize (Hsub Γ idsubst ltac:(auto)). destruct r; simpl in Hsub.
    - now rewrite idsubst_is_id_exp in Hsub.
    - induction vs as [|v vs IHvs]; auto. inversion Hsub as [| | | ? ? Hvs]; subst.
      do 2 constructor; auto.
      + inversion Hvs as [|? ? Hhd Htl]; subst. now rewrite idsubst_is_id_val in Hhd.
      + inversion Hvs as [|? ? Hhd Htl]; subst.
        epose proof (IHvs ltac:(now constructor)) as Hrest. now inv Hrest.
    - destruct e as [[class reason] details]. inv Hsub. constructor; now rewrite <- idsubst_is_id_val.
    - auto.
  }
Qed.

Lemma subscoped_add_list :
  forall m ξ n, SUBSCOPE m + n ⊢ ξ ∷ 0 ->
  exists l ξ', ξ = list_subst l ξ' /\ length l = m /\
               Forall (fun v => VALCLOSED v) l /\
               SUBSCOPE n ⊢ ξ' ∷ 0.
Proof.
  induction m as [|m IHm]; intros ξ n Hξ.
  * exists nil, ξ. intuition.
  * remember (ξ 0) as v eqn:Hv. destruct v as [v | k].
    2: {
      unfold subscoped in Hξ. specialize (Hξ 0 ltac:(lia)).
      rewrite <- Hv in Hξ. lia.
    }
    remember (fun n => ξ (S n)) as newξ.
    assert (SUBSCOPE m + n ⊢ newξ ∷ 0) as Hnewξ. {
      intros x Hx. subst newξ. apply Hξ. lia.
    }
    apply IHm in Hnewξ as [l [lξ [Heq [Hlen [Hall Hlξ]]]]].
    exists (v :: l), lξ. intuition.
    - simpl. rewrite <- Heq. extensionality x.
      destruct x.
      + simpl. auto.
      + simpl. now subst newξ.
    - simpl. lia.
    - constructor; auto.
      specialize (Hξ 0 ltac:(lia)). now rewrite <- Hv in Hξ.
Qed.

Lemma varsFrom_scope :
  forall m n i,
  VAL S (i + n) ⊢ nth i (varsFrom n m) VNil.
Proof.
  induction m; intros; simpl; destruct i.
  - auto.
  - auto.
  - simpl. constructor. lia.
  - rewrite Nat.add_succ_comm. apply IHm.
Qed.

Lemma scope_repeat_var n:
  fold_right (fun (x : Pat) (y : nat) => PatVars x + y) 0
(repeat PVar n) = n.
Proof.
  induction n; simpl; auto.
Qed.

Lemma scope_repeat_var_prod n:
  fold_right (fun '(v1, v2) (y : nat) => PatVars v1 + PatVars v2 + y) 0
(repeat (PVar, PVar) n) = 2 * n.
Proof.
  induction n; simpl; auto.
  rewrite IHn. lia.
Qed.


Lemma VMap_scope_Forall :
  forall l Γ, Forall (fun '(v1,v2) => VAL Γ ⊢ v1 /\ VAL Γ ⊢ v2) l -> VAL Γ ⊢ VMap l.
Proof.
  induction l as [|[v1 v2] l IHl]; intros Γ Hall; constructor; intros i Hi.
  1-2: inv Hi.
  1-2: apply Forall_cons_iff in Hall as [[Hv1 Hv2] Hl]; apply IHl in Hl; inv Hl;
       destruct i as [|i]; simpl in *; auto with arith.
Qed.

Corollary default_subst_scope Γ v :
  VALCLOSED v ->
  SUBSCOPE Γ ⊢ default_subst v ∷ 0.
Proof.
  intro.
  unfold default_subst, subscoped. now intros.
Qed.

#[global]
Hint Resolve default_subst_scope : core.

Lemma redex_val_scope :
  forall Γ (v : Val), RED Γ ⊢ ˝v -> VAL Γ ⊢ v.
Proof.
  intros. now do 2 destruct_redex_scope.
Qed.

(** A `badarg` exception is closed, if its arguments are closed. *)
Lemma badarg_closed :
  forall (f : string) args,
    Forall (fun v => VALCLOSED v) args ->
    REDCLOSED (badarg (VTuple (VLit f :: args))).
Proof.
  intros. unfold badarg. do 2 constructor.
  apply indexed_to_forall. constructor; auto.
Qed.

(** A tuple is closed iff its elements are closed. *)
Lemma VTuple_closed :
  forall l, Forall (fun v => VALCLOSED v) l -> VALCLOSED (VTuple l).
Proof.
  intros. constructor. apply indexed_to_forall. assumption.
Qed.

Lemma VTuple_closed_inv :
  forall l, VALCLOSED (VTuple l) -> Forall (fun v => VALCLOSED v) l.
Proof.
  intros l Hcl. inv Hcl. now apply indexed_to_forall with (def := VNil).
Qed.

(** A list of `VNil`s is closed. *)
Lemma closed_Nil_many :
  forall x, Forall (fun v => VALCLOSED v) (repeat VNil x).
Proof.
  intros. induction x; constructor; auto.
Qed.

#[global]
Hint Resolve closed_Nil_many : core.


