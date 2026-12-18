(**
  In this file, we define program equivalence in Core Erlang with step-indexed
  logical relations. The developments here are based on the techniques of
  [this formalisation](https://github.com/ppaml-op3/semantics-recursive-real-ppl).
*)

From CoreErlang.FrameStack Require Export Termination.
Import ListNotations.

(** The relations below are preorders (reflexive and transitive). The
    following goal shows that a preorder together with its converse is an
    equivalence relation, thus reasoning about preorders is enough. *)
Goal forall T : Type, forall R : relation T, Reflexive R -> Transitive R ->
  let R' := fun x y => R x y /\ R y x in Reflexive R' /\ Symmetric R' /\ Transitive R'.
Proof.
  intros T R Hrefl Htrans R'. split. 2: split.
  * intro x. unfold R'. split; apply Hrefl.
  * intros x y. unfold R' in *. intros [Hxy Hyx].
    split; auto.
  * intros x y z. unfold R' in *. intros [Hxy Hyx] [Hyz Hzy]. split.
    - eapply Htrans; eauto.
    - eapply Htrans; eauto.
Qed.

(**
To ensure the well-foundedness of the mutual definitions of logical relations,
we use a trick by passing the value relation as parameter in the following
definitions, and later we use a fixpoint-combinator to express the "real"
versions.
*)
Definition exc_rel (n : nat)
                    (Vrel : forall m, m <= n -> Val -> Val -> Prop)
                    (e1 e2 : Exception) : Prop :=
match e1, e2 with
  | (class1, reason1, details1), (class2, reason2, details2)  =>
    class1 = class2 /\
    (forall m (Hmn : m <= n),
    Vrel m Hmn reason1 reason2 /\
    Vrel m Hmn details1 details2)
end.

(** Related frame stacks are closed, well-formed, and terminate for related
    value sequences, related exceptions, and `RBox` (in at most `n` steps on
    the left, in any number of steps on the right). *)
Definition frame_rel (n : nat)
                     (Vrel : forall m, m <= n -> Val -> Val -> Prop)
                     (F1 F2 : FrameStack) : Prop :=
  (FSCLOSED F1 /\ Forall FrameWf F1) /\
  (FSCLOSED F2 /\ Forall FrameWf F2) /\
  (forall m (Hmn : m <= n) (vl1 vl2 : ValSeq),
    list_biforall (Vrel m Hmn) vl1 vl2 ->
    ⟨ F1, RValSeq vl1 ⟩ m ↓ -> ⟨ F2, RValSeq vl2 ⟩ ↓)
  /\
  (forall m (Hmn : m <= n) (e1 e2 : Exception),
    exc_rel m (fun m' H => Vrel m' (Nat.le_trans _ _ _ H Hmn)) e1 e2 ->
    ⟨ F1, RExc e1 ⟩ m ↓ -> ⟨ F2, RExc e2 ⟩ ↓)
  /\
  (forall m (Hmn : m <= n), ⟨ F1, RBox ⟩ m ↓ -> ⟨ F2, RBox ⟩ ↓).

(** Related expressions are closed, and they terminate in related frame
    stacks (in at most `n` steps on the left). *)
Definition exp_rel (n : nat)
                   (Vrel : forall m, m <= n -> Val -> Val -> Prop)
                   (p1 p2 : Exp)
                 : Prop :=
  EXPCLOSED p1 /\ EXPCLOSED p2 /\
  forall m (Hmn : m <= n) F1 F2,
     frame_rel m (fun m' H => Vrel m' (Nat.le_trans _ _ _ H Hmn)) F1 F2 ->
     ⟨ F1, RExp p1 ⟩ m ↓ -> ⟨ F2, RExp p2 ⟩ ↓
.

(**
  This definition uses recursion for recursive language elements, and the
  parameter `Vrel` for functions.
  - Closures are related mainly based on their bodies: the bodies have to be
    related (for every smaller step index), when the closures are applied to
    related arguments. In addition, their arities and reference numbers (`id`)
    have to be equal (value equality, `Val_eqb`, and ordering, `Val_ltb`,
    compare closures by their reference numbers).
  - All PIDs are related (similarly to `Val_eqb`, see `Equalities.v`).
*)
Fixpoint Vrel_rec (n : nat)
                  (Vrel : forall m, m < n -> Val -> Val -> Prop)
                  (v1 v2 : Val) : Prop :=
  VALCLOSED v1 /\ VALCLOSED v2 /\
  match v1, v2 with
  | VNil, VNil => True
  | VLit l, VLit l' => l = l'
  | VPid p, VPid p' => True
  | VCons hd tl, VCons hd' tl' => Vrel_rec n Vrel hd hd' /\ Vrel_rec n Vrel tl tl'
  | VTuple l, VTuple l' =>
    (fix go l l' :=
      match l, l' with
        | [], []        => True
        | x::xs, y::ys  => Vrel_rec n Vrel x y /\ go xs ys
        | _,  _         => False
      end) l l'
  | VMap l, VMap l' => 
    (fix go l l' :=
      match l, l' with
        | [], []        => True
        | (x1,x2)::xs, (y1,y2)::ys  => Vrel_rec n Vrel x1 y1 /\
                                       Vrel_rec n Vrel x2 y2 /\
                                       go xs ys
        | _,  _         => False
      end) l l'  
  | VClos ext id vc e, VClos ext' id' vc' e' =>
    vc = vc' /\
    id = id' /\ 
    (forall m (Hmn : m < n),
     forall (vl1 vl2 : list Val),
     length vl1 = vc -> (* list_biforall restricts the length of vl2, thus
                           this is sufficient*)
     list_biforall (Vrel m Hmn) vl1 vl2 ->
     exp_rel m (fun m' H => Vrel m' (Nat.le_lt_trans _ _ _ H Hmn))
                (e.[list_subst ((convert_to_closlist ext)++vl1) idsubst])
                (e'.[list_subst ((convert_to_closlist ext')++vl2) idsubst])
   )
  | VBitstring bits1, VBitstring bits2 => bits1 = bits2
  | _, _ => False
  end.

(**
  We use `Fix` to define the final version of the logical relations.
*)
Definition Vrel : nat -> Val -> Val -> Prop :=
  Fix Wf_nat.lt_wf _ Vrel_rec.

(** The expression, frame stack and exception relations, instantiated with
    `Vrel`. *)
Definition Erel (n : nat) (e1 e2 : Exp) : Prop :=
  exp_rel n (fun m _ => Vrel m) e1 e2.

Definition Frel (n : nat) (K1 K2 : FrameStack) : Prop :=
  frame_rel n (fun m _ => Vrel m) K1 K2.

Definition Excrel (n: nat) (ex1 ex2 : Exception) : Prop :=
  exc_rel n (fun m _ => Vrel m) ex1 ex2.


(** Related frame identifiers: the same kind of identifier with related
    values. *)
Definition IRel (n : nat) (i1 i2 : FrameIdent) : Prop :=
ICLOSED i1 /\ ICLOSED i2 /\
match i1, i2 with
| IApp v, IApp v' => Vrel n v v'
| ITuple, ITuple => True
| IMap, IMap => True
| ICall m f, ICall m' f' => Vrel n m m' /\ Vrel n f f'
| IPrimOp f, IPrimOp f' => f = f'
| IValues, IValues => True
| IBin, IBin => True
| _, _ => False
end.

(* --------------------------------------------------------------- *)

(** `Vrel_rec` gives the same relation for pointwise equal parameters. This is
    needed to unfold the fixpoint combinator in the definition of `Vrel` (see
    `Vrel_Fix_eq`). *)
Lemma Vrel_rec_pointwise {n : nat} :
  forall (f g : forall m : nat, (m < n)%nat -> Val -> Val -> Prop),
    (forall (m : nat) (p : (m < n)%nat), f m p = g m p) ->
    Vrel_rec n f = Vrel_rec n g.
Proof.
  intros f g Hfg.
  extensionality v1.
  extensionality v2. generalize dependent v2.
  induction v1 using Val_ind_weakened with
    (Q := Forall (
      fun v1 => forall v2 : Val, Vrel_rec n f v1 v2 = Vrel_rec n g v1 v2
    ))
    (R := Forall (
      fun '(v11, v12) =>
        (forall v2 : Val, Vrel_rec n f v11 v2 = Vrel_rec n g v11 v2)
      /\
        (forall v2 : Val, Vrel_rec n f v12 v2 = Vrel_rec n g v12 v2)
    )); try destruct v2; unfold Vrel_rec; intros; try reflexivity.
  * f_equal. f_equal. rewrite IHv1_1, IHv1_2; reflexivity.
  * do 2 f_equal.
    generalize dependent l0. induction l; destruct l0; try reflexivity; cbn.
    destruct_foralls; unfold Vrel_rec in *; f_equal.
    - now rewrite H1.
    - clear H1. now apply IHl with (l0 := l0) in H2.
  * do 2 f_equal.
    generalize dependent l0. induction l; destruct l0; try reflexivity; cbn.
    destruct a, p.
    destruct_foralls; simpl. f_equal. 2: f_equal.
    - fold Vrel_rec in *. now rewrite (proj1 H1).
    - fold Vrel_rec in *. now rewrite (proj2 H1).
    - clear H1. now apply IHl with (l0 := l0) in H2.
  * repeat f_equal.
    extensionality m.
    extensionality Hmn.
    extensionality v1'.
    extensionality v2'.
    rewrite Hfg.
    extensionality l1.
    extensionality bif.
    f_equal.
    extensionality m'.
    extensionality Hm'.
    trivial.
  * auto.
  * auto.
  * auto.
  * auto.
Qed.

(** Unfolding equation of `Vrel`. *)
Lemma Vrel_Fix_eq : forall {n : nat} {v1 v2 : Val},
  Vrel n v1 v2
  = 
  Vrel_rec n (fun (m : nat) (_ : m < n) => Vrel m) v1 v2.
Proof.
  intros.
  unfold Vrel.
  rewrite Fix_eq by (auto using Vrel_rec_pointwise).
  trivial.
Qed.

(** Dependent induction principle for `le`, used to prove downward closure. *)
Scheme le_dep_ind := Induction for le Sort Prop.

(** `fdestruct_scopes` deconstructs the scoping hypotheses (of frames and
    redexes), and converts the indexed premises into `Forall`s. *)
Ltac fdestruct_scopes :=
  destruct_scopes;
  foralls_to_Foralls;
  destruct_foralls.

(** Downward closure: the relations hold for every smaller step index. *)
Lemma Vrel_downclosed :
  forall {n m : nat} {Hmn : m <= n} {v1 v2 : Val},
    Vrel n v1 v2 ->
    Vrel m v1 v2.
Proof.
  induction 1 using le_dep_ind;
    intros;
    eauto.
  generalize dependent v2.
  induction v1 using Val_ind_weakened with
  (Q := Forall (
    fun v1 => forall v2 : Val, Vrel (S m0) v1 v2 -> Vrel m v1 v2
  ))
  (R := Forall (
    fun '(v11, v12) =>
      (forall v2 : Val, Vrel (S m0) v11 v2 -> Vrel m v11 v2)
    /\
      (forall v2 : Val, Vrel (S m0) v12 v2 -> Vrel m v12 v2)
  )); try destruct v2; intros; intuition; try break_match_hyp; intros.
  * rewrite Vrel_Fix_eq.
    rewrite Vrel_Fix_eq in H. destruct H as [cl1 [cl2 H]].
    split. 2: split. 1-2: auto.
    simpl. simpl in H. intros.
    specialize (IHv1_1 v2_1). specialize (IHv1_2 v2_2).
    do 2 rewrite Vrel_Fix_eq in IHv1_1. do 2 rewrite Vrel_Fix_eq in IHv1_2.
    split. apply IHv1_1, H. apply IHv1_2, H.
  * rewrite Vrel_Fix_eq.
    rewrite Vrel_Fix_eq in H. simpl in *.
    intuition.
    generalize dependent l0. induction l; intros; auto.
    - destruct_foralls; destruct l0; intuition; simpl in *.
      + specialize (H4 v). do 2 rewrite Vrel_Fix_eq in H4. now apply H4.
      + apply H2; auto.
        fdestruct_scopes. constructor; now apply indexed_to_forall.
        fdestruct_scopes. constructor; now apply indexed_to_forall.
  * rewrite Vrel_Fix_eq.
    rewrite Vrel_Fix_eq in H. simpl in *.
    intuition.
    generalize dependent l0. induction l; intros; auto.
    - destruct_foralls; destruct l0; intuition; simpl in *.
      destruct a, p. intuition.
      + specialize (H2 v1). do 2 rewrite Vrel_Fix_eq in H2. now apply H2.
      + specialize (H7 v2). do 2 rewrite Vrel_Fix_eq in H7. now apply H7.
      + apply H1; auto;
        destruct_scopes.
        constructor; intros; [apply (H6 (S i) ltac:(slia))|apply (H12 (S i) ltac:(slia))].
        constructor; intros; [apply (H9 (S i) ltac:(slia))|apply (H11 (S i) ltac:(slia))].
  * rewrite Vrel_Fix_eq. rewrite Vrel_Fix_eq in H.
    unfold Vrel_rec at 1.
    unfold Vrel_rec at 1 in H. intuition.
    apply H4; auto. lia.
Qed.

Lemma Erel_downclosed :
  forall {n m : nat} {Hmn : m <= n} {e1 e2 : Exp},
    Erel n e1 e2 ->
    Erel m e1 e2.
Proof.
  intros n m Hmn e1 e2 [Hcl1 [Hcl2 Hrel]].
  split. 2: split. 1-2: assumption.
  intros k Hk F1 F2 HF Hterm. eapply (Hrel k); eauto. lia.
Qed.

Lemma Excrel_downclosed :
  forall {n m : nat} {Hmn : m <= n} {e1 e2 : Exception},
    Excrel n e1 e2 ->
    Excrel m e1 e2.
Proof.
  intros.
  unfold Excrel, exc_rel in *. destruct e1, e2, p, p0.
  split. apply H.
  intros. split; eapply Vrel_downclosed; apply H; eassumption.
  Unshelve. 1-2: lia.
Qed.

(** Related values and expressions are closed. *)
Lemma Vrel_closed : forall {n : nat} {v1 v2 : Val},
    Vrel n v1 v2 ->
    VALCLOSED v1 /\ VALCLOSED v2.
Proof.
  intros. rewrite Vrel_Fix_eq in H.
  destruct v1, v2; destruct H as [Cl1 [Cl2 H]];
  split; try contradiction.
  all: auto.
Qed.

Lemma Vrel_closed_l : forall {n : nat} {v1 v2 : Val},
    Vrel n v1 v2 ->
    VALCLOSED v1.
Proof.
  intros.
  apply Vrel_closed in H.
  intuition.
Qed.

Global Hint Resolve Vrel_closed_l : core.

Lemma Vrel_closed_r : forall {n : nat} {v1 v2 : Val},
    Vrel n v1 v2 ->
    VALCLOSED v2.
Proof.
  intros.
  apply Vrel_closed in H.
  intuition.
Qed.

Global Hint Resolve Vrel_closed_r : core.

Lemma Erel_closed : forall {n : nat} {e1 e2 : Exp},
    Erel n e1 e2 ->
    EXPCLOSED e1 /\ EXPCLOSED e2.
Proof.
  intros.
  unfold Erel, exp_rel in H.
  intuition.
Qed.

Lemma Erel_closed_l : forall {n : nat} {e1 e2 : Exp},
    Erel n e1 e2 ->
    EXPCLOSED e1.
Proof.
  intros.
  apply Erel_closed in H.
  intuition.
Qed.

Global Hint Resolve Erel_closed_l : core.

Lemma Erel_closed_r : forall {n : nat} {e1 e2 : Exp},
    Erel n e1 e2 ->
    EXPCLOSED e2.
Proof.
  intros.
  apply Erel_closed in H.
  intuition.
Qed.

Global Hint Resolve Erel_closed_r : core.

(** Related closing substitutions: `ξ₁` and `ξ₂` assign closed, pointwise
    related values to the variables in `Γ`. *)
Definition Grel (n : nat) (Γ : nat) (ξ₁ ξ₂ : Substitution) : Prop :=
  SUBSCOPE Γ ⊢ ξ₁ ∷ 0 /\ SUBSCOPE Γ ⊢ ξ₂ ∷ 0 /\
  forall x, x < Γ -> 
    match (ξ₁ x), (ξ₂ x) with
    | inl e1, inl e2 => Vrel n e1 e2
    | _, _ => False
    end.


(** Downward closure for lists of values and for closing substitutions. *)
Lemma Vrel_downclosed_list_biforall : forall vals1 vals2 m n,
  m <= n ->
  list_biforall (Vrel n) vals1 vals2 ->
  list_biforall (Vrel m) vals1 vals2.
Proof.
  intros vals1 vals2 m n Hle Hrel. induction Hrel.
  * constructor.
  * constructor.
    - eapply Vrel_downclosed. eauto.
    - assumption.
Unshelve. auto.
Qed.

Lemma Grel_downclosed :
  forall {n m : nat} {Hmn : m <= n} {Γ : nat} {ξ₁ ξ₂ : Substitution},
    Grel n Γ ξ₁ ξ₂ ->
    Grel m Γ ξ₁ ξ₂ .
Proof.
  intros n m Hmn Γ ξ₁ ξ₂ [Hscope1 [Hscope2 Hrel]].
  split. 2: split. 1-2: assumption.
  intros x Hx. specialize (Hrel x Hx).
  destruct (ξ₁ x), (ξ₂ x); try contradiction.
  by apply (Vrel_downclosed (Hmn := Hmn)).
Qed.



(** The relations of open terms: terms related by all related closing
    substitutions of their scope `Γ`. *)
Definition Vrel_open (Γ : nat) (v1 v2 : Val) :=
  forall n ξ₁ ξ₂,
  Grel n Γ ξ₁ ξ₂
->
  Vrel n (substVal ξ₁ v1) (substVal ξ₂ v2).

Definition Excrel_open (Γ : nat) (e1 e2 : Exception) :=
  forall n ξ₁ ξ₂,
  Grel n Γ ξ₁ ξ₂
->
  Excrel n e1.[ξ₁]ₑₓ e2.[ξ₂]ₑₓ.


Definition Erel_open (Γ : nat) (e1 e2 : Exp) :=
  forall n ξ₁ ξ₂,
  Grel n Γ ξ₁ ξ₂
->
  Erel n (subst ξ₁ e1) (subst ξ₂ e2).

(** Every closed value is related to itself at step index 0 (the general
    fundamental property is proved in `Compatibility.v`). *)
Theorem Vrel_fundamental_0 v :
  VALCLOSED v -> Vrel 0 v v.
Proof.
  rewrite Vrel_Fix_eq. induction v using Val_ind_weakened with
    (Q := Forall (
      fun v => VALCLOSED v -> Vrel 0 v v
    ))
    (R := Forall (
      fun '(v1, v2) =>
        (VALCLOSED v1 -> Vrel 0 v1 v1)
        /\
        (VALCLOSED v2 -> Vrel 0 v2 v2)
    )); intros; simpl; intuition.
  * destruct_scopes. now apply IHv1.
  * destruct_scopes. now apply IHv2.
  * fdestruct_scopes. induction l; auto.
    destruct_foralls. split.
    rewrite <- Vrel_Fix_eq. now apply H2. intuition.
  * destruct_scopes. induction l; auto. destruct_foralls.
    destruct a. split. 2: split.
    1-2: rewrite <- Vrel_Fix_eq; apply H2.
    1: now apply (H1 0 ltac:(slia)).
    1: now apply (H3 0 ltac:(slia)).
    apply IHl; auto; intros.
    1: now apply (H1 (S i) ltac:(slia)).
    1: now apply (H3 (S i) ltac:(slia)).
  * inv H. lia.
  * inv H. lia.
  * lia.
  * constructor; auto. intro. rewrite Vrel_Fix_eq. now apply IHv.
  * constructor; auto. split; intro; rewrite Vrel_Fix_eq.
    now apply IHv1.
    now apply IHv2.
Qed.

(** Terms related as open terms are scoped in `Γ`; for `Γ = 0`, they are
    related as closed terms. *)
Lemma Erel_open_closed : forall {Γ e1 e2},
    Erel_open Γ e1 e2 ->
    forall ξ, SUBSCOPE Γ ⊢ ξ ∷ 0 ->
              EXPCLOSED (e1.[ξ]) /\ EXPCLOSED (e2.[ξ]).
Proof.
  intros Γ e1 e2 Hrel ξ Hξ.
  apply @Erel_closed with (n:=0), Hrel.
  split. 2: split. 1-2: assumption.
  intros x Hx. specialize (Hξ x Hx).
  destruct (ξ x).
  * by apply Vrel_fundamental_0.
  * lia.
Qed.

Lemma Erel_open_scope : forall {Γ e1 e2},
    Erel_open Γ e1 e2 ->
    EXP Γ ⊢ e1 /\ EXP Γ ⊢ e2.
Proof.
  intros Γ e1 e2 Hrel.
  pose proof (Erel_open_closed Hrel) as Hcl.
  split;
  eapply (subst_implies_scope_exp); intros; apply Hcl; auto.
Qed.

Lemma Erel_open_scope_l : forall {Γ e1 e2},
    Erel_open Γ e1 e2 ->
    EXP Γ ⊢ e1.
Proof.
  intros. eapply Erel_open_scope in H. destruct H. auto.
Qed.

Global Hint Resolve Erel_open_scope_l : core.

Lemma Erel_open_scope_r : forall {Γ e1 e2},
    Erel_open Γ e1 e2 ->
    EXP Γ ⊢ e2.
Proof.
  intros. eapply Erel_open_scope in H. destruct H. auto.
Qed.

Global Hint Resolve Erel_open_scope_r : core.

Lemma Vrel_open_closed : forall {Γ v1 v2},
    Vrel_open Γ v1 v2 ->
    forall ξ, SUBSCOPE Γ ⊢ ξ ∷ 0 ->
              VALCLOSED (v1.[ξ]ᵥ) /\ VALCLOSED (v2.[ξ]ᵥ).
Proof.
  intros Γ v1 v2 Hrel ξ Hξ.
  apply @Vrel_closed with (n:=0), Hrel.
  split. 2: split. 1-2: assumption.
  intros x Hx. specialize (Hξ x Hx).
  destruct (ξ x).
  * by apply Vrel_fundamental_0.
  * lia.
Qed.

Lemma Vrel_open_scope : forall {Γ e1 e2},
    Vrel_open Γ e1 e2 ->
    VAL Γ ⊢ e1 /\ VAL Γ ⊢ e2.
Proof.
  intros Γ v1 v2 Hrel.
  pose proof (Vrel_open_closed Hrel) as Hcl.
  split;
  eapply (subst_implies_scope_val); intros; apply Hcl; auto.
Qed.

Lemma Vrel_open_scope_l : forall {Γ e1 e2},
    Vrel_open Γ e1 e2 ->
    VAL Γ ⊢ e1.
Proof.
  intros. eapply Vrel_open_scope in H. destruct H. auto.
Qed.

Global Hint Resolve Vrel_open_scope_l : core.

Lemma Vrel_open_scope_r : forall {Γ e1 e2},
    Vrel_open Γ e1 e2 ->
    VAL Γ ⊢ e2.
Proof.
  intros. eapply Vrel_open_scope in H. destruct H. auto.
Qed.

Global Hint Resolve Vrel_open_scope_r : core.

(** Downward closure and closedness of related frame stacks. *)
Lemma Frel_downclosed :
  forall {n m : nat} {Hmn : m <= n} {F1 F2 : FrameStack},
    Frel n F1 F2 ->
    Frel m F1 F2.
Proof.
  intros n m Hmn F1 F2 [HF1 [HF2 [Hval [Hexc Hbox]]]].
  split. 2: split. 1-2: assumption.
  split. 2: split.
  * intros k Hk vl1 vl2 Hvl Hterm. eapply Hval in Hterm. exact Hterm. lia. assumption.
  * intros k Hk e1 e2 He Hterm. eapply Hexc. 3: exact Hterm. lia. assumption.
  * intros k Hk Hterm. eapply Hbox. 2: exact Hterm. lia.
Qed.

Global Hint Resolve Frel_downclosed : core.

(** `downclose_Vrel` proves a `Vrel` goal from a `Vrel` hypothesis with a
    larger step index. *)
Ltac downclose_Vrel :=
  match goal with
  | [H : Vrel _ ?a ?b |- Vrel _ ?a ?b] =>
    eapply Vrel_downclosed; exact H
  end.

Lemma Frel_closed : forall {n : nat} {F1 F2 : FrameStack},
    Frel n F1 F2 ->
    FSCLOSED F1 /\ FSCLOSED F2.
Proof.
  intros.
  unfold Frel, frame_rel in H.
  intuition.
Qed.

Lemma Frel_closed_l : forall {n : nat} {F1 F2 : FrameStack},
    Frel n F1 F2 ->
    FSCLOSED F1.
Proof.
  intros.
  apply Frel_closed in H.
  intuition.
Qed.

Global Hint Resolve Frel_closed_l : core.

Lemma Frel_closed_r : forall {n : nat} {F1 F2 : FrameStack},
    Frel n F1 F2 ->
    FSCLOSED F2.
Proof.
  intros.
  apply Frel_closed in H.
  intuition.
Qed.

Global Hint Resolve Frel_closed_r : core.


(** Scoping and closedness of lists of related terms. *)
Lemma biforall_vrel_scoped : forall vals1 vals2 Γ,
  list_biforall (Vrel_open Γ) vals1 vals2 ->
  Forall (fun e => VAL Γ ⊢ e) vals1 /\ Forall (fun e => VAL Γ ⊢ e) vals2.
Proof.
  induction vals1; intros; inversion H; subst; repeat constructor.
  * eapply Vrel_open_scope_l; eauto.
  * specialize (IHvals1 _ _ H4); apply IHvals1.
  * eapply Vrel_open_scope_r; eauto.
  * eapply IHvals1; eauto.
Qed.

Lemma biforall_erel_scoped : forall vals1 vals2 Γ,
  list_biforall (Erel_open Γ) vals1 vals2 ->
  Forall (fun e => EXP Γ ⊢ e) vals1 /\ Forall (fun e => EXP Γ ⊢ e) vals2.
Proof.
  induction vals1; intros; inversion H; subst; split; constructor.
  * eapply Erel_open_scope_l; eauto.
  * specialize (IHvals1 _ _ H4); apply IHvals1.
  * eapply Erel_open_scope_r; eauto.
  * eapply IHvals1; eauto.
Qed.

Lemma biforall_vrel_closed : forall vals1 vals2 m,
  list_biforall (Vrel m) vals1 vals2 ->
  Forall (fun e => VALCLOSED e) vals1 /\ Forall (fun e => VALCLOSED e) vals2.
Proof.
  induction vals1; intros; inversion H; subst; repeat constructor.
  * eapply Vrel_closed_l; eauto.
  * specialize (IHvals1 _ _ H4); apply IHvals1.
  * eapply Vrel_closed_r; eauto.
  * eapply IHvals1; eauto.
Qed.

Lemma biforall_erel_closed : forall vals1 vals2 m,
  list_biforall (Erel m) vals1 vals2 ->
  Forall (fun e => EXPCLOSED e) vals1 /\ Forall (fun e => EXPCLOSED e) vals2.
Proof.
  induction vals1; intros; inversion H; subst; split; constructor.
  * eapply Erel_closed_l; eauto.
  * specialize (IHvals1 _ _ H4); apply IHvals1.
  * eapply Erel_closed_r; eauto.
  * eapply IHvals1; eauto.
Qed.

(** Constructing related closing substitutions: extension with related
    values, the identity (for `Γ = 0`), and lists of related values. *)
Lemma Grel_scons : forall n v1 v2 ξ₁ ξ₂ Γ,
  Grel n Γ ξ₁ ξ₂ -> Vrel n v1 v2 -> Grel n (S Γ) (v1.:ξ₁) (v2.:ξ₂).
Proof.
  intros n v1 v2 ξ₁ ξ₂ Γ Hrel Hv. split. 2: split.
  1-2: apply cons_scope; auto.
  2, 4: apply Hrel. 1-2: now apply Vrel_closed in Hv.
  intros x Hx. destruct x; simpl; auto.
  apply Hrel. lia.
Qed.

Lemma Grel_idsubst n :
  Grel n 0 idsubst idsubst.
Proof.
  split. 2: split.
  1-2: apply scope_idsubst.
  intros. lia.
Qed.

Corollary Grel_list : forall n vl1 vl2 ξ₁ ξ₂ Γ,
  Grel n Γ ξ₁ ξ₂ -> list_biforall (Vrel n) vl1 vl2 ->
  Grel n (length vl1 + Γ) (list_subst vl1 ξ₁) (list_subst vl2 ξ₂).
Proof.
  induction vl1; intros; inversion H0; subst; simpl; auto.
  apply Grel_scons; auto.
Qed.

(** The possible shapes of related values (to avoid unnecessary case
    separations); the tactic `Vrel_possibilities` destructs these cases. *)
Lemma Vrel_possibilities : forall {n v1 v2},
  Vrel n v1 v2 ->
  (v1 = VNil /\ v2 = VNil) \/
  (exists n, v1 = VLit n /\ v2 = VLit n) \/
  (exists p1 p2, v1 = VPid p1 /\ v2 = VPid p2) \/
  (exists v11 v12 v21 v22, v1 = VCons v11 v12 /\ v2 = VCons v21 v22) \/
  (exists l l', v1 = VTuple l /\ v2 = VTuple l') \/
  (exists l l', v1 = VMap l /\ v2 = VMap l') \/
  (exists ext1 ext2 id1 id2 vl1 vl2 b1 b2,
    v1 = VClos ext1 id1 vl1 b1 /\ v2 = VClos ext2 id2 vl2 b2) \/
  (exists bits, v1 = VBitstring bits /\ v2 = VBitstring bits).
Proof.
  intros; destruct v1, v2; destruct H as [? [? ?] ]; subst; try contradiction.
  * left. auto.
  * right. left. repeat eexists.
  * right. right. left. repeat eexists.
  * right. right. right. left. repeat eexists.
  * right. right. right. right. left. repeat eexists.
  * right. right. right. right. right. left. repeat eexists.
  * right. right. right. right. right. right. left. repeat eexists.
  * right. right. right. right. right. right. right. repeat eexists.
Qed.

Ltac Vrel_possibilities H0 :=
  let H0' := fresh "H" in
  apply Vrel_possibilities in H0 as H0'; intuition; destruct_hyps; subst.


(** Composing related closing substitutions with lists of related values. *)
Lemma Grel_list_subst m vl' Γ ξ₁ ξ₂:
  forall vl1 vl2,
  list_biforall (Vrel m) vl1 vl2 ->
  Grel m Γ ξ₁ ξ₂ ->
  length vl1 = vl' ->
  Grel m (vl' + Γ) (list_subst vl1 idsubst >> upn vl' ξ₁)
  (list_subst vl2 idsubst >> upn vl' ξ₂).
Proof.
  intros vl1 vl2 Hvl Hrel Hlen.
  split. 2: split.
  1-2: eapply substcomp_scoped.
  1,3: apply upn_scope; now apply Hrel.
  1-2: apply scoped_list_subscoped_eq; auto.
  all: apply biforall_length in Hvl as HB.
  2: lia.
  {
    rewrite indexed_to_forall; intros i Hi.
    eapply biforall_forall with (i := i) in Hvl. 2: lia.
    apply Vrel_closed_l in Hvl. eassumption.
  }
  {
    rewrite indexed_to_forall; intros i Hi.
    eapply biforall_forall with (i := i) in Hvl.
    2: lia.
    apply Vrel_closed_r in Hvl. eassumption.
  }
  intros x Hx.
  assert (x < vl' \/ x >= vl') as [LT | LT] by lia.
  {
    rewrite substcomp_list_eq, substcomp_list_eq. 2-3: lia.
    do 2 rewrite substcomp_id_l.
    rewrite list_subst_lt, list_subst_lt. 2-3: lia.
    eapply biforall_forall with (i := x) in Hvl. eassumption.
    lia.
  }
  {
    rewrite substcomp_list_eq, substcomp_list_eq. 2-3: lia.
    do 2 rewrite substcomp_id_l.
    rewrite list_subst_ge, list_subst_ge. 2-3: lia.
    destruct Hrel as [_ [_ Hrel]].
    rewrite HB. apply Hrel. lia.
  }
  Unshelve. all: exact VNil.
Qed.

(** The relation of redexes (closed and open), similarly to `Erel`. *)
Definition Rrel (n : nat) (r1 r2 : Redex) :=
  REDCLOSED r1 /\ REDCLOSED r2 /\
  forall m (Hmn : m <= n) F1 F2, Frel m F1 F2 ->
    ⟨ F1, r1 ⟩ m ↓ -> ⟨ F2, r2 ⟩ ↓.

Definition Rrel_open (Γ : nat) (r1 r2 : Redex) :=
  forall (n : nat) (ξ₁ ξ₂ : Substitution),
  Grel n Γ ξ₁ ξ₂ -> Rrel n r1.[ξ₁]ᵣ r2.[ξ₂]ᵣ.

(** Downward closure of `Rrel`. *)
Theorem Rrel_downclosed :
  forall n r1 r2, Rrel n r1 r2 -> forall m, m <= n -> Rrel m r1 r2.
Proof.
  intros n r1 r2 [Hcl1 [Hcl2 Hrel]] m Hmn. split. 2: split.
  1-2: auto.
  intros k Hk F1 F2 HF Hterm. eapply Hrel. 3: exact Hterm. lia. eapply Frel_downclosed. eassumption.
  Unshelve. lia.
Qed.

(** Induction principle for related values, following their structure.
    The step index `m` is a parameter (it comes before the motive), thus
    `induction H using Vrel_ind` does not try to clear it. *)
Lemma Vrel_ind :
  forall m (P : Val -> Val -> Prop)
  (HNil : P VNil VNil)
  (HLit : forall l, P (VLit l) (VLit l))
  (HPid : forall p1 p2, P (VPid p1) (VPid p2))
  (HClos : forall ext ident vl e ext' ident' e', P (VClos ext ident vl e) (VClos ext' ident' vl e'))
  (HCons : forall v1 v2 v1' v2', P v1 v1' -> P v2 v2' -> P (VCons v1 v2) (VCons v1' v2'))
  (HTuple : forall l l', list_biforall P l l' -> P (VTuple l) (VTuple l'))
  (HMap : forall l l', list_biforall (fun '(a, b) '(a', b') => P a a' /\ P b b') l l' -> P (VMap l) (VMap l'))
  (HBitstring : forall bits, P (VBitstring bits) (VBitstring bits)),
  forall v1 v2 (IH: Vrel m v1 v2),
  P v1 v2.
Proof.
  intros ? ? ? ? ? ? ? ? ? ?. valinduction; try destruct v2; intros.
  all: try rewrite Vrel_Fix_eq in IH.
  all: try destruct IH as [IHv1 [IHv2 IH]]; try inv IH; auto.
  all: try destruct_hyps; try contradiction.
  * rewrite <- Vrel_Fix_eq in H. rewrite <- Vrel_Fix_eq in H0.
    apply IHv1_1 in H; auto.
  * apply HTuple. generalize dependent l0. induction l; destruct l0; intros; try contradiction; constructor.
    - inv IHv1. apply H4; auto. destruct H1. now rewrite Vrel_Fix_eq.
    - destruct H1. apply IHl; auto.
      now inv IHv1.
      all: inv H0; inv H; constructor; intros.
      1: apply (H4 (S i)); slia.
      1: apply (H5 (S i)); slia.
  * apply HMap. generalize dependent l0. induction l; destruct l0; try destruct a; try destruct p;
    intros; try contradiction; constructor.
    - inv IHv1. inv H4. split.
      + apply H2; auto. destruct H1. now rewrite Vrel_Fix_eq.
      + apply H3; auto. destruct H1. now rewrite Vrel_Fix_eq.
    - destruct H1 as [H1_1 [H1_2 H1]]. apply IHl; auto.
      now inv IHv1.
      all: inv H0; inv H; constructor; intros.
      1: apply (H2 (S i)); slia.
      1: apply (H6 (S i)); slia.
      1: apply (H3 (S i)); slia.
      1: apply (H5 (S i)); slia.
Qed.

(** The relation of patterns: patterns of the same structure, whose binary
    segments have related sizes (by `vrel`) and the same specifiers. It is
    parametrised by the value relation, and instantiated with `Vrel` in
    `Prel`. *)
Fixpoint Prel_rec (vrel : nat -> Val -> Val -> Prop) (n : nat) (p1 p2 : Pat) :=
  match p1, p2 with
  | PBin l1, PBin l2 =>
    (fix go l1 l2 :=
      match l1, l2 with
      | [], [] => True
      | seg1::l1, seg2::l2 => Prel_rec vrel n (seg_val seg1) (seg_val seg2) /\
                              vrel n (seg_size seg1) (seg_size seg2) /\
                              seg_unit seg1 = seg_unit seg2 /\
                              seg_type seg1 = seg_type seg2 /\
                              seg_sign seg1 = seg_sign seg2 /\
                              seg_endian seg1 = seg_endian seg2 /\
                              go l1 l2
      | _, _ => False
      end
    ) l1 l2
  | PTuple l1, PTuple l2       =>
    (fix go l1 l2 :=
      match l1, l2 with
      | [], [] => True
      | p1::l1, p2::l2 => Prel_rec vrel n p1 p2 /\ go l1 l2
      | _, _ => False
      end
    ) l1 l2
  | PCons p1 p2, PCons p1' p2' =>
    Prel_rec vrel n p1 p1' /\ Prel_rec vrel n p2 p2'
  | PMap l1, PMap l2           =>
    (fix go l1 l2 :=
      match l1, l2 with
      | [], [] => True
      | (p1k, p1v)::l1, (p2k, p2v)::l2 => Prel_rec vrel n p1k p2k /\ Prel_rec vrel n p1v p2v /\ go l1 l2
      | _, _ => False
      end
    ) l1 l2
  | _, _ => p1 = p2
  end.

Definition Prel := Prel_rec Vrel.

Definition Prel_open (Γ : nat) (p1 p2 : Pat) :=
  forall (n : nat) (ξ₁ ξ₂ : Substitution), Grel n Γ ξ₁ ξ₂ → Prel n p1.[ξ₁]ₚ p2.[ξ₂]ₚ.

(** Closedness and scoping of related patterns. *)
Lemma Prel_closed :
  forall n p1 p2, Prel n p1 p2 -> PATCLOSED p1 /\ PATCLOSED p2.
Proof.
  intros n. induction p1 using Pat_ind_weakened with
            (Q := Forall (fun p => forall p2, Prel n p p2 -> PATCLOSED p /\ PATCLOSED p2))
            (R := Forall (PBoth (fun p => forall p2, Prel n p p2 -> PATCLOSED p /\ PATCLOSED p2)))
            (T := Forall (fun seg => forall p2, Prel n (seg_val seg) p2 -> PATCLOSED (seg_val seg) /\ PATCLOSED p2))
    .
  8-13: by constructor.
  all: intro p2; destruct p2; intros H; simpl in H; try congruence.
  1-3: by split; constructor.
  * destruct H as [H1 H2].
    apply IHp1_1 in H1.
    apply IHp1_2 in H2.
    destruct_and!. split; scope_solver.
  * assert (Forall (PatScoped 0) l /\ Forall (PatScoped 0) l0) as [X1 X2]. {
      revert l0 H.
      induction l; destruct l0; intros H; simpl in H; try contradiction.
      * by split.
      * destruct H. inv IHp1.
        apply IHl in H0. 2: assumption. apply H3 in H.
        clear - H H0. destruct_and!. split; by constructor.
    }
    split; constructor; by apply indexed_to_forall.
  * assert (Forall (PBoth (PatScoped 0)) l /\ Forall (PBoth (PatScoped 0)) l0) as [X1 X2]. {
      revert l0 H.
      induction l; destruct l0; try destruct a; intros H; simpl in H; try contradiction.
      * by split.
      * destruct p.
        destruct H as [H_1 [H_2 H_3]]. inv IHp1. destruct H1 as [IH1 IH2].
        apply IHl in H_3. 2: assumption. apply IH1 in H_1. apply IH2 in H_2.
        clear - H_1 H_2 H_3. destruct_and!. split; by constructor.
    }
    split; constructor; rewrite indexed_to_forall in X1, X2; intros i Hl;
      try specialize (X1 _ Hl) as [X1_1 X1_2];
      try specialize (X2 _ Hl) as [X2_1 X2_2];
      rewrite map_nth with (d := (PNil, PNil)); eassumption.
    Unshelve. all: exact (PNil, PNil).
  * assert (Forall (fun seg => PATCLOSED (seg_val seg) /\ VALCLOSED (seg_size seg)) l
         /\ Forall (fun seg => PATCLOSED (seg_val seg) /\ VALCLOSED (seg_size seg)) segments) as [X1 X2]. {
      revert segments H.
      induction l; destruct segments; try destruct a; intros H; simpl in H; try contradiction.
      * by split.
      * destruct s; simpl in *.
        destruct H as [H_1 [H_2 [_ [_ [_ [_ H_3]]]]]]. inv IHp1.
        apply IHl in H_3. 2: assumption. apply H1 in H_1.
        apply Vrel_closed in H_2.
        clear - H_1 H_2 H_3. destruct_and!. split; by constructor.
    }
    split; constructor; rewrite indexed_to_forall in X1, X2; intros i Hl;
      try specialize (X1 _ Hl) as [X1_1 X1_2];
      try specialize (X2 _ Hl) as [X2_1 X2_2];
      rewrite map_nth with (d := default_segment); eassumption.
    Unshelve. all: exact default_segment.
Qed.

Corollary Prel_closed_l :
  forall n p1 p2, Prel n p1 p2 -> PATCLOSED p1.
Proof.
  intros. by apply Prel_closed in H as [].
Qed.

Global Hint Resolve Prel_closed_l : core.


Corollary Prel_closed_r :
  forall n p1 p2, Prel n p1 p2 -> PATCLOSED p2.
Proof.
  intros. by apply Prel_closed in H as [].
Qed.

Global Hint Resolve Prel_closed_r : core.

Lemma Prel_open_closed :
  forall {Γ p1 p2}, Prel_open Γ p1 p2 ->
  forall ξ, SUBSCOPE Γ ⊢ ξ ∷ 0 -> PATCLOSED (p1.[ξ]ₚ) /\ PATCLOSED (p2.[ξ]ₚ).
Proof.
  intros Γ p1 p2 Hrel ξ Hξ.
  apply Prel_closed with (n := 0), Hrel.
  split. 2: split. 1-2: assumption.
  intros x Hx. specialize (Hξ x Hx).
  destruct (ξ x).
  * by apply Vrel_fundamental_0.
  * lia.
Qed.

Corollary Prel_open_scope :
  forall {Γ p1 p2}, Prel_open Γ p1 p2 ->
    PAT Γ ⊢ p1 /\ PAT Γ ⊢ p2.
Proof.
  intros Γ p1 p2 Hrel.
  pose proof (Prel_open_closed Hrel) as Hcl.
  split;
  eapply (subst_implies_scope_pat); intros; apply Hcl; by auto.
Qed.

Corollary Prel_open_scope_l :
  forall Γ p1 p2, Prel_open Γ p1 p2 -> PAT Γ ⊢ p1.
Proof.
  intros. by apply Prel_open_scope in H as [].
Qed.

Global Hint Resolve Prel_open_scope_l : core.

Corollary Prel_open_scope_r :
  forall Γ p1 p2, Prel_open Γ p1 p2 -> PAT Γ ⊢ p2.
Proof.
  intros. by apply Prel_open_scope in H as [].
Qed.

Global Hint Resolve Prel_open_scope_r : core.

Lemma biforall_prel_scoped : forall pats1 pats2 Γ,
  list_biforall (Prel_open Γ) pats1 pats2 ->
  Forall (fun e => PAT Γ ⊢ e) pats1 /\ Forall (fun e => PAT Γ ⊢ e) pats2.
Proof.
  induction pats1; intros; inversion H; subst; split; constructor.
  * eapply Prel_open_scope_l; eauto.
  * specialize (IHpats1 _ _ H4); apply IHpats1.
  * eapply Prel_open_scope_r; eauto.
  * eapply IHpats1; eauto.
Qed.

Lemma biforall_prel_closed : forall pats1 pats2 m,
  list_biforall (Prel m) pats1 pats2 ->
  Forall (fun e => PATCLOSED e) pats1 /\ Forall (fun e => PATCLOSED e) pats2.
Proof.
  induction pats1; intros; inversion H; subst; split; constructor.
  * eapply Prel_closed_l; eauto.
  * specialize (IHpats1 _ _ H4); apply IHpats1.
  * eapply Prel_closed_r; eauto.
  * eapply IHpats1; eauto.
Qed.

(** Downward closure of `Prel`. *)
Lemma Prel_downclosed :
  forall {n m : nat} {Hmn : m <= n} {p1 p2 : Pat},
    Prel n p1 p2 ->
    Prel m p1 p2.
Proof.
  intros n m Hnm p1.
  induction p1 using Pat_ind_weakened
    with (Q := Forall (fun p => forall p2, Prel n p p2 -> Prel m p p2))
         (R := Forall (PBoth (fun p => forall p2, Prel n p p2 -> Prel m p p2)))
         (T := Forall (fun seg => forall p2, Prel n (seg_val seg) p2 -> Prel m (seg_val seg) p2)).
  * intros p2 H. destruct p2; simpl in *; try congruence.
  * intros p2 H. destruct p2; simpl in *; try congruence.
  * intros p2 H. destruct p2; simpl in *; try congruence.
  * intros p2 H. destruct p2; simpl in *; try congruence.
    destruct H as [H1 H2].
    split.
    - apply IHp1_1, H1.
    - apply IHp1_2, H2.
  * intros p2 H. destruct p2; simpl in *; try congruence.
    revert l0 H.
    induction IHp1; intros l0 Hr; destruct l0; simpl in *; try congruence; try contradiction; try by cbn.
    destruct Hr as [Hr1 Hr2].
    split.
    - apply H, Hr1.
    - apply IHIHp1, Hr2.
  * intros p2 H. destruct p2; simpl in *; try congruence.
    revert l0 H.
    induction IHp1; intros l0 Hr; destruct l0; simpl in *; try congruence; try contradiction; try by cbn.
    destruct x as [xk xv], p as [pk pv]; simpl in *.
    destruct H as [Hk Hv], Hr as [Hr1 [Hr2 Hr3]].
    split;[|split].
    - apply Hk, Hr1.
    - apply Hv, Hr2.
    - apply IHIHp1, Hr3.
  * intros p2 H. destruct p2; simpl in *; try congruence.
    revert segments H.
    induction IHp1; intros segments Hr; destruct segments; simpl in *; try congruence; try contradiction; try by cbn.
    destruct Hr as [Hr1 [Hr2 [Hr3 [Hr4 [Hr5 [Hr6 Hr7]]]]]].
    repeat split.
    - apply H, Hr1.
    - eapply Vrel_downclosed; eauto.
    - exact Hr3.
    - exact Hr4.
    - exact Hr5.
    - exact Hr6.
    - apply IHIHp1, Hr7.
  * constructor; assumption.
  * constructor; [split|]; assumption.
  * constructor; assumption.
  * constructor.
  * constructor.
  * constructor.
  Unshelve. by auto.
Qed.

(** `Prel_rec` is monotone in its value relation, and it is preserved by
    substitutions that map related values to related values. *)
Lemma Prel_rec_weaken :
  forall R Q n p1 p2, Prel_rec R n p1 p2 ->
    (forall p1' p2', R n p1' p2' -> Q n p1' p2') ->
      Prel_rec Q n p1 p2.
Proof.
  intros R Q n.
  induction p1 using Pat_ind_weakened with
    (Q := Forall (fun p => forall p2, Prel_rec R n p p2 ->
            (forall a b, R n a b -> Q n a b) -> Prel_rec Q n p p2))
    (R := Forall (PBoth (fun p => forall p2, Prel_rec R n p p2 ->
            (forall a b, R n a b -> Q n a b) -> Prel_rec Q n p p2)))
    (T := Forall (fun seg => forall p2, Prel_rec R n (seg_val seg) p2 ->
            (forall a b, R n a b -> Q n a b) -> Prel_rec Q n (seg_val seg) p2)).
  * intros p2 H HRQ. destruct p2; simpl in *; try congruence.
  * intros p2 H HRQ. destruct p2; simpl in *; try congruence.
  * intros p2 H HRQ. destruct p2; simpl in *; try congruence.
  * intros p2 H HRQ. destruct p2; simpl in *; try congruence.
    destruct H as [H1 H2]. split.
    - apply IHp1_1; assumption.
    - apply IHp1_2; assumption.
  * intros p2 H HRQ. destruct p2; simpl in *; try congruence.
    revert l0 H.
    induction IHp1; intros l0 Hr; destruct l0; simpl in *; try congruence; try contradiction.
    destruct Hr as [Hr1 Hr2]. split.
    - apply H; assumption.
    - apply IHIHp1, Hr2.
  * intros p2 H HRQ. destruct p2; simpl in *; try congruence.
    revert l0 H.
    induction IHp1; intros l0 Hr; destruct l0; simpl in *; try congruence; try contradiction.
    destruct x as [xk xv], p as [pk pv]; simpl in *.
    destruct H as [Hk Hv], Hr as [Hr1 [Hr2 Hr3]].
    split;[|split].
    - apply Hk; assumption.
    - apply Hv; assumption.
    - apply IHIHp1, Hr3.
  * intros p2 H HRQ. destruct p2; simpl in *; try congruence.
    revert segments H.
    induction IHp1; intros segments Hr; destruct segments; simpl in *; try congruence; try contradiction.
    destruct Hr as [Hr1 [Hr2 [Hr3 [Hr4 [Hr5 [Hr6 Hr7]]]]]].
    split;[|split;[|split;[|split;[|split;[|split]]]]].
    - apply H; assumption.
    - apply HRQ, Hr2.
    - exact Hr3.
    - exact Hr4.
    - exact Hr5.
    - exact Hr6.
    - apply IHIHp1, Hr7.
  * constructor; assumption.
  * constructor; [split|]; assumption.
  * constructor; assumption.
  * constructor.
  * constructor.
  * constructor.
Qed.

Lemma Prel_rec_subst :
  forall (R Q : nat -> Val -> Val -> Prop) Γ n ξ1 ξ2 p1 p2,
    Prel_rec R Γ p1 p2 ->
    (forall a b, R Γ a b -> Q n (substVal ξ1 a) (substVal ξ2 b)) ->
      Prel_rec Q n p1.[ξ1]ₚ p2.[ξ2]ₚ.
Proof.
  intros R Q Γ n ξ1 ξ2.
  induction p1 using Pat_ind_weakened with
    (Q := Forall (fun p => forall p2, Prel_rec R Γ p p2 ->
            (forall a b, R Γ a b -> Q n a.[ξ1]ᵥ b.[ξ2]ᵥ) -> Prel_rec Q n p.[ξ1]ₚ p2.[ξ2]ₚ))
    (R := Forall (PBoth (fun p => forall p2, Prel_rec R Γ p p2 ->
            (forall a b, R Γ a b -> Q n a.[ξ1]ᵥ b.[ξ2]ᵥ) -> Prel_rec Q n p.[ξ1]ₚ p2.[ξ2]ₚ)))
    (T := Forall (fun seg => forall p2, Prel_rec R Γ (seg_val seg) p2 ->
            (forall a b, R Γ a b -> Q n a.[ξ1]ᵥ b.[ξ2]ᵥ) -> Prel_rec Q n (seg_val seg).[ξ1]ₚ p2.[ξ2]ₚ)).
  * intros p2 H HRQ. destruct p2; simpl in *; try congruence.
  * intros p2 H HRQ. destruct p2; simpl in *; try congruence.
  * intros p2 H HRQ. destruct p2; simpl in *; try congruence.
  * intros p2 H HRQ. destruct p2; simpl in *; try congruence.
    destruct H as [H1 H2]. split.
    - apply IHp1_1; assumption.
    - apply IHp1_2; assumption.
  * intros p2 H HRQ. destruct p2; simpl in *; try congruence.
    revert l0 H.
    induction IHp1; intros l0 Hr; destruct l0; simpl in *; try congruence; try contradiction.
    destruct Hr as [Hr1 Hr2]. split.
    - apply H; assumption.
    - apply IHIHp1, Hr2.
  * intros p2 H HRQ. destruct p2; simpl in *; try congruence.
    revert l0 H.
    induction IHp1; intros l0 Hr; destruct l0; simpl in *; try congruence; try contradiction.
    all: destruct x as [xk xv]; simpl in *; try contradiction.
    destruct p as [pk pv]; simpl in *.
    destruct H as [Hk Hv], Hr as [Hr1 [Hr2 Hr3]].
    split;[|split].
    - apply Hk; assumption.
    - apply Hv; assumption.
    - apply IHIHp1, Hr3.
  * intros p2 H HRQ. destruct p2; simpl in *; try congruence.
    revert segments H.
    induction IHp1; intros segments Hr; destruct segments; simpl in *; try congruence; try contradiction.
    destruct x as [xv xs xu xt xsg xe], s as [sv ss su st ssg se]; simpl in *.
    destruct Hr as [Hr1 [Hr2 [Hr3 [Hr4 [Hr5 [Hr6 Hr7]]]]]].
    split;[|split;[|split;[|split;[|split;[|split]]]]].
    - apply H; assumption.
    - apply HRQ, Hr2.
    - exact Hr3.
    - exact Hr4.
    - exact Hr5.
    - exact Hr6.
    - apply IHIHp1, Hr7.
  * constructor; assumption.
  * constructor; [split|]; assumption.
  * constructor; assumption.
  * constructor.
  * constructor.
  * constructor.
Qed.

