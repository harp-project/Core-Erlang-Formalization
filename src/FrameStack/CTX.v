(**
  This file defines contextual equivalence for Core Erlang expressions, and
  shows its properties. The most important theorem here is the coincidence with
  CIU equivalence. Contextual equivalence serves as the basis for refactoring
  correctness.
*)

From CoreErlang.FrameStack Require Export CIU.

Import ListNotations.

(** * Properties of expression relations

    The relations below are indexed by the number of free variables (`Γ`).
    The `Compatible*` properties express that a relation is preserved by the
    corresponding syntactic construct (for well-scoped subexpressions). *)

(** A relation is adequate, if the termination of closed expressions is
    preserved from left to right. *)
Definition Adequate (R : nat -> Exp -> Exp -> Prop) :=
  forall e1 e2, R 0 e1 e2 -> ⟨[], e1⟩ ↓ -> ⟨[], e2⟩ ↓.

(** A relation is reflexive on well-scoped expressions. *)
Definition IsReflexive (R : nat -> Exp -> Exp -> Prop) :=
  forall Γ e,
  EXP Γ ⊢ e -> R Γ e e.

(** A reflexive relation relates every list of well-scoped expressions to
    itself pairwise. *)
Lemma biforall_IsReflexive :
  forall (R : nat -> Exp -> Exp -> Prop), IsReflexive R ->
  forall l Γ, Forall (fun e : Exp => EXP Γ ⊢ e) l -> list_biforall (R Γ) l l.
Proof.
  induction l; constructor; auto.
  inv H0. now apply H. inv H0. now apply IHl.
Qed.

(** A reflexive relation relates every list of well-scoped `case` clauses to
    itself pairwise (in the shape of `CompatibleCase`). *)
Local Lemma biforall_IsReflexive_case :
  forall (R : nat -> Exp -> Exp -> Prop), IsReflexive R ->
  forall l Γ,
    Forall (fun '(p, g, e) => Forall (PatScoped Γ) p /\
      EXP PatListVars p + Γ ⊢ g /\ EXP PatListVars p + Γ ⊢ e) l ->
    list_biforall (fun '(p, g, e) '(p', g', e') =>
      Forall (PatScoped Γ) p /\ p = p' /\
      R (PatListVars p + Γ) g g' /\ R (PatListVars p + Γ) e e') l l.
Proof.
  intros R HR l Γ Hl. apply forall_biforall_refl.
  eapply Forall_impl; [|exact Hl].
  intros [[p g] e] (Hp & Hg & He). by split_and!; try apply HR.
Qed.

(** A reflexive relation relates every list of well-scoped `letrec`
    definitions to itself pairwise (in the shape of `CompatibleLetRec`). *)
Local Lemma biforall_IsReflexive_letrec :
  forall (R : nat -> Exp -> Exp -> Prop), IsReflexive R ->
  forall l k Γ,
    Forall (fun '(vl, e) => EXP k + vl + Γ ⊢ e) l ->
    list_biforall (fun '(v, e) '(v', e') => v = v' /\ R (k + v + Γ) e e') l l.
Proof.
  intros R HR l k Γ Hl. apply forall_biforall_refl.
  eapply Forall_impl; [|exact Hl].
  intros [vl e] He. by split; [|apply HR].
Qed.

(** Compatibility with function expressions *)
Definition CompatibleFun (R : nat -> Exp -> Exp -> Prop) :=
  forall Γ vl vl' e1 e2, vl = vl' ->
    EXP (vl + Γ) ⊢ e1 -> EXP (vl' + Γ) ⊢ e2 -> 
    R (vl + Γ) e1 e2 ->
    R Γ (EFun vl e1) (EFun vl' e2).

(** Compatibility with value sequence expressions *)
Definition CompatibleValues (R : nat -> Exp -> Exp -> Prop) :=
  forall Γ el el',
    Forall (fun e => EXP Γ ⊢ e) el ->
    Forall (fun e => EXP Γ ⊢ e) el' ->
    list_biforall (R Γ) el el' ->
    R Γ (EValues el) (EValues el').

(** Compatibility with list construction *)
Definition CompatibleCons (R : nat -> Exp -> Exp -> Prop) :=
  forall Γ e1 e1' e2 e2',
    EXP Γ ⊢ e1 -> EXP Γ ⊢ e1' -> 
    EXP Γ ⊢ e2 -> EXP Γ ⊢ e2' ->
    R Γ e1 e1' -> 
    R Γ e2 e2' ->
    R Γ (ECons e1 e2) (ECons e1' e2').

(** Compatibility with tuple expressions *)
Definition CompatibleTuple (R : nat -> Exp -> Exp -> Prop) :=
  forall Γ el el',
    Forall (fun e => EXP Γ ⊢ e) el ->
    Forall (fun e => EXP Γ ⊢ e) el' ->
    list_biforall (R Γ) el el' ->
    R Γ (ETuple el) (ETuple el').

(** Compatibility with map expressions *)
Definition CompatibleMap (R : nat -> Exp -> Exp -> Prop) :=
  forall Γ l l',
    Forall (PBoth (fun e => EXP Γ ⊢ e)) l ->
    Forall (PBoth (fun e => EXP Γ ⊢ e)) l' ->
    list_biforall (fun '(v1, v2) '(v1', v2') => R Γ v1 v1' /\ R Γ v2 v2') l l' ->
    R Γ (EMap l) (EMap l').

(** Compatibility with inter-module calls *)
Definition CompatibleCall (R : nat -> Exp -> Exp -> Prop) :=
  forall Γ m m' f f' el el',
  EXP Γ ⊢ m -> EXP Γ ⊢ m' ->
  EXP Γ ⊢ f -> EXP Γ ⊢ f' ->
  R Γ m m' -> R Γ f f' ->
  Forall (fun e => EXP Γ ⊢ e) el ->
  Forall (fun e => EXP Γ ⊢ e) el' ->
  list_biforall (R Γ) el el' ->
    R Γ (ECall m f el) (ECall m' f' el').

(** Compatibility with primop calls *)
Definition CompatiblePrimOp (R : nat -> Exp -> Exp -> Prop) :=
  forall Γ f f' el el', f = f' ->
    Forall (fun e => EXP Γ ⊢ e) el ->
    Forall (fun e => EXP Γ ⊢ e) el' ->
    list_biforall (R Γ) el el' ->
    R Γ (EPrimOp f el) (EPrimOp f' el').

(** Compatibility with function applications *)
Definition CompatibleApp (R : nat -> Exp -> Exp -> Prop) :=
  forall Γ e e' el el',
    EXP Γ ⊢ e ->
    EXP Γ ⊢ e' ->
    Forall (fun e => EXP Γ ⊢ e) el ->
    Forall (fun e => EXP Γ ⊢ e) el' ->
    R Γ e e' ->
    list_biforall (R Γ) el el' ->
    R Γ (EApp e el) (EApp e' el').

(** Compatibility with `case` expressions (with syntactically equal
    patterns; see `CompatibleCaseGen` for related patterns) *)
Definition CompatibleCase (R : nat -> Exp -> Exp -> Prop) :=
  forall Γ e e' l l',
    EXP Γ ⊢ e ->
    EXP Γ ⊢ e' ->
    Forall (fun '(p, g, e) => 
      Forall (PatScoped Γ) p /\ EXP PatListVars p + Γ ⊢ g /\ EXP PatListVars p + Γ ⊢ e) l ->
    Forall (fun '(p, g, e) =>
      Forall (PatScoped Γ) p /\ EXP PatListVars p + Γ ⊢ g /\ EXP PatListVars p + Γ ⊢ e) l' ->
    R Γ e e' ->
    list_biforall (
      fun '(p, g, e) '(p', g', e') =>
        Forall (PatScoped Γ) p /\ p = p' /\
        R (PatListVars p + Γ) g g' /\
        R (PatListVars p + Γ) e e'
    ) l l' ->
    R Γ (ECase e l) (ECase e' l').

(** Compatibility with `let` expressions *)
Definition CompatibleLet (R : nat -> Exp -> Exp -> Prop) :=
  forall Γ l e1 e2 l' e1' e2', l = l' ->
    EXP Γ ⊢ e1  ->
    EXP Γ ⊢ e1' ->
    EXP (l  + Γ) ⊢ e2  ->
    EXP (l' + Γ) ⊢ e2' ->
    R Γ       e1 e1' ->
    R (l + Γ) e2 e2' ->
    R Γ (ELet l e1 e2) (ELet l' e1' e2').

(** Compatibility with sequencing *)
Definition CompatibleSeq (R : nat -> Exp -> Exp -> Prop) :=
  forall Γ e1 e2 e1' e2',
    EXP Γ ⊢ e1  ->
    EXP Γ ⊢ e1' ->
    EXP Γ ⊢ e2  ->
    EXP Γ ⊢ e2' ->
    R Γ e1 e1' ->
    R Γ e2 e2' ->
    R Γ (ESeq e1 e2) (ESeq e1' e2').

(** Compatibility with `letrec` expressions *)
Definition CompatibleLetRec (R : nat -> Exp -> Exp -> Prop) :=
  forall Γ e l e' l',
    EXP (length l  + Γ) ⊢ e  ->
    EXP (length l' + Γ) ⊢ e' ->
    Forall (fun '(vl, e) => EXP length l + vl + Γ ⊢ e) l  ->
    Forall (fun '(vl, e) => EXP length l' + vl + Γ ⊢ e) l' -> 
    list_biforall (fun '(v, e) '(v', e') =>
      v = v' /\ R (length l + v + Γ) e e'
    ) l l' ->
    R (length l + Γ) e e' ->
    R Γ (ELetRec l e) (ELetRec l' e').

(** Compatibility with `try` expressions *)
Definition CompatibleTry (R : nat -> Exp -> Exp -> Prop) :=
  forall Γ e1 vl1 e2 vl2 e3 e1' vl1' e2' vl2' e3', 
    vl1 = vl1' -> vl2 = vl2' ->
    EXP Γ ⊢ e1  ->
    EXP Γ ⊢ e1' ->
    EXP (vl1  + Γ) ⊢ e2  ->
    EXP (vl1' + Γ) ⊢ e2' ->
    EXP (vl2  + Γ) ⊢ e3  ->
    EXP (vl2' + Γ) ⊢ e3' ->
    R Γ e1 e1' ->
    R (vl1 + Γ) e2 e2' ->
    R (vl2 + Γ) e3 e3' ->
    R Γ (ETry e1 vl1 e2 vl2 e3) (ETry e1' vl1' e2' vl2' e3').

(** Compatibility with bitstring construction *)
Definition CompatibleBin (R : nat -> Exp -> Exp -> Prop) :=
  forall Γ el el',
    Forall (fun e => EXP Γ ⊢ e) el ->
    Forall (fun e => EXP Γ ⊢ e) el' ->
    list_biforall (R Γ) el el' ->
    R Γ (EBin el) (EBin el').

(** Compatibility with bitstring segments (with equal specifiers) *)
Definition CompatibleSeg (R : nat -> Exp -> Exp -> Prop) :=
  forall Γ seg seg',
    EXP Γ ⊢ (seg_val seg)  ->
    EXP Γ ⊢ (seg_val seg') ->
    EXP Γ ⊢ (seg_size seg)  ->
    EXP Γ ⊢ (seg_size seg') ->
    seg_type seg = seg_type seg' ->
    seg_unit seg = seg_unit seg' ->
    seg_sign seg = seg_sign seg' ->
    seg_endian seg = seg_endian seg' ->
    R Γ (seg_val seg) (seg_val seg') ->
    R Γ (seg_size seg) (seg_size seg') ->
    R Γ (ESeg seg) (ESeg seg').

(** A pre-contextual relation relates well-scoped expressions, and it is
    adequate, reflexive, transitive and compatible with every construct. *)
Definition IsPreCtxRel (R : nat -> Exp -> Exp -> Prop) :=
  (forall Γ p1 p2, R Γ p1 p2 -> EXP Γ ⊢ p1 /\ EXP Γ ⊢ p2) /\
  Adequate R /\ IsReflexive R /\
  (forall Γ, Transitive (R Γ)) /\
  CompatibleFun R /\
  CompatibleValues R /\
  CompatibleCons R /\
  CompatibleTuple R /\
  CompatibleMap R /\
  CompatibleCall R /\
  CompatiblePrimOp R /\
  CompatibleApp R /\
  CompatibleCase R /\
  CompatibleLet R /\
  CompatibleSeq R /\
  CompatibleLetRec R /\
  CompatibleTry R /\
  CompatibleBin R /\
  CompatibleSeg R.

(** A contextual relation is the largest pre-contextual relation. *)
Definition IsCtxRel (R : nat -> Exp -> Exp -> Prop) :=
  IsPreCtxRel R /\
  forall R', IsPreCtxRel R' ->
    forall Γ p1 p2, R' Γ p1 p2 -> R Γ p1 p2.

(** A pre-contextual relation that includes a contextual relation is also
    contextual. *)
Lemma bigger_implies_IsCtxRel : forall E R,
    IsCtxRel R ->
    IsPreCtxRel E ->
    (forall Γ e1 e2, R Γ e1 e2 -> E Γ e1 e2) ->
    IsCtxRel E.
Proof.
  intros.
  split; auto.
  intros.
  apply H1.
  destruct H.
  eapply H4.
  - exact H2.
  - auto.
Qed.

(** The logical relation is pre-contextual. *)
Theorem Erel_IsPreCtxRel : IsPreCtxRel Erel_open.
Proof.
  unfold IsPreCtxRel. intuition.
  (* Compatibility, except for letrec *)
  6-20: intros ?; intros; auto using Erel_Case_compat_eq, Erel_Let_compat.
  1-2: apply Erel_open_scope in H; apply H.
  * intros e1 e2 He Hterm.
    apply CIU_iff_Erel in He.
    specialize (He idsubst (scope_idsubst 0)) as [_ [_ He]].
    simpl in He. rewrite !idsubst_is_id_exp in He.
    apply He; [split; constructor|exact Hterm].
  * intros Γ e He. by apply Erel_Fundamental.
  * intros x y z Hxy Hyz. apply CIU_iff_Erel in Hxy, Hyz.
    apply CIU_iff_Erel. by eapply CIU_transitive.
  * apply Erel_LetRec_compat; auto. by apply biforall_length in H3.
Qed.

(** CIU equivalence is pre-contextual. *)
Corollary CIU_IsPreCtxRel : IsPreCtxRel CIU_open.
Proof.
  unfold IsPreCtxRel. intuition.
  (* Compatibility, via the logical relation; what remains are the lists of
     related subexpressions *)
  6-20: intros ?; intros; apply CIU_iff_Erel, Erel_IsPreCtxRel;
    try apply CIU_iff_Erel; try assumption.
  6-7,9-11,14: eapply biforall_impl; [|eassumption]; intros; by apply CIU_iff_Erel.
  * apply CIU_open_scope_l in H. now destruct_scopes.
  * apply CIU_open_scope_r in H. now destruct_scopes.
  * intros e1 e2 He. apply CIU_iff_Erel in He. by apply Erel_IsPreCtxRel.
  * intros Γ e He. apply CIU_iff_Erel. by apply Erel_IsPreCtxRel.
  * intros x y z. by apply CIU_transitive.
  (* map *)
  * eapply biforall_impl; [|eassumption].
    intros [] [] []. split; by apply CIU_iff_Erel.
  (* case *)
  * eapply biforall_impl; [|eassumption].
    intros [[]] [[]] (? & ? & ? & ?). split_and!; try apply CIU_iff_Erel; assumption.
  (* letrec *)
  * eapply biforall_impl; [|eassumption].
    intros [] [] []. split; [|apply CIU_iff_Erel]; assumption.
Qed.

(** * Contexts *)

(** Identifiers of the constructs with a parameter list, which can contain a
    hole (similar to `FrameIdent`). *)
Inductive CtxIdent :=
| CValues
| CTuple
| CMap
| CCall (e1 e2 : Exp)
| CPrimOp (f : string)
| CApp (e : Exp)
| CBin.

(** Expression contexts: expressions with exactly one hole (`CHole`), which
    can be in any subexpression position. *)
Inductive Ctx :=
| CHole
| CFun      (vl : nat) (c : Ctx)
| CParams   (ident : CtxIdent) (el : list Exp) (c : Ctx) (el' : list Exp)
| CCons1    (c : Ctx) (tl : Exp)
| CCons2    (hd : Exp) (c : Ctx)
| CCallMod  (c : Ctx) (f : Exp) (l : list Exp)
| CCallFun  (m : Exp) (c : Ctx) (l : list Exp)
| CApp1     (c : Ctx) (l : list Exp)
| CCase1    (c : Ctx) (l : list ((list Pat) * Exp * Exp))
| CCase2    (e : Exp) (l : list ((list Pat) * Exp * Exp))
            (lp : (list Pat)) (c : Ctx) (e2 : Exp)  (l' : list ((list Pat) * Exp * Exp))
| CCase3    (e : Exp) (l : list ((list Pat) * Exp * Exp))
            (lp : (list Pat)) (e1 : Exp) (c : Ctx) (l' : list ((list Pat) * Exp * Exp))
| CLet1     (l : nat) (c : Ctx) (e2 : Exp)
| CLet2     (l : nat) (e1: Exp) (c : Ctx)
| CSeq1     (c : Ctx) (e2 : Exp)
| CSeq2     (e1 : Exp) (c : Ctx)
| CLetRec1  (l : list (nat * Exp)) (n : nat) (c : Ctx) (l' : list (nat * Exp)) (e : Exp)
| CLetRec2  (l : list (nat * Exp)) (c : Ctx)
| CTry1     (c : Ctx) (vl1 : nat) (e2 : Exp) (vl2 : nat) (e3 : Exp)
| CTry2     (e1 : Exp) (vl1 : nat) (c : Ctx) (vl2 : nat) (e3 : Exp)
| CTry3     (e1 : Exp) (vl1 : nat) (e2 : Exp) (vl2 : nat) (c : Ctx)
| CSeg1     (val : Ctx) (size : Exp) (type : BinType)
            (unit : nat) (sign : BinSign) (endian : BinEnd)
| CSeg2     (val : Exp) (size : Ctx) (type : BinType)
            (unit : nat) (sign : BinSign) (endian : BinEnd)
.

(** Builds the expression identified by `ident` from its parameter list. *)
Definition create_exp (ident : CtxIdent) (l : list Exp) :=
match ident with
 | CValues => EValues l
 | CTuple => ETuple l
 | CMap => EMap (deflatten_list l)
 | CCall e1 e2 => ECall e1 e2 l
 | CPrimOp f => EPrimOp f l
 | CApp e => EApp e l
 | CBin => EBin l
end.

(** Plugs an expression into the hole of a context. *)
Fixpoint plug (C : Ctx) (p : Exp) :=
match C with
| CHole              => p
| CFun    vl c       => EExp ( EFun vl (plug c p) )
| CCons1  c tl       => EExp ( ECons (plug c p) tl )
| CCons2  hd c       => EExp ( ECons hd (plug c p) )
| CParams ident l c l'
                     => EExp ( create_exp ident (l ++ [(plug c p)] ++ l') )
| CCallMod c f l     => EExp ( ECall (plug c p) f l )
| CCallFun m c l     => EExp ( ECall m (plug c p) l )
| CApp1   c l        => EExp ( EApp (plug c p) l )
| CCase1  c l        => EExp ( ECase (plug c p) l )
| CCase2  e l lp c e2 l' => EExp ( ECase e (l ++ [(lp, (plug c p), e2)] ++ l') )
| CCase3  e l lp e1 c l' => EExp ( ECase e (l ++ [(lp, e1, (plug c p))] ++ l') )
| CLet1   l c e2     => EExp ( ELet l (plug c p) e2 )
| CLet2   l e1 c     => EExp ( ELet l e1 (plug c p) )
| CSeq1   c e2       => EExp ( ESeq (plug c p) e2 )
| CSeq2   e1 c       => EExp ( ESeq e1 (plug c p) )
| CLetRec1 l n c l' e => EExp ( ELetRec (l ++ [(n, (plug c p))] ++ l') e )
| CLetRec2 l c     => EExp ( ELetRec l (plug c p) )
| CTry1   c vl1 e2 vl2 e3  => EExp ( ETry (plug c p) vl1 e2 vl2 e3 )
| CTry2   e1 vl1 c vl2 e3  => EExp ( ETry e1 vl1 (plug c p) vl2 e3 )
| CTry3   e1 vl1 e2 vl2 c  => EExp ( ETry e1 vl1 e2 vl2 (plug c p) )
| CSeg1   c size type unit sign endian => ESeg {| seg_val := plug c p; seg_size := size;
                                                  seg_type := type; seg_unit := unit;
                                                  seg_sign := sign; seg_endian := endian |}
| CSeg2   val c type unit sign endian => ESeg {| seg_val := val; seg_size := plug c p;
                                                  seg_type := type; seg_unit := unit;
                                                  seg_sign := sign; seg_endian := endian |}
end.

(** Plugs a context into the hole of another context (context composition). *)
Fixpoint plugc (C : Ctx) (p : Ctx) :=
match C with
| CHole             => p
| CFun    vl c      => CFun vl (plugc c p)
| CCons1  c tl      => CCons1 (plugc c p) tl
| CCons2  hd c      => CCons2 hd (plugc c p)
| CParams ident l c l' => CParams ident l (plugc c p) l'
| CCallMod c f l    => CCallMod (plugc c p) f l
| CCallFun m c l    => CCallFun m (plugc c p) l
| CApp1   c l       => CApp1 (plugc c p) l
| CCase1  c l       => CCase1 (plugc c p) l
| CCase2  e l lp c e2 l' => CCase2 e l lp (plugc c p) e2 l'
| CCase3  e l lp e1 c l' => CCase3 e l lp e1 (plugc c p) l'
| CLet1   l c e2    => CLet1 l (plugc c p) e2
| CLet2   l e1 c    => CLet2 l e1 (plugc c p)
| CSeq1   c e2      => CSeq1 (plugc c p) e2
| CSeq2   e1 c      => CSeq2 e1 (plugc c p)
| CLetRec1 l n c l' e => CLetRec1 l n (plugc c p) l' e
| CLetRec2 l c      => CLetRec2 l (plugc c p)
| CTry1   c vl1 e2 vl2 e3  => CTry1 (plugc c p) vl1 e2 vl2 e3
| CTry2   e1 vl1 c vl2 e3  => CTry2 e1 vl1 (plugc c p) vl2 e3
| CTry3   e1 vl1 e2 vl2 c  => CTry3 e1 vl1 e2 vl2 (plugc c p)
| CSeg1   c size type unit sign endian => CSeg1 (plugc c p) size type unit sign endian
| CSeg2   val c type unit sign endian  => CSeg2 val (plugc c p) type unit sign endian
end.

(** Plugging into composed contexts is the same as plugging twice. *)
Lemma plug_assoc : forall C1 C2 e,
    plug C1 (plug C2 e) =
    plug (plugc C1 C2) e.
Proof.
  induction C1;
    intros;
    cbn;
    auto;
    try rewrite IHC1;
    auto.
Qed.

Reserved Notation "'EECTX' Γh ⊢ C ∷ Γ" (at level 60).
Reserved Notation "'EECTXID' Γh ⊢ C ∷ Γ" (at level 60).

(** Scoping of context identifiers: the expressions they contain are scoped
    in `Γ`. *)
Inductive EECtxIdentScope (Γh : nat) : CtxIdent -> nat -> Prop :=

| CEScope_CValues Γ : EECTXID Γh ⊢ CValues ∷ Γ

| CEScope_CTuple Γ : EECTXID Γh ⊢ CTuple ∷ Γ

| CEScope_CMap Γ : EECTXID Γh ⊢ CMap ∷ Γ

| CEScope_CPrimOp Γ f : EECTXID Γh ⊢ CPrimOp f ∷ Γ

| CEScope_CCall Γ m f : EXP Γ ⊢ m -> EXP Γ ⊢ f ->
                        EECTXID Γh ⊢ CCall m f ∷ Γ

| CEScope_CApp Γ e : EXP Γ ⊢ e -> EECTXID Γh ⊢ CApp e ∷ Γ

| CEScope_CBin Γ : EECTXID Γh ⊢ CBin ∷ Γ

where "'EECTXID' Γh ⊢ C ∷ Γ" := (EECtxIdentScope Γh C Γ).

(** Scoping of contexts: `EECTX Γh ⊢ C ∷ Γ` means that the context `C` is
    scoped in `Γ`, and its hole is scoped in `Γh` (i.e., expressions scoped
    in `Γh` can be plugged into it). *)
Inductive EECtxScope (Γh : nat) : nat -> Ctx -> Prop :=

| CEScope_Hole : (EECTX Γh ⊢ CHole ∷ Γh)

| CEScope_CFun : forall Γ vl c,
  EECTX Γh ⊢ c ∷ (vl + Γ) -> 
  EECTX Γh ⊢ (CFun vl c) ∷ Γ

| CEScope_CCons1 : forall Γ c tl,
  EECTX Γh ⊢ c ∷ Γ ->
  EXP Γ ⊢ tl ->
  EECTX Γh ⊢ (CCons1 c tl) ∷ Γ

| CEScope_CCons2 : forall Γ hd c,
  EXP Γ ⊢ hd ->
  EECTX Γh ⊢ c ∷ Γ ->
  EECTX Γh ⊢ (CCons2 hd c) ∷ Γ

| CEScope_CParams : forall Γ ident l c l',
  (ident = CMap -> exists n, length l + length l' = 1 + 2 * n) ->
  Forall (fun e => EXP Γ ⊢ e) l ->
  EECTX Γh ⊢ c ∷ Γ ->
  Forall (fun e => EXP Γ ⊢ e) l' ->
  EECTXID Γh ⊢ ident ∷ Γ ->
  EECTX Γh ⊢ (CParams ident l c l') ∷ Γ

| CEScope_CCallMod : forall Γ c f l,
  EECTX Γh ⊢ c ∷ Γ ->
  EXP Γ ⊢ f ->
  Forall (fun e => EXP Γ ⊢ e) l ->
  EECTX Γh ⊢ CCallMod c f l ∷ Γ

| CEScope_CCallFun : forall Γ m c l,
  EXP Γ ⊢ m ->
  EECTX Γh ⊢ c ∷ Γ ->
  Forall (fun e => EXP Γ ⊢ e) l ->
  EECTX Γh ⊢ CCallFun m c l ∷ Γ

| CEScope_CApp1 : forall Γ c l,
  EECTX Γh ⊢ c ∷ Γ ->
  Forall (fun e => EXP Γ ⊢ e) l ->
  EECTX Γh ⊢ (CApp1 c l) ∷ Γ

| CEScope_CCase1 : forall Γ c l,
  EECTX Γh ⊢ c ∷ Γ ->
  Forall (fun '(p, g, e) => Forall (PatScoped Γ) p /\ EXP PatListVars p + Γ ⊢ g /\ EXP PatListVars p + Γ ⊢ e) l ->
  EECTX Γh ⊢ (CCase1 c l) ∷ Γ

| CEScope_CCase2 : forall Γ e l lp c e2 l',
  EXP Γ ⊢ e ->
  EXP PatListVars lp + Γ ⊢ e2 ->
  Forall (fun '(p, g, e) => Forall (PatScoped Γ) p /\ EXP PatListVars p + Γ ⊢ g /\ EXP PatListVars p + Γ ⊢ e) l ->
  Forall (fun '(p, g, e) => Forall (PatScoped Γ) p /\ EXP PatListVars p + Γ ⊢ g /\ EXP PatListVars p + Γ ⊢ e) l' ->
  Forall (PatScoped Γ) lp ->
  EECTX Γh ⊢ c ∷ ((PatListVars lp) + Γ) ->
  EECTX Γh ⊢ (CCase2 e l lp c e2 l') ∷ Γ

| CEScope_CCase3 : forall Γ e l lp e1 c l',
  EXP Γ ⊢ e ->
  EXP (PatListVars lp + Γ) ⊢ e1 ->
  Forall (fun '(p, g, e) => Forall (PatScoped Γ) p /\ EXP PatListVars p + Γ ⊢ g /\ EXP PatListVars p + Γ ⊢ e) l ->
  Forall (fun '(p, g, e) => Forall (PatScoped Γ) p /\ EXP PatListVars p + Γ ⊢ g /\ EXP PatListVars p + Γ ⊢ e) l' ->
  Forall (PatScoped Γ) lp ->
  EECTX Γh ⊢ c ∷ ((PatListVars lp) + Γ) ->
  EECTX Γh ⊢ (CCase3 e l lp e1 c l') ∷ Γ

| CEScope_CLet1 : forall Γ l c e2,
  EECTX Γh ⊢ c ∷ Γ ->
  EXP (l + Γ) ⊢ e2 ->
  EECTX Γh ⊢ (CLet1 l c e2) ∷ Γ

| CEScope_CLet2 : forall Γ l e1 c,
  EXP Γ ⊢ e1 ->
  EECTX Γh ⊢ c ∷ (l + Γ) ->
  EECTX Γh ⊢ (CLet2 l e1 c) ∷ Γ

| CEScope_CSeq1 : forall Γ c e2,
  EECTX Γh ⊢ c ∷ Γ ->
  EXP Γ ⊢ e2 ->
  EECTX Γh ⊢ (CSeq1 c e2) ∷ Γ

| CEScope_CSeq2 : forall Γ e1 c,
  EXP Γ ⊢ e1 ->
  EECTX Γh ⊢ c ∷ Γ ->
  EECTX Γh ⊢ (CSeq2 e1 c) ∷ Γ

| CEScope_CLetRec1 : forall Γ l n c l' e,
  Forall (fun '(vl, e) => EXP length l + S (length l') + vl + Γ ⊢ e) l  ->
  EECTX Γh ⊢ c ∷ ((length l) + S (length l') + n + Γ) ->
  Forall (fun '(vl, e) => EXP length l + S (length l') + vl + Γ ⊢ e) l'  ->
  EXP (length l + S (length l') + Γ) ⊢ e ->
  EECTX Γh ⊢ (CLetRec1 l n c l' e) ∷ Γ

| CEScope_CLetRec2 : forall Γ l c,
  Forall (fun '(vl, e) => EXP length l + vl + Γ ⊢ e) l  ->
  EECTX Γh ⊢ c ∷ (length l + Γ) ->
  EECTX Γh ⊢ (CLetRec2 l c) ∷ Γ

| CEScope_CTry1 : forall Γ c vl1 e2 vl2 e3,
  EECTX Γh ⊢ c ∷ Γ ->
  EXP (vl1 + Γ) ⊢ e2 ->
  EXP (vl2 + Γ) ⊢ e3 ->
  EECTX Γh ⊢ (CTry1 c vl1 e2 vl2 e3) ∷ Γ

| CEScope_CTry2 : forall Γ e1 vl1 c vl2 e3,
  EXP Γ ⊢ e1 ->
  EECTX Γh ⊢ c ∷ (vl1 + Γ) ->
  EXP (vl2 + Γ) ⊢ e3 ->
  EECTX Γh ⊢ (CTry2 e1 vl1 c vl2 e3) ∷ Γ

| CEScope_CTry3 : forall Γ e1 vl1 e2 vl2 c,
  EXP Γ ⊢ e1 ->
  EXP (vl1 + Γ) ⊢ e2 ->
  EECTX Γh ⊢ c ∷ (vl2 + Γ) ->
  EECTX Γh ⊢ (CTry3 e1 vl1 e2 vl2 c) ∷ Γ

| CEScope_CSeg1 : forall Γ size type unit sign endian c,
  EECTX Γh ⊢ c ∷ Γ ->
  EXP Γ ⊢ size ->
  EECTX Γh ⊢ (CSeg1 c size type unit sign endian) ∷ Γ

| CEScope_CSeg2 : forall Γ val type unit sign endian c,
  EECTX Γh ⊢ c ∷ Γ ->
  EXP Γ ⊢ val ->
  EECTX Γh ⊢ (CSeg2 val c type unit sign endian) ∷ Γ

where
"'EECTX' Γh ⊢ C ∷ Γ" := (EECtxScope Γh Γ C)
.

(** Solves the goal by inverting a contradictory hypothesis. *)
Ltac solve_inversion :=
  match goal with
  | [ H : _ |- _ ] => solve [inv H]
  end.

(** Plugging a well-scoped expression into a well-scoped context results in
    a well-scoped expression. *)
Lemma plug_preserves_scope_exp : forall {Γh C Γ e},
    (EECTX Γh ⊢ C ∷ Γ ->
     EXP Γh ⊢ e ->
     EXP Γ ⊢ plug C e).
Proof.
  induction C; intros; inv H; subst; simpl; try (now (do 2 constructor; auto)); auto.
  * destruct ident; inv H10; do 2 constructor; try (apply indexed_to_forall;
    apply Forall_app; split; auto); auto.
    all: erewrite <- length_map; apply indexed_to_forall; apply List.Forall_map.
    all: apply Forall_impl with (P := fun '(x, y) => EXP Γ ⊢ x /\ EXP Γ ⊢ y); [destruct a; intro G; now destruct G|].
    all: apply deflatten_keeps_prop_match.
    all: apply Forall_app; split; auto.
  * do 2 constructor. apply indexed_to_forall. all: auto.
  * do 2 constructor. apply indexed_to_forall. all: auto.
  * do 2 constructor. 2: apply indexed_to_forall. all: auto.
  * apply scoped_case_Forall; auto.
  * apply scoped_case_Forall; auto.
    apply Forall_app; split; auto.
  * apply scoped_case_Forall; auto.
    apply Forall_app; split; auto.
  * apply scoped_letrec_Forall; rewrite length_app; simpl.
    - apply Forall_app; split; [exact H6|constructor; [by apply IHC|exact H9]].
    - exact H10.
  * apply scoped_letrec_Forall; [exact H4|by apply IHC].
  * do 2 constructor; simpl; auto.
  * do 2 constructor; simpl; auto.
Qed.

(** Composing well-scoped contexts results in a well-scoped context. *)
Lemma plugc_preserves_scope_exp : forall {Γh Couter Γ Cinner Γ'},
    (EECTX Γ' ⊢ Couter ∷ Γ ->
     EECTX Γh ⊢ Cinner ∷ Γ' ->
     EECTX Γh ⊢ plugc Couter Cinner ∷ Γ).
Proof.
  induction Couter;
    intros;
    inv H;
    try solve_inversion;
    auto;
    constructor;
    firstorder idtac.
  inv H10; now constructor.
Qed.

(** * Contextual equivalence *)

(** Two well-scoped expressions are contextually related, if plugging the
    first into any closing context terminates, then plugging the second one
    also terminates.

    In CTX, we only care about syntax, thus only expressions can be
    considered as equivalent. However, in CIU/LogRel, we have the possibility
    to do that for exceptions too. This also can be expressed with CTX by
    `ECall "erlang" "error" [reason;details]`. *)
Definition CTX (Γ : nat) (e1 e2 : Exp) :=
  (EXP Γ ⊢ e1 /\ EXP Γ ⊢ e2) /\
  (forall (C : Ctx),
      EECTX Γ ⊢ C ∷ 0 -> ⟨ [], RExp (plug C e1) ⟩ ↓ -> ⟨ [], RExp (plug C e2) ⟩ ↓).

(** Every pre-contextual relation is included in CTX. *)
Lemma CTX_bigger : forall R' : nat -> Exp -> Exp -> Prop,
    IsPreCtxRel R' -> forall (Γ : nat) (e1 e2 : Exp), R' Γ e1 e2 -> CTX Γ e1 e2.
Proof.
  intros R' HR Γ e1 e2 HR12.
  destruct HR as (Rscope & Radequate & Rrefl & Rtrans & RFun & RValues & RCons & RTuple & RMap & RCall & RPrimOp & RApp & RCase & RLet & RSeq & RLetRec & RTry & RBin & RSeg).
  destruct (Rscope _ _ _ HR12) as [Hscope_e1 Hscope_e2].
  assert (Hplug : forall C Γ', EECTX Γ ⊢ C ∷ Γ' -> R' Γ' (plug C e1) (plug C e2)).
  2: { split; [by split|]. intros C HC. apply Radequate. by apply Hplug. }
  induction C; intros Γ' HC; inv HC; cbn; try solve_inversion; auto.
  - apply RFun; auto; eapply plug_preserves_scope_exp; eauto.
  - inv H8; [apply RValues | apply RTuple | apply RMap | apply RPrimOp | apply RCall | apply RApp | apply RBin ]; auto.
    all: try (try apply deflatten_keeps_prop; apply Forall_app; split; auto; constructor; auto).
    all: try (eapply plug_preserves_scope_exp; eauto).
    3: apply deflatten_keeps_biprop_match.
    all: apply biforall_app; [now apply biforall_IsReflexive | constructor; [|now apply biforall_IsReflexive]].
    all: now apply IHC.
  - apply RCons; auto; eapply plug_preserves_scope_exp; eauto.
  - apply RCons; auto; eapply plug_preserves_scope_exp; eauto.
  - apply RCall; auto; try (eapply plug_preserves_scope_exp; eauto). by apply biforall_IsReflexive.
  - apply RCall; auto; try (eapply plug_preserves_scope_exp; eauto). by apply biforall_IsReflexive.
  - apply RApp; auto; try (eapply plug_preserves_scope_exp; eauto). by apply biforall_IsReflexive.
  - apply RCase; auto; try (eapply plug_preserves_scope_exp; eauto). by apply biforall_IsReflexive_case.
  - apply RCase; auto.
    1-2: apply Forall_app; split; auto; constructor; auto.
    1-2: split_and!; auto; eapply plug_preserves_scope_exp; eauto.
    apply biforall_app; [|constructor]; try by apply biforall_IsReflexive_case.
    split_and!; [assumption|reflexivity|by apply IHC|by apply Rrefl].
  - apply RCase; auto.
    1-2: apply Forall_app; split; auto; constructor; auto.
    1-2: split_and!; auto; eapply plug_preserves_scope_exp; eauto.
    apply biforall_app; [|constructor]; try by apply biforall_IsReflexive_case.
    split_and!; [assumption|reflexivity|by apply Rrefl|by apply IHC].
  - apply RLet; auto; eapply plug_preserves_scope_exp; eauto.
  - apply RLet; auto; eapply plug_preserves_scope_exp; eauto.
  - apply RSeq; auto; eapply plug_preserves_scope_exp; eauto.
  - apply RSeq; auto; eapply plug_preserves_scope_exp; eauto.
  - apply RLetRec; rewrite length_app; simpl; auto.
    1-2: apply Forall_app; split; auto; constructor; auto; eapply plug_preserves_scope_exp; eauto.
    apply biforall_app; [|constructor]; try by apply biforall_IsReflexive_letrec.
    split; [reflexivity|by apply IHC].
  - apply RLetRec; auto; try (eapply plug_preserves_scope_exp; eauto). by apply biforall_IsReflexive_letrec.
  - apply RTry; auto; eapply plug_preserves_scope_exp; eauto.
  - apply RTry; auto; eapply plug_preserves_scope_exp; eauto.
  - apply RTry; auto; eapply plug_preserves_scope_exp; eauto.
  - apply RSeg; simpl; auto; eapply plug_preserves_scope_exp; eauto.
  - apply RSeg; simpl; auto; eapply plug_preserves_scope_exp; eauto.
Qed.

(** CIU-related expressions are contextually related. *)
Corollary CIU_implies_CTX :
  forall Γ (e1 e2 : Exp), CIU_open Γ e1 e2 -> CTX Γ e1 e2.
Proof.
  intros. eapply CTX_bigger. apply CIU_IsPreCtxRel. assumption.
Qed.

(** CTX is reflexive on well-scoped expressions. *)
Theorem CTX_refl Γ e : EXP Γ ⊢ e -> CTX Γ e e.
Proof.
  unfold CTX. intros. split; auto.
Qed.

(** The left components of pairwise related lists satisfy every property
    implied by the relation. *)
Local Lemma biforall_Forall_l {A B} (P : A -> B -> Prop) (Q : A -> Prop) l1 l2 :
  (forall x y, P x y -> Q x) -> list_biforall P l1 l2 -> Forall Q l1.
Proof.
  intros HPQ Hl. induction Hl; constructor; eauto.
Qed.

(** The following three theorems are the inductive steps of the
    compatibility proofs of CTX for constructs with lists of subexpressions:
    related elements of the lists can be replaced one by one. *)

(** Parameter lists *)
Theorem CTX_isPreCtxRel_CParams Γ tl tl' hd hds :
  EXP Γ ⊢ hd ->
  list_biforall
       (fun e1 e2 : Exp =>
        (EXP Γ ⊢ e1 /\ EXP Γ ⊢ e2) /\
        (forall C : Ctx,
         EECTX Γ ⊢ C ∷ 0 -> ⟨ [], plug C e1 ⟩ ↓ -> ⟨ [], plug C e2 ⟩ ↓)) tl tl' ->
  Forall (ExpScoped Γ) hds ->
  forall C ident, EECTX Γ ⊢ C ∷ 0 ->
  (ident = CMap ->
   exists n : nat, Datatypes.length hds + Datatypes.length tl = 1 + 2 * n) ->
   EECTXID Γ ⊢ ident ∷ Γ ->
  ⟨ [], plug (plugc C (CParams ident hds CHole tl)) hd ⟩ ↓ ->
  ⟨ [], plug (plugc C (CParams ident hds CHole tl')) hd ⟩ ↓.
Proof.
  intros Hhd IH. revert hds hd Hhd.
  induction IH as [|e1 e2 tl tl' [[Hcl1 Hcl2] Hrel] IH IHIH];
    intros hds hd Hhd Hhds C ident HC Hmap Hident Hterm.
  * assumption.
  * assert (Hmap' : ident = CMap -> exists n, length (hds ++ [hd]) + length tl = 1 + 2 * n).
    { intros Hid. destruct (Hmap Hid) as [k Hk]. exists k. rewrite length_app. simpl in *. lia. }
    replace (plug (plugc C (CParams ident hds CHole (e1 :: tl))) hd) with
            (plug (plugc C (CParams ident (hds ++ [hd]) CHole tl)) e1) in Hterm.
    2: { do 2 rewrite <- plug_assoc. simpl. by rewrite <- app_assoc. }
    replace (plug (plugc C (CParams ident hds CHole (e2 :: tl'))) hd) with
            (plug (plugc C (CParams ident (hds ++ [hd]) CHole tl')) e2).
    2: { do 2 rewrite <- plug_assoc. simpl. by rewrite <- app_assoc. }
    eapply IHIH; [exact Hcl2|apply Forall_app; auto|exact HC|exact Hmap'|exact Hident|].
    apply Hrel; [|exact Hterm].
    eapply plugc_preserves_scope_exp; [exact HC|].
    constructor; auto.
    - apply Forall_app; auto.
    - constructor.
    - eapply biforall_Forall_l; [|exact IH]. by intros ? ? [[] _].
Qed.

(** Clauses of `case` expressions *)
Theorem CTX_isPreCtxRel_CCase Γ tl tl' pl g g' b' b e hds :
  list_biforall
        (fun '(p, g, e) '(p', g', e') =>
         Forall (PatScoped Γ) p /\ p = p' /\
         ((EXP PatListVars p + Γ ⊢ g /\ EXP PatListVars p + Γ ⊢ g') /\
          (forall C : Ctx,
           EECTX PatListVars p + Γ ⊢ C ∷ 0 ->
           ⟨ [], plug C g ⟩ ↓ -> ⟨ [], plug C g' ⟩ ↓)) /\
         (EXP PatListVars p + Γ ⊢ e /\ EXP PatListVars p + Γ ⊢ e') /\
         (forall C : Ctx,
          EECTX PatListVars p + Γ ⊢ C ∷ 0 ->
          ⟨ [], plug C e ⟩ ↓ -> ⟨ [], plug C e' ⟩ ↓)) tl tl' ->
   EXP Γ ⊢ e ->
   Forall (PatScoped Γ) pl ->
   EXP PatListVars pl + Γ ⊢ g ->
   EXP PatListVars pl + Γ ⊢ b ->
   EXP PatListVars pl + Γ ⊢ g' ->
   EXP PatListVars pl + Γ ⊢ b' ->
   (forall C : Ctx,
      EECTX PatListVars pl + Γ ⊢ C ∷ 0 ->
      ⟨ [], plug C b ⟩ ↓ -> ⟨ [], plug C b' ⟩ ↓) ->
   (forall C : Ctx,
      EECTX PatListVars pl + Γ ⊢ C ∷ 0 ->
      ⟨ [], plug C g ⟩ ↓ -> ⟨ [], plug C g' ⟩ ↓) ->
  Forall (fun '(p, g, e) => Forall (PatScoped Γ) p /\ EXP PatListVars p + Γ ⊢ g /\ EXP PatListVars p + Γ ⊢ e) hds ->
  forall C, EECTX Γ ⊢ C ∷ 0 ->
  ⟨ [], plug (plugc C (CCase2 e hds pl CHole b tl)) g ⟩ ↓ ->
  ⟨ [], plug C (° ECase e (hds ++ (pl, g', b') :: tl')) ⟩ ↓.
Proof.
  intros IH. revert hds g b g' b' pl.
  induction IH as [|[[pl2 g2] b2] [[pl2' g2'] b2'] tl tl' Hhd IH IHIH];
    intros hds g b g' b' pl He Hpl Hg Hb Hg' Hb' Hbrel Hgrel Hhds C HC Hterm.
  * apply Hgrel in Hterm.
    2: { eapply plugc_preserves_scope_exp; [exact HC|]. constructor; auto. constructor. }
    replace (plug (plugc C (CCase2 e hds pl CHole b [])) g') with
            (plug (plugc C (CCase3 e hds pl g' CHole [])) b) in Hterm
      by now repeat rewrite <- plug_assoc.
    apply Hbrel in Hterm.
    2: { eapply plugc_preserves_scope_exp; [exact HC|]. constructor; auto. constructor. }
    by rewrite <- plug_assoc in Hterm.
  * destruct Hhd as (Hpl2 & <- & [[Hg2 Hg2'] Hgrel2] & [Hb2 Hb2'] & Hbrel2).
    assert (Htl : Forall (fun '(p, g, e) => Forall (PatScoped Γ) p /\
      EXP PatListVars p + Γ ⊢ g /\ EXP PatListVars p + Γ ⊢ e) ((pl2, g2, b2) :: tl)).
    { constructor; [by split_and!|].
      eapply biforall_Forall_l; [|exact IH].
      by intros [[] ?] [[] ?] (? & _ & [[? _] _] & [? _] & _). }
    apply Hgrel in Hterm.
    2: { eapply plugc_preserves_scope_exp; [exact HC|]. constructor; auto. constructor. }
    replace (plug (plugc C (CCase2 e hds pl CHole b ((pl2, g2, b2) :: tl))) g') with
            (plug (plugc C (CCase3 e hds pl g' CHole ((pl2, g2, b2) :: tl))) b) in Hterm
      by now repeat rewrite <- plug_assoc.
    apply Hbrel in Hterm.
    2: { eapply plugc_preserves_scope_exp; [exact HC|]. constructor; auto. constructor. }
    replace (plug (plugc C (CCase3 e hds pl g' CHole ((pl2, g2, b2) :: tl))) b') with
            (plug (plugc C (CCase2 e (hds ++ [(pl, g', b')]) pl2 CHole b2 tl)) g2) in Hterm.
    2: { repeat rewrite <- plug_assoc. cbn. by rewrite <- app_assoc. }
    replace (hds ++ (pl, g', b') :: (pl2, g2', b2') :: tl') with
            ((hds ++ [(pl, g', b')]) ++ (pl2, g2', b2') :: tl')
      by now rewrite <- app_assoc.
    eapply IHIH; [exact He|exact Hpl2|exact Hg2|exact Hb2|exact Hg2'|exact Hb2'
                 |exact Hbrel2|exact Hgrel2| |exact HC|exact Hterm].
    apply Forall_app; split; auto.
Qed.

(** Function definitions of `letrec` expressions *)
Theorem CTX_isPreCtxRel_CLetRec Γ tl tl' n nsc b1 b2 e hds :
  list_biforall
        (fun '(v, e) '(v', e') =>
         v = v' /\
         (EXP nsc + v + Γ ⊢ e /\
          EXP nsc + v + Γ ⊢ e') /\
         (forall C : Ctx,
          EECTX nsc + v + Γ ⊢ C ∷ 0 ->
          ⟨ [], plug C e ⟩ ↓ -> ⟨ [], plug C e' ⟩ ↓)) tl tl' ->
  nsc = length hds + S (length tl) -> (* !needed for general induction! *)
  EXP nsc + Γ ⊢ e ->
  EXP nsc + n + Γ ⊢ b1 ->
  EXP nsc + n + Γ ⊢ b2 ->
  (forall C : Ctx,
      EECTX nsc + n + Γ ⊢ C ∷ 0  ->
      ⟨ [], plug C b1 ⟩ ↓ -> ⟨ [], plug C b2 ⟩ ↓) ->
  Forall (fun '(n, e) => EXP nsc + n + Γ ⊢ e) hds ->
  forall C, EECTX Γ ⊢ C ∷ 0 ->
  ⟨ [], plug (plugc C (CLetRec1 hds n CHole tl e)) b1 ⟩ ↓ ->
  ⟨ [], plug C (° ELetRec (hds ++ (n, b2) :: tl') e) ⟩ ↓.
Proof.
  intros IH. revert n b1 b2 e hds.
  induction IH as [|[n3 b3] [n4 b4] tl tl' Hhd IH IHIH];
    intros n b1 b2 e hds Hnsc He Hb1 Hb2 Hrel Hhds C HC Hterm; subst nsc.
  * apply Hrel in Hterm.
    2: { eapply plugc_preserves_scope_exp; [exact HC|]. constructor; auto. constructor. }
    by rewrite <- plug_assoc in Hterm.
  * destruct Hhd as (<- & [Hb3 Hb4] & Hrel3).
    apply Hrel in Hterm.
    2: { eapply plugc_preserves_scope_exp; [exact HC|]. constructor; auto. constructor.
         constructor; [done|].
         eapply biforall_Forall_l; [|exact IH]. by intros [] [] (_ & [? _] & _). }
    replace (plug (plugc C (CLetRec1 hds n CHole ((n3, b3) :: tl) e)) b2) with
            (plug (plugc C (CLetRec1 (hds ++ [(n, b2)]) n3 CHole tl e)) b3) in Hterm.
    2: { do 2 rewrite <- plug_assoc. simpl. by rewrite <- app_assoc. }
    replace (hds ++ (n, b2) :: (n3, b4) :: tl') with
            ((hds ++ [(n, b2)]) ++ (n3, b4) :: tl') by now rewrite <- app_assoc.
    eapply IHIH; [rewrite length_app; slia|..|exact HC|exact Hterm]; auto.
    apply Forall_app; split; auto.
Qed.

(** Contextually related expressions can be replaced in a context that is
    composed of an outer and an inner one. *)
Local Lemma CTX_plug : forall Γ Γ' Cin e e' C,
  CTX Γ' e e' -> EECTX Γ' ⊢ Cin ∷ Γ -> EECTX Γ ⊢ C ∷ 0 ->
  ⟨ [], plug C (plug Cin e) ⟩ ↓ -> ⟨ [], plug C (plug Cin e') ⟩ ↓.
Proof.
  intros Γ Γ' Cin e e' C [_ Hrel] HCin HC Hterm.
  rewrite plug_assoc in *. apply Hrel; [|exact Hterm].
  by eapply plugc_preserves_scope_exp.
Qed.

(** Compatibility of CTX with parameter lists (the parameter lists of maps
    have to be of even length). *)
Local Lemma CTX_params : forall Γ ident el el' C,
  (ident = CMap -> exists n, length el = 2 * n) -> EECTXID Γ ⊢ ident ∷ Γ ->
  Forall (fun e => EXP Γ ⊢ e) el' ->
  list_biforall (CTX Γ) el el' -> EECTX Γ ⊢ C ∷ 0 ->
  ⟨ [], plug C (create_exp ident el) ⟩ ↓ -> ⟨ [], plug C (create_exp ident el') ⟩ ↓.
Proof.
  intros Γ ident el el' C Hmap Hident Hel' Hrel HC Hterm.
  pose proof (biforall_length _ _ _ Hrel) as Hlen.
  destruct Hrel as [|hd hd' tl tl' [[Hhd Hhd'] Hhdrel] Htl]; [exact Hterm|].
  assert (Hmap' : forall l : list Exp, length l = length tl ->
    ident = CMap -> exists n, length (@nil Exp) + length l = 1 + 2 * n).
  { intros l Hl Hid. destruct (Hmap Hid) as [n Hn]. exists (n - 1). simpl in *. lia. }
  replace (plug C (create_exp ident (hd :: tl))) with
          (plug (plugc C (CParams ident [] CHole tl)) hd) in Hterm
    by now rewrite <- plug_assoc.
  replace (plug C (create_exp ident (hd' :: tl'))) with
          (plug (plugc C (CParams ident [] CHole tl')) hd')
    by now rewrite <- plug_assoc.
  eapply (CTX_isPreCtxRel_CParams Γ tl tl' hd []) in Hterm;
    [|exact Hhd|exact Htl|constructor|exact HC|by apply Hmap'|exact Hident].
  apply Hhdrel; [|exact Hterm].
  eapply plugc_preserves_scope_exp; [exact HC|].
  inv Hel'. constructor; auto. constructor.
Qed.

(** CTX is pre-contextual. *)
Lemma CTX_IsPreCtxRel : IsPreCtxRel CTX.
Proof.
  split_and!.
  (* scopes *)
  * by intros Γ e1 e2 [Hsc _].
  (* adequacy *)
  * intros e1 e2 [_ Hrel] Hterm. apply (Hrel CHole); [constructor|exact Hterm].
  (* reflexivity *)
  * intros Γ e He. by apply CTX_refl.
  (* transitivity *)
  * intros Γ e1 e2 e3 [[He1 _] H12] [[_ He3] H23]. split; auto.
  (* compatibility *)
  * intros Γ vl ? e1 e2 <- He1 He2 Hrel.
    split; [split; by do 2 constructor|].
    intros C HC. by apply (CTX_plug Γ (vl + Γ) (CFun vl CHole)); [|constructor; constructor|].
  * intros Γ el el' Hel Hel' Hrel.
    split; [split; do 2 constructor; by rewrite <- indexed_to_forall|].
    intros C HC. by apply (CTX_params Γ CValues); [|constructor|..].
  * intros Γ e1 e1' e2 e2' He1 He1' He2 He2' Hrel1 Hrel2.
    split; [split; by do 2 constructor|].
    intros C HC Hterm.
    apply (CTX_plug Γ Γ (CCons2 e1' CHole) e2); [done|constructor; auto; constructor|done|].
    by apply (CTX_plug Γ Γ (CCons1 CHole e2) e1); [|constructor; auto; constructor|..].
  * intros Γ el el' Hel Hel' Hrel.
    split; [split; do 2 constructor; by rewrite <- indexed_to_forall|].
    intros C HC. by apply (CTX_params Γ CTuple); [|constructor|..].
  * intros Γ l l' Hl Hl' Hrel.
    split; [split; by apply scoped_map_Forall|].
    intros C HC Hterm.
    rewrite <- (flatten_deflatten l) in Hterm. rewrite <- (flatten_deflatten l').
    apply (CTX_params Γ CMap (flatten_list l)); [|constructor| |by apply biforall_flatten|done|done].
    - exists (length l). by rewrite length_flatten_list, Nat.mul_comm.
    - apply flatten_keeps_prop. eapply Forall_impl; [|exact Hl']. by intros [].
  * intros Γ m m' f f' el el' Hm Hm' Hf Hf' Hrelm Hrelf Hel Hel' Hrel.
    split; [split; do 2 constructor; auto; by rewrite <- indexed_to_forall|].
    intros C HC Hterm.
    apply (CTX_params Γ (CCall m' f') el); [done|by constructor|done|done|done|].
    apply (CTX_plug Γ Γ (CCallFun m' CHole el) f); [done|constructor; auto; constructor|done|].
    by apply (CTX_plug Γ Γ (CCallMod CHole f el) m); [|constructor; auto; constructor|..].
  * intros Γ f ? el el' <- Hel Hel' Hrel.
    split; [split; do 2 constructor; by rewrite <- indexed_to_forall|].
    intros C HC. by apply (CTX_params Γ (CPrimOp f)); [|constructor|..].
  * intros Γ e e' el el' He He' Hel Hel' Hrele Hrel.
    split; [split; do 2 constructor; auto; by rewrite <- indexed_to_forall|].
    intros C HC Hterm.
    apply (CTX_params Γ (CApp e') el); [done|by constructor|done|done|done|].
    by apply (CTX_plug Γ Γ (CApp1 CHole el) e); [|constructor; auto; constructor|..].
  * intros Γ e e' l l' He He' Hl Hl' Hrele Hrel.
    split; [split; by apply scoped_case_Forall|].
    intros C HC Hterm.
    apply (CTX_plug Γ Γ (CCase1 CHole l) e e') in Hterm; [|done|constructor; auto; constructor|done].
    destruct Hrel as [|[[pl g] b] [[pl' g'] b'] tl tl' Hhd Htl]; [done|].
    destruct Hhd as (Hpl & <- & [[Hg Hg'] Hgrel] & [Hb Hb'] & Hbrel).
    replace (plug C (plug (CCase1 CHole ((pl, g, b) :: tl)) e')) with
            (plug (plugc C (CCase2 e' [] pl CHole b tl)) g) in Hterm
      by now repeat rewrite <- plug_assoc.
    eapply CTX_isPreCtxRel_CCase with (hds := []);
      [exact Htl|exact He'|exact Hpl|exact Hg|exact Hb|exact Hg'|exact Hb'
      |exact Hbrel|exact Hgrel|constructor|exact HC|exact Hterm].
  * intros Γ l e1 e2 ? e1' e2' <- He1 He1' He2 He2' Hrel1 Hrel2.
    split; [split; by do 2 constructor|].
    intros C HC Hterm.
    apply (CTX_plug Γ (l + Γ) (CLet2 l e1' CHole) e2); [done|constructor; auto; constructor|done|].
    by apply (CTX_plug Γ Γ (CLet1 l CHole e2) e1); [|constructor; auto; constructor|..].
  * intros Γ e1 e2 e1' e2' He1 He1' He2 He2' Hrel1 Hrel2.
    split; [split; by do 2 constructor|].
    intros C HC Hterm.
    apply (CTX_plug Γ Γ (CSeq2 e1' CHole) e2); [done|constructor; auto; constructor|done|].
    by apply (CTX_plug Γ Γ (CSeq1 CHole e2) e1); [|constructor; auto; constructor|..].
  * intros Γ e l e' l' He He' Hl Hl' Hrel Hrele.
    split; [split; by apply scoped_letrec_Forall|].
    intros C HC Hterm.
    pose proof (biforall_length _ _ _ Hrel) as Hlen.
    inversion Hrel as [|[n1 b1] [n2 b2] tl tl' Hhd Htl]; subst.
    - by apply (CTX_plug Γ (length (@nil (nat * Exp)) + Γ) (CLetRec2 [] CHole) e);
        [|constructor; auto; constructor|..].
    - destruct Hhd as (<- & [Hb1 Hb2] & Hbrel).
      replace (plug C (° ELetRec ((n1, b1) :: tl) e)) with
              (plug (plugc C (CLetRec1 [] n1 CHole tl e)) b1) in Hterm
        by now repeat rewrite <- plug_assoc.
      eapply (CTX_isPreCtxRel_CLetRec Γ tl tl' n1 (length ((n1, b1) :: tl)) b1 b2 e []) in Hterm;
        [|exact Htl|reflexivity|exact He|exact Hb1|exact Hb2|exact Hbrel|constructor|exact HC].
      simpl in Hterm. rewrite Hlen in Hrele.
      by apply (CTX_plug Γ (length ((n1, b2) :: tl') + Γ) (CLetRec2 ((n1, b2) :: tl') CHole) e);
        [|constructor; auto; constructor|..].
  * intros Γ e1 vl1 e2 vl2 e3 e1' ? e2' ? e3' <- <- He1 He1' He2 He2' He3 He3' Hrel1 Hrel2 Hrel3.
    split; [split; by do 2 constructor|].
    intros C HC Hterm.
    apply (CTX_plug Γ (vl2 + Γ) (CTry3 e1' vl1 e2' vl2 CHole) e3); [done|constructor; auto; constructor|done|].
    apply (CTX_plug Γ (vl1 + Γ) (CTry2 e1' vl1 CHole vl2 e3) e2); [done|constructor; auto; constructor|done|].
    by apply (CTX_plug Γ Γ (CTry1 CHole vl1 e2 vl2 e3) e1); [|constructor; auto; constructor|..].
  * intros Γ el el' Hel Hel' Hrel.
    split; [split; do 2 constructor; by rewrite <- indexed_to_forall|].
    intros C HC. by apply (CTX_params Γ CBin); [|constructor|..].
  * intros Γ [v s u t sg en] [v' s' u' t' sg' en'] Hv Hv' Hs Hs' Ht Hu Hsg Hen Hrelv Hrels.
    simpl in *. subst.
    split; [split; by do 2 constructor|].
    intros C HC Hterm.
    apply (CTX_plug Γ Γ (CSeg2 v' CHole t' u' sg' en') s); [done|constructor; auto; constructor|done|].
    by apply (CTX_plug Γ Γ (CSeg1 CHole s t' u' sg' en') v); [|constructor; auto; constructor|..].
Qed.

(** CTX is the largest pre-contextual relation. *)
Lemma CTX_IsCtxRel : IsCtxRel CTX.
Proof.
  unfold IsCtxRel.
  split.
  - apply CTX_IsPreCtxRel.
  - intros.
    eapply CTX_bigger; eauto.
Qed.

#[global]
Hint Resolve CTX_IsCtxRel : core.
#[global]
Hint Resolve CTX_IsPreCtxRel : core.
#[global]
Hint Resolve CIU_implies_CTX : core.

(** There is a contextual relation. *)
Lemma exists_CTX : exists R, IsCtxRel R.
Proof.
  exists CTX.
  apply CTX_IsCtxRel.
Qed.

(** Contextual relations are closed under substituting a value for the last
    free variable. *)
Lemma CTX_closed_under_substitution : forall {Γ e1 e2 v R},
    IsCtxRel R ->
    VAL Γ ⊢ v ->
    R (S Γ) e1 e2 ->
    R Γ e1.[v/] e2.[v/].
Proof.
  intros Γ e1 e2 v R [HR Hbiggest] Hv Hrel.
  pose proof HR as (Rscope & _ & Rrefl & Rtrans & _ & _ & _ & _ & _ & _ & _ & _ & _ & RLet & _).
  destruct (Rscope _ _ _ Hrel) as [He1 He2].
  pose proof (CIU_beta_value He1 Hv) as [H1 _].
  pose proof (CIU_beta_value He2 Hv) as [_ H2].
  apply CIU_iff_Erel, (Hbiggest _ Erel_IsPreCtxRel) in H1, H2.
  eapply Rtrans; [exact H1|]. eapply Rtrans; [|exact H2].
  by apply RLet; auto.
Qed.

(** Closed clauses are scoped in `PatListVars p + 0` (a technical
    reformulation for `scoped_case_Forall`). *)
Local Lemma clauses_add0 : forall l,
  Forall (fun '(pl, g, b) => Forall (PatScoped 0) pl /\ EXP PatListVars pl ⊢ g /\ EXP PatListVars pl ⊢ b) l ->
  Forall (fun '(p, g, e) => Forall (PatScoped 0) p /\ EXP PatListVars p + 0 ⊢ g /\ EXP PatListVars p + 0 ⊢ e) l.
Proof.
  intros. eapply Forall_impl; [|exact H].
  intros [[p g] b] ?. now rewrite Nat.add_0_r.
Qed.

(** The clauses used to simulate an `FCase2` frame (guard evaluation) with a
    context are closed. *)
Local Lemma FCase2_clauses_scoped : forall e lv ex le,
  EXPCLOSED e -> EXPCLOSED ex ->
  Forall (fun v => VALCLOSED v) lv ->
  Forall (fun '(pl, g, b) => Forall (PatScoped 0) pl /\ EXP PatListVars pl ⊢ g /\ EXP PatListVars pl ⊢ b) le ->
  Forall (fun '(p, g, e) => Forall (PatScoped 0) p /\ EXP PatListVars p + 0 ⊢ g /\ EXP PatListVars p + 0 ⊢ e)
    [([], e, ex); ([], ˝ VLit "true"%string, ° ECase (° EValues (map VVal lv)) le)].
Proof.
  intros. constructor; [|constructor; [|constructor]].
  * split; [constructor|]. simpl. auto.
  * split; [constructor|]. simpl. split.
    - do 2 constructor.
    - apply scoped_case_Forall.
      + do 2 constructor. apply indexed_to_forall. now apply Valscope_lift.
      + now apply clauses_add0 in H2.
Qed.

(** The clauses used to simulate an `FCase2` frame with contextually related
    guards are contextually related. *)
Local Lemma FCase2_clauses_CTX : forall e1 e2 lv ex le,
  EXPCLOSED ex ->
  Forall (fun v => VALCLOSED v) lv ->
  Forall (fun '(pl, g, b) => Forall (PatScoped 0) pl /\ EXP PatListVars pl ⊢ g /\ EXP PatListVars pl ⊢ b) le ->
  CTX 0 e1 e2 ->
  list_biforall
    (fun '(p, g, e) '(p', g', e') =>
       Forall (PatScoped 0) p /\ p = p' /\ CTX (PatListVars p + 0) g g' /\ CTX (PatListVars p + 0) e e')
    [([], e1, ex); ([], ˝ VLit "true"%string, ° ECase (° EValues (map VVal lv)) le)]
    [([], e2, ex); ([], ˝ VLit "true"%string, ° ECase (° EValues (map VVal lv)) le)].
Proof.
  intros e1 e2 lv ex le Hex Hlv Hle H.
  pose proof (FCase2_clauses_scoped e1 lv ex le (proj1 (proj1 H)) Hex Hlv Hle) as Hs.
  inversion Hs as [|? ? Hc1 Hrest]; subst.
  inversion Hrest as [|? ? Hc2 _]; subst.
  simpl in Hc1, Hc2. destruct Hc1 as [_ [_ Hex']]. destruct Hc2 as [_ [Hc2a Hc2b]].
  constructor.
  * split; [constructor|]. split; [reflexivity|]. split.
    - exact H.
    - now apply CTX_refl.
  * constructor; [|constructor].
    split; [constructor|]. split; [reflexivity|]. split; now apply CTX_refl.
Qed.

(** Plugging CTX-related closed expressions into a closed, well-formed frame
    yields CTX-related expressions. *)
Lemma CTX_plug_f : forall F e1 e2,
  FCLOSED F -> FrameWf F -> CTX 0 e1 e2 -> CTX 0 (plug_f F e1) (plug_f F e2).
Proof.
  intros F e1 e2 HF HFwf Hrel.
  pose proof Hrel as [[He1 He2] _].
  destruct F; inv HF; simpl; try (apply CTX_IsPreCtxRel; auto; fail).
  (* FCons1 *)
  * apply CTX_IsPreCtxRel; auto. by apply CTX_refl.
  (* FCons2 *)
  * apply CTX_IsPreCtxRel; auto. by apply CTX_refl; constructor.
  (* FParams *)
  * assert (Hsc : forall e, EXPCLOSED e ->
      Forall (fun e => EXPCLOSED e) (map VVal vl ++ e :: el)).
    { intros e He. apply Forall_app; split; [by apply Valscope_lift|by constructor]. }
    assert (Hl : list_biforall (CTX 0) (map VVal vl ++ e1 :: el) (map VVal vl ++ e2 :: el)).
    { apply biforall_app; [|constructor; [exact Hrel|]]; apply biforall_IsReflexive;
        try exact CTX_refl; [by apply Valscope_lift|exact H4]. }
    destruct ident; inv H2; simpl; apply CTX_IsPreCtxRel; auto.
    1-2: by apply deflatten_PBoth, Hsc.
    1: by apply deflatten_keeps_biprop_match.
    all: by apply CTX_refl; constructor.
  (* FApp1 *)
  * apply CTX_IsPreCtxRel; auto. apply biforall_IsReflexive; [exact CTX_refl|exact H0].
  (* FCallMod *)
  * apply CTX_IsPreCtxRel; auto.
    1: by apply CTX_refl.
    apply biforall_IsReflexive; [exact CTX_refl|exact H2].
  (* FCallFun *)
  * apply CTX_IsPreCtxRel; auto.
    1: by apply CTX_refl; constructor.
    apply biforall_IsReflexive; [exact CTX_refl|exact H2].
  (* FCase1 *)
  * apply CTX_IsPreCtxRel; auto.
    1-2: by apply clauses_add0.
    apply biforall_IsReflexive_case; [exact CTX_refl|]. by apply clauses_add0.
  (* FCase2 *)
  * apply CTX_IsPreCtxRel; auto.
    1-2: by do 2 constructor; intros; simpl in *; lia.
    1-2: by apply FCase2_clauses_scoped.
    1: by apply CTX_refl; do 2 constructor; intros; simpl in *; lia.
    by apply FCase2_clauses_CTX.
  (* FLet *)
  * apply CTX_IsPreCtxRel; rewrite ?Nat.add_0_r; auto. by apply CTX_refl.
  (* FSeq *)
  * apply CTX_IsPreCtxRel; auto. by apply CTX_refl.
  (* FTry *)
  * apply CTX_IsPreCtxRel; rewrite ?Nat.add_0_r; auto.
    1-2: by apply CTX_refl.
  (* FSeg1 *)
  * apply CTX_IsPreCtxRel; auto. by apply CTX_refl.
  (* FSeg2 *)
  * apply CTX_IsPreCtxRel; auto.
    1-2: by constructor.
    by apply CTX_refl; constructor.
Qed.

(** CIU equivalence is contextual, i.e., it coincides with CTX. *)
Theorem CIU_IsCtxRel : IsCtxRel CIU_open.
Proof.
  eapply bigger_implies_IsCtxRel; [apply CTX_IsCtxRel|apply CIU_IsPreCtxRel|].
  intros Γ. induction Γ as [|Γ IH]; intros e1 e2 Hrel ξ Hξ.
  (* closed expressions: induction on the frame stack *)
  * pose proof Hrel as [[He1 He2] _].
    simpl. rewrite !closed_ignores_sub by assumption.
    split_and!; [by constructor..|].
    intros F [HF HFwf] Hterm. clear Hξ He1 He2.
    revert e1 e2 Hrel Hterm.
    induction F as [|F Fs IHF]; intros e1 e2 Hrel Hterm.
    - by apply (proj2 Hrel CHole); [constructor|].
    - inv HF. inv HFwf.
      apply put_back_term in Hterm; [|assumption]. apply put_back_rev_term; [assumption|].
      eapply IHF; [assumption|assumption|by apply CTX_plug_f|exact Hterm].
  (* open expressions: substitute the last variable, then use the IH *)
  * pose proof (Hξ 0 ltac:(lia)) as Hξ0. destruct (ξ 0) as [v|] eqn:Hv; [|lia].
    assert (Hsplit : forall e, e.[ξ] = e.[v/].[ξ ∘ (fun n => n + 1)]).
    { intros e. rewrite subst_comp_exp, scons_substcomp_core, (closed_ignores_sub_val v) by assumption.
      rewrite <- substcomp_scons, idsubst_up, substcomp_id_r. by rewrite subst_ren_scons. }
    simpl. rewrite !Hsplit. apply IH.
    - apply CTX_closed_under_substitution; [exact CTX_IsCtxRel| |exact Hrel].
      eapply loosen_scope_val; [|exact Hξ0]. lia.
    - intros n Hn. apply Hξ. lia.
Qed.

(** The logical relation is contextual. *)
Theorem Erel_IsCtxRel : IsCtxRel Erel_open.
Proof.
  split; [exact Erel_IsPreCtxRel|].
  intros R HR Γ e1 e2 Hrel. apply CIU_iff_Erel. by eapply CIU_IsCtxRel.
Qed.

(** Contextually related expressions are CIU-related. *)
Corollary CTX_implies_CIU :
  forall e1 e2 Γ, CTX Γ e1 e2 -> CIU_open Γ e1 e2.
Proof.
  intros e1 e2 Γ Hrel. by eapply CIU_IsCtxRel.
Qed.

#[global]
Hint Resolve CTX_implies_CIU : core.

(** CTX and CIU coincide. *)
Corollary CIU_iff_CTX :
  forall e1 e2 Γ, CTX Γ e1 e2 <-> CIU_open Γ e1 e2.
Proof.
  intros. split; auto.
Qed.

(** CTX and the logical relation of redexes coincide on expressions. *)
Corollary Rrel_iff_CTX :
  forall e1 e2 Γ, CTX Γ e1 e2 <-> Rrel_open Γ e1 e2.
Proof.
  intros e1 e2 Γ. by rewrite CIU_iff_CTX, CIU_iff_Rrel.
Qed.

(** CTX and the logical relation of expressions coincide. *)
Corollary Erel_iff_CTX :
  forall e1 e2 Γ, CTX Γ e1 e2 <-> Erel_open Γ e1 e2.
Proof.
  intros e1 e2 Γ. by rewrite CIU_iff_CTX, CIU_iff_Erel.
Qed.

(** All contextual relations coincide. *)
Lemma Largest_CTX_is_unique :
  forall R1 R2, IsCtxRel R1 -> IsCtxRel R2 ->
    forall Γ e1 e2, R1 Γ e1 e2 <-> R2 Γ e1 e2.
Proof.
  intros ?? [] [] ???.
  specialize (H0 _ H1).
  specialize (H2 _ H).
  split; firstorder.
Qed.

(** Restricting an expression relation to values. *)
Definition Erel_to_Vrel (R : nat -> Exp -> Exp -> Prop)
  : nat -> Val -> Val -> Prop :=
fun n v1 v2 => R n (˝v1) (˝v2).

(** General version of [CompatibleCase]: patterns (more precisely, the sizes
    of binary patterns) are only related, not equal. *)
Definition CompatibleCaseGen (R : nat -> Exp -> Exp -> Prop) :=
  forall Γ e e' l l',
    EXP Γ ⊢ e ->
    EXP Γ ⊢ e' ->
    Forall (fun '(p, g, e) =>
      Forall (PatScoped Γ) p /\ EXP PatListVars p + Γ ⊢ g /\ EXP PatListVars p + Γ ⊢ e) l ->
    Forall (fun '(p, g, e) =>
      Forall (PatScoped Γ) p /\ EXP PatListVars p + Γ ⊢ g /\ EXP PatListVars p + Γ ⊢ e) l' ->
    R Γ e e' ->
    list_biforall (
      fun '(p, g, e) '(p', g', e') =>
        list_biforall (Prel_rec (Erel_to_Vrel R) Γ) p p' /\
        R (PatListVars p + Γ) g g' /\
        R (PatListVars p + Γ) e e'
    ) l l' ->
    R Γ (ECase e l) (ECase e' l').

(** CTX is compatible with `case` expressions with related patterns. *)
Theorem CTX_CompatibleCaseGen : CompatibleCaseGen CTX.
Proof.
  intros Γ e e' l l' He He' Hl Hl' Hee Hbi.
  apply Erel_iff_CTX.
  apply Erel_Case_compat.
  * now apply Erel_iff_CTX.
  * eapply biforall_impl; [|exact Hbi].
    intros [[p g] b] [[p' g'] b'] (Hp & Hg & Hb).
    split; [|split].
    - eapply biforall_impl; [|exact Hp].
      intros q q' Hq. unfold Prel_open, Prel. intros n ξ₁ ξ₂ Hgr.
      eapply Prel_rec_subst; [exact Hq|].
      intros a b0 Hab. unfold Erel_to_Vrel in Hab.
      apply Erel_iff_CTX in Hab.
      eapply (Erel_open_Vrel_open _ _ _ Hab); eassumption.
    - now apply Erel_iff_CTX.
    - now apply Erel_iff_CTX.
Qed.
