(**
  This file defines the (sequential) renaming of process identifiers to reason
  about alpha-equivalence of Core Erlang nodes. `e.⟦from ↦ to⟧` replaces
  every occurrence of the PID `from` by `to` in `e`; the renaming is defined
  for all syntactic categories, redexes and frame stacks.

  The file contains:
  - the definition of PID renaming and its compatibility with scoping
    (`renamePID_scope`), substitution and pattern matching;
  - the preservation of the simulated BIFs and of the reduction steps of the
    frame stack semantics under PID renaming (`renamePID_is_preserved`);
  - the PIDs used in a term (`usedPIDs*`), and identity PID renamings;
  - the fact that PID renamings which agree on the used PIDs of a term have
    the same effect on it (`renamePID_agree*`), and its consequences:
    renaming an unused PID is the identity, renaming to an unused PID can be
    reverted, and independent PID renamings commute;
  - the effect of PID renaming on the used PIDs (`usedPIDs*_rename`);
  - the fact that substitution, pattern matching and the simulated BIFs do
    not introduce new PIDs (`*_usedPIDs`).
*)

From CoreErlang.FrameStack Require Import SubstSemanticsLemmas.
From CoreErlang.Concurrent Require Export Utilities.
From stdpp Require Export gmap sets.
From stdpp Require Import fin_maps.

Import ListNotations.

(** * PID renaming *)

(** Renames the PID `from` to `to` in expressions, values, non-value
    expressions and patterns (only the sizes of binary segments can contain
    PIDs in patterns). *)
Fixpoint renamePID (from to : PID) (e : Exp) : Exp :=
match e with
 | VVal e => VVal (renamePIDVal from to e)
 | EExp e => EExp (renamePIDNVal from to e)
end
with renamePIDVal (from to : PID) (v : Val) : Val :=
match v with
 | VNil => VNil
 | VLit l => VLit l
 | VPid p =>
   if Nat.eqb from p then VPid to else VPid p
 | VCons hd tl => VCons (renamePIDVal from to hd) (renamePIDVal from to tl)
 | VTuple l => VTuple (map (renamePIDVal from to) l)
 | VMap l => VMap (map (fun '(x,y) => (renamePIDVal from to x, renamePIDVal from to y)) l)
 | VVar n => VVar n
 | VFunId n => VFunId n
 | VClos ext id params e => VClos (map (fun '(id, vl, e) => (id, vl, renamePID from to e)) ext) id params (renamePID from to e)
 | VBitstring bits => VBitstring bits
end
with renamePIDNVal (from to : PID) (n : NonVal) : NonVal :=
match n with
 | EFun vl e => EFun vl (renamePID from to e)
 | EValues el => EValues (map (renamePID from to) el)
 | ECons hd tl => ECons (renamePID from to hd) (renamePID from to tl)
 | ETuple l => ETuple (map (renamePID from to) l)
 | EMap l => EMap (map (prod_map (renamePID from to) (renamePID from to)) l)
 | ECall m f l => ECall (renamePID from to m) (renamePID from to f) (map (renamePID from to) l)
 | EPrimOp f l => EPrimOp f (map (renamePID from to) l)
 | EApp exp l => EApp (renamePID from to exp) (map (renamePID from to) l)
 | ECase e l => ECase (renamePID from to e)
                      (map (fun '(p, g, e) => (map (renamePIDPat from to) p, renamePID from to g, renamePID from to e)) l)
 | ELet l e1 e2 => ELet l (renamePID from to e1) (renamePID from to e2)
 | ESeq e1 e2 => ESeq (renamePID from to e1) (renamePID from to e2)
 | ELetRec l e => ELetRec (map (fun '(vl, e) => (vl, renamePID from to e)) l)
                          (renamePID from to e)
 | ETry e1 vl1 e2 vl2 e3 => ETry (renamePID from to e1)
                                 vl1 (renamePID from to e2)
                                 vl2 (renamePID from to e3)
 | EBin l => EBin (map (renamePID from to) l)
 | ESeg (Build_Segment v s u t sgn endi) =>
    ESeg {| seg_val :=renamePID from to v; seg_size := renamePID from to s;
            seg_type := t; seg_unit := u; seg_sign := sgn; seg_endian := endi |}
end
with renamePIDPat (from to : PID) (p : Pat) : Pat :=
match p with
 | PVar => PVar
 | PLit l => PLit l
 | PCons hd tl => PCons (renamePIDPat from to hd) (renamePIDPat from to tl)
 | PTuple l => PTuple (map (renamePIDPat from to) l)
 | PMap l => PMap (map (prod_map (renamePIDPat from to) (renamePIDPat from to)) l)
 | PNil => PNil
 | PBin segments =>
   PBin (map (fun seg => {| seg_val :=renamePIDPat from to (seg_val seg);
                            seg_size := renamePIDVal from to (seg_size seg);
                            seg_unit := seg_unit seg;
                            seg_type := seg_type seg;
                            seg_sign := seg_sign seg;
                            seg_endian := seg_endian seg |}) segments)
end.

(** Notations for PID renaming in the four syntactic categories *)
Notation "e .⟦ x ↦ y ⟧" := (renamePID x y e) (at level 1, left associativity).
Notation "e .⟦ x ↦ y ⟧ᵥ" := (renamePIDVal x y e) (at level 1, left associativity).
Notation "e .⟦ x ↦ y ⟧ₙ" := (renamePIDNVal x y e) (at level 1, left associativity).
Notation "p .⟦ x ↦ y ⟧ₚ" := (renamePIDPat x y p) (at level 1, left associativity).

(** PID renaming in redexes *)
Definition renamePIDRed (from to : PID) (r : Redex) : Redex :=
match r with
 | RExp e => RExp (renamePID from to e)
 | RValSeq vs => RValSeq (map (renamePIDVal from to) vs)
 | RExc (class, reas, det) => RExc (class, renamePIDVal from to reas,
                                           renamePIDVal from to det)
 | RBox => RBox
end.

Notation "e .⟦ x ↦ y ⟧ᵣ" := (renamePIDRed x y e) (at level 1, left associativity).

(** PID renaming in frame identifiers *)
Definition renamePIDFrameId (from to : PID) (f : FrameIdent) : FrameIdent :=
match f with
 | IValues => f
 | ITuple => f
 | IMap => f
 | ICall m f => ICall (renamePIDVal from to m) (renamePIDVal from to f)
 | IPrimOp f => IPrimOp f
 | IApp v => IApp (renamePIDVal from to v)
 | IBin => f
end.

Notation "e .⟦ x ↦ y ⟧ᵢ" := (renamePIDFrameId x y e) (at level 1, left associativity).

(** PID renaming in frames *)
Definition renamePIDFrame (from to : PID) (f : Frame) : Frame :=
match f with
 | FCons1 hd => FCons1 (renamePID from to hd)
 | FCons2 tl => FCons2 (renamePIDVal from to tl)
 | FParams ident vl el =>
     FParams (renamePIDFrameId from to ident) (map (renamePIDVal from to) vl)
                                                (map (renamePID from to) el)
 | FApp1 l => FApp1 (map (renamePID from to) l)
 | FCallMod f l => FCallMod (renamePID from to f) (map (renamePID from to) l)
 | FCallFun m l => FCallFun (renamePIDVal from to m) (map (renamePID from to) l)
 | FCase1 l => FCase1 (map (fun '(p, g, e) => (map (renamePIDPat from to) p, renamePID from to g, renamePID from to e)) l)
 | FCase2 lv ex le =>
   FCase2
     (map (renamePIDVal from to) lv)
     (renamePID from to ex)
     (map (fun '(p, g, e) => (map (renamePIDPat from to) p, renamePID from to g, renamePID from to e)) le)
 | FLet l e => FLet l (renamePID from to e)
 | FSeq e => FSeq (renamePID from to e)
 | FTry vl1 e2 vl2 e3 => FTry vl1 (renamePID from to e2)
                              vl2 (renamePID from to e3)
 | FSeg1 size unit type sign endi => FSeg1 (renamePID from to size) unit type sign endi
 | FSeg2 val unit type sign endi => FSeg2 (renamePIDVal from to val) unit type sign endi
end.

Notation "e .⟦ x ↦ y ⟧ₖ" := (renamePIDFrame x y e) (at level 1, left associativity).

(** PID renaming in frame stacks *)
Definition renamePIDStack (from to : PID) (fs : FrameStack) :=
  map (renamePIDFrame from to) fs.

Notation "e .⟦ x ↦ y ⟧ₛₜ" := (renamePIDStack x y e) (at level 1,left associativity).

(** * PID renaming and scoping *)

(** PID renaming does not change the number of variables bound by a pattern. *)
Lemma PatVars_renamePID : forall p from to, PatVars (renamePIDPat from to p) = PatVars p.
Proof.
  intros p from to.
  induction p using Pat_ind_weakened with
    (Q := fun l => Forall (fun p => PatVars (renamePIDPat from to p) = PatVars p) l)
    (R := fun l => Forall (PBoth (fun p => PatVars (renamePIDPat from to p) = PatVars p)) l)
    (T := fun l => Forall (fun seg => PatVars (renamePIDPat from to (seg_val seg)) = PatVars (seg_val seg)) l);
  simpl; auto.
  * induction l; simpl; auto. inversion IHp; subst. rewrite H1. f_equal. auto.
  * induction l; simpl; auto. inversion IHp; subst. destruct H1 as [H1a H1b]. destruct a. simpl in *. rewrite H1a, H1b. f_equal. auto.
  * induction l; simpl; auto. inversion IHp; subst. destruct a; simpl in *. rewrite H1. f_equal. auto.
Qed.

(** PID renaming does not change the number of variables bound by a list of
    patterns. *)
Corollary PatListVars_renamePID : forall l from to,
  PatListVars (map (renamePIDPat from to) l) = PatListVars l.
Proof.
  induction l; intros; simpl; auto.
  unfold PatListVars in *; simpl. rewrite PatVars_renamePID, IHl. reflexivity.
Qed.

(** A renamed term is well-scoped if and only if the original one is. *)
Theorem renamePID_scope : forall from to,
  (forall e Γ, EXP Γ ⊢ renamePID from to e <-> EXP Γ ⊢ e) /\
  (forall e Γ, NVAL Γ ⊢ renamePIDNVal from to e <-> NVAL Γ ⊢ e) /\
  (forall v Γ, VAL Γ ⊢ renamePIDVal from to v <-> VAL Γ ⊢ v) /\
  (forall p Γ, PAT Γ ⊢ renamePIDPat from to p <-> PAT Γ ⊢ p).
Proof.
  intros from to. apply Exp_ind with
    (PQ := Forall (fun p => forall Γ, PAT Γ ⊢ renamePIDPat from to p <-> PAT Γ ⊢ p))
    (PR := Forall (PBoth (fun p => forall Γ, PAT Γ ⊢ renamePIDPat from to p <-> PAT Γ ⊢ p)))
    (PT := Forall (fun seg =>
       (forall Γ, PAT Γ ⊢ renamePIDPat from to (seg_val seg) <-> PAT Γ ⊢ seg_val seg) /\
       (forall Γ, VAL Γ ⊢ renamePIDVal from to (seg_size seg) <-> VAL Γ ⊢ seg_size seg)))
    (Q := Forall (fun e => forall Γ, EXP Γ ⊢ renamePID from to e <-> EXP Γ ⊢ e))
    (QV := Forall (fun v => forall Γ, VAL Γ ⊢ renamePIDVal from to v <-> VAL Γ ⊢ v))
    (R := Forall (PBoth (fun e => forall Γ, EXP Γ ⊢ renamePID from to e <-> EXP Γ ⊢ e)))
    (RV := Forall (PBoth (fun v => forall Γ, VAL Γ ⊢ renamePIDVal from to v <-> VAL Γ ⊢ v)))
    (VV := Forall (fun '(_, _, e) => forall Γ, EXP Γ ⊢ renamePID from to e <-> EXP Γ ⊢ e))
    (W := Forall (fun '(pl, g, e) =>
       Forall (fun p => forall Γ, PAT Γ ⊢ renamePIDPat from to p <-> PAT Γ ⊢ p) pl /\
       (forall Γ, EXP Γ ⊢ renamePID from to g <-> EXP Γ ⊢ g) /\
       (forall Γ, EXP Γ ⊢ renamePID from to e <-> EXP Γ ⊢ e)))
    (Z := Forall (fun '(_, e) => forall Γ, EXP Γ ⊢ renamePID from to e <-> EXP Γ ⊢ e)).
  (* lists of subterms *)
  all: try now (constructor; auto).
  all: intros; simpl; try reflexivity.
  (* terms without lists *)
  all: try (split; intros Hs; inv Hs; constructor; firstorder; fail).
  * (* VPid *)
    by case_match.
  * (* VTuple *)
    pose proof (nth_iff _ (ValScoped Γ) (renamePIDVal from to) VNil l H (fun _ Hx => Hx Γ)) as Hl.
    split; intros Hs; inv Hs; constructor; by apply Hl.
  * (* VMap *)
    pose (f := fun '(x, y) => (renamePIDVal from to x, renamePIDVal from to y)).
    assert (Hl1 := nth_map_iff _ (ValScoped Γ) fst f VNil l H ltac:(by intros [x y] [Hx _])).
    assert (Hl2 := nth_map_iff _ (ValScoped Γ) snd f VNil l H ltac:(by intros [x y] [_ Hy])).
    split; intros Hs; inv Hs; constructor; by (apply Hl1 || apply Hl2).
  * (* VClos *)
    pose (f := fun '(id, vl, e) => (id, vl, renamePID from to e) : nat * nat * Exp).
    assert (Hext := nth_map2_iff _ (fun n e => EXP length ext + n + Γ ⊢ e) (snd ∘ fst) snd
                      f 0 (˝VNil) ext H ltac:(by intros [[? ?] ?] Hx)).
    split; intros Hs; inv Hs; constructor; rewrite ?length_map in *; by (apply Hext || apply H0).
  * (* EValues *)
    pose proof (nth_iff _ (ExpScoped Γ) (renamePID from to) (˝VNil) el H (fun _ Hx => Hx Γ)) as Hl.
    split; intros Hs; inv Hs; constructor; by apply Hl.
  * (* ETuple *)
    pose proof (nth_iff _ (ExpScoped Γ) (renamePID from to) (˝VNil) l H (fun _ Hx => Hx Γ)) as Hl.
    split; intros Hs; inv Hs; constructor; by apply Hl.
  * (* EMap *)
    pose (f := prod_map (renamePID from to) (renamePID from to)).
    pose proof (nth_map_iff _ (ExpScoped Γ) fst f (˝VNil) l H (fun x Hx => proj1 Hx Γ)) as Hl1.
    pose proof (nth_map_iff _ (ExpScoped Γ) snd f (˝VNil) l H (fun x Hx => proj2 Hx Γ)) as Hl2.
    split; intros Hs; inv Hs; constructor; by (apply Hl1 || apply Hl2).
  * (* ECall *)
    pose proof (nth_iff _ (ExpScoped Γ) (renamePID from to) (˝VNil) l H1 (fun _ Hx => Hx Γ)) as Hl.
    split; intros Hs; inv Hs; constructor; by (apply Hl || apply H || apply H0).
  * (* EPrimOp *)
    pose proof (nth_iff _ (ExpScoped Γ) (renamePID from to) (˝VNil) l H (fun _ Hx => Hx Γ)) as Hl.
    split; intros Hs; inv Hs; constructor; by apply Hl.
  * (* EApp *)
    pose proof (nth_iff _ (ExpScoped Γ) (renamePID from to) (˝VNil) l H0 (fun _ Hx => Hx Γ)) as Hl.
    split; intros Hs; inv Hs; constructor; by (apply Hl || apply H).
  * (* ECase *)
    pose (f := fun '(pl, g, e) =>
      (map (renamePIDPat from to) pl, renamePID from to g, renamePID from to e)).
    assert (Hg := nth_map2_iff _ (fun pl e => EXP PatListVars pl + Γ ⊢ e) (fst ∘ fst) (snd ∘ fst)
                    f [] (˝VNil) l H0
                    ltac:(intros [[pl g] b] (_ & Hg & _); simpl; by rewrite PatListVars_renamePID)).
    assert (Hb := nth_map2_iff _ (fun pl e => EXP PatListVars pl + Γ ⊢ e) (fst ∘ fst) snd
                    f [] (˝VNil) l H0
                    ltac:(intros [[pl g] b] (_ & _ & Hb); simpl; by rewrite PatListVars_renamePID)).
    assert (Hp := nth_map_iff _ (fun pl => forall j, j < length pl -> PAT Γ ⊢ nth j pl PNil)
                    (fst ∘ fst) f [] l H0
                    ltac:(intros [[pl g] b] (Hp & _); exact (nth_iff _ _ _ PNil pl Hp (fun _ Hx => Hx Γ)))).
    split; intros Hs; inv Hs; constructor; by (apply H || apply Hg || apply Hb || apply Hp).
  * (* ELetRec *)
    pose (f := fun '(vl, e) => (vl, renamePID from to e) : nat * Exp).
    assert (Hl := nth_map2_iff _ (fun n e => EXP length l + n + Γ ⊢ e) fst snd
                    f 0 (˝VNil) l H0 ltac:(by intros [? ?] Hx)).
    split; intros Hs; inv Hs; constructor; rewrite ?length_map in *; by (apply Hl || apply H).
  * (* EBin *)
    pose proof (nth_iff _ (ExpScoped Γ) (renamePID from to) (˝VNil) l H (fun _ Hx => Hx Γ)) as Hl.
    split; intros Hs; inv Hs; constructor; by apply Hl.
  * (* ESeg *)
    destruct seg as [v s u t sg en]. simpl in *.
    split; intros Hs; inv Hs; constructor; by (apply H || apply H0).
  * (* PTuple *)
    pose proof (nth_iff _ (PatScoped Γ) (renamePIDPat from to) PNil l H (fun _ Hx => Hx Γ)) as Hl.
    split; intros Hs; inv Hs; constructor; by apply Hl.
  * (* PMap *)
    pose (f := prod_map (renamePIDPat from to) (renamePIDPat from to)).
    pose proof (nth_map_iff _ (PatScoped Γ) fst f PNil l H (fun x Hx => proj1 Hx Γ)) as Hl1.
    pose proof (nth_map_iff _ (PatScoped Γ) snd f PNil l H (fun x Hx => proj2 Hx Γ)) as Hl2.
    split; intros Hs; inv Hs; constructor; by (apply Hl1 || apply Hl2).
  * (* PBin *)
    pose (f := fun seg => {| seg_val := renamePIDPat from to (seg_val seg);
                             seg_size := renamePIDVal from to (seg_size seg);
                             seg_unit := seg_unit seg;
                             seg_type := seg_type seg;
                             seg_sign := seg_sign seg;
                             seg_endian := seg_endian seg |}).
    pose proof (nth_map_iff _ (PatScoped Γ) seg_val f PNil l H (fun x Hx => proj1 Hx Γ)) as Hl1.
    pose proof (nth_map_iff _ (ValScoped Γ) seg_size f VNil l H (fun x Hx => proj2 Hx Γ)) as Hl2.
    split; intros Hs; inv Hs; constructor; by (apply Hl1 || apply Hl2).
Qed.

(** PID renaming preserves scoping. *)
Corollary renamePID_preserves_scope :
  (forall Γ e, EXP Γ ⊢ e -> forall from to, EXP Γ ⊢ renamePID from to e) /\
  (forall Γ e, NVAL Γ ⊢ e -> forall from to, NVAL Γ ⊢ renamePIDNVal from to e) /\
  (forall Γ v, VAL Γ ⊢ v -> forall from to, VAL Γ ⊢ renamePIDVal from to v) /\
  (forall Γ p, PAT Γ ⊢ p -> forall from to, PAT Γ ⊢ renamePIDPat from to p).
Proof.
  split; [|split; [|split]]; intros; by apply renamePID_scope.
Qed.

(** The converse of `renamePID_preserves_scope`: if the renamed term is
    well-scoped, so is the original. *)
Corollary renamePID_implies_scope :
  (forall e Γ from to, EXP Γ ⊢ renamePID from to e -> EXP Γ ⊢ e) /\
  (forall e Γ from to, NVAL Γ ⊢ renamePIDNVal from to e -> NVAL Γ ⊢ e) /\
  (forall e Γ from to, VAL Γ ⊢ renamePIDVal from to e -> VAL Γ ⊢ e) /\
  (forall p Γ from to, PAT Γ ⊢ renamePIDPat from to p -> PAT Γ ⊢ p).
Proof.
  split; [|split; [|split]]; intros ? ? ? ? Hs; by apply renamePID_scope in Hs.
Qed.

(** * PID renaming and substitution *)

(** PID renaming in the values of a substitution *)
Definition renamePID_subst (from to : PID) (σ : Substitution) : Substitution :=
  fun x =>
    match σ x with
    | inl val => inl (renamePIDVal from to val)
    | r => r
    end.

(** PID renaming commutes with variable renaming. *)
Theorem rename_renamePID :
  (forall e ρ from to, rename ρ (renamePID from to e) =
                      renamePID from to (rename ρ e)) /\
  (forall e ρ from to, renameNonVal ρ (renamePIDNVal from to e) =
                      renamePIDNVal from to (renameNonVal ρ e)) /\
  (forall e ρ from to, renameVal ρ (renamePIDVal from to e) =
                      renamePIDVal from to (renameVal ρ e)) /\
  (forall p ρ from to, renamePat ρ (renamePIDPat from to p) =
                      renamePIDPat from to (renamePat ρ p)).
Proof.
  eapply Exp_ind with
    (PQ := Forall (fun p => forall ρ from to, renamePat ρ (renamePIDPat from to p) =
                      renamePIDPat from to (renamePat ρ p)))
    (PR := Forall (PBoth (fun p => forall ρ from to, renamePat ρ (renamePIDPat from to p) =
                      renamePIDPat from to (renamePat ρ p))))
    (PT := Forall (fun seg =>
       (forall ρ from to, renamePat ρ (renamePIDPat from to (seg_val seg)) =
                      renamePIDPat from to (renamePat ρ (seg_val seg))) /\
       (forall ρ from to, renameVal ρ (renamePIDVal from to (seg_size seg)) =
                      renamePIDVal from to (renameVal ρ (seg_size seg)))))
    (QV := Forall (fun e => forall ρ from to, renameVal ρ (renamePIDVal from to e) =
                      renamePIDVal from to (renameVal ρ e)))
    (Q := Forall (fun e => forall ρ from to, rename ρ (renamePID from to e) =
                      renamePID from to (rename ρ e)))
    (RV := Forall (PBoth (fun e => forall ρ from to, renameVal ρ (renamePIDVal from to e) =
                      renamePIDVal from to (renameVal ρ e))))
    (R := Forall (PBoth (fun e => forall ρ from to, rename ρ (renamePID from to e) =
                      renamePID from to (rename ρ e))))
    (W := Forall (fun '(pl, g, e) =>
       Forall (fun p => forall ρ from to, renamePat ρ (renamePIDPat from to p) =
                      renamePIDPat from to (renamePat ρ p)) pl /\
       (forall ρ from to, rename ρ (renamePID from to g) =
                      renamePID from to (rename ρ g)) /\
       (forall ρ from to, rename ρ (renamePID from to e) =
                      renamePID from to (rename ρ e))))
    (Z := Forall (fun '(_, e) => forall ρ from to, rename ρ (renamePID from to e) =
                      renamePID from to (rename ρ e)))
    (VV := Forall (fun '(_, _, e) => forall ρ from to, rename ρ (renamePID from to e) =
                      renamePID from to (rename ρ e))).
  all: intros; cbn; auto.
  1-2: now rewrite H.
  * now break_match_goal.
  * now rewrite H, H0.
  * (* VTuple *)
    f_equal. apply (map_map_Forall _ _ _ _ _ _ H); auto.
  * (* VMap *)
    f_equal. apply (map_map_Forall _ _ _ _ _ _ H).
    intros [x y] [Hx Hy]. cbn in *. by rewrite Hx, Hy.
  * now destruct n.
  * (* VClos *)
    rewrite length_map, H0. f_equal. apply (map_map_Forall _ _ _ _ _ _ H).
    intros [[? ?] b] Hb. by rewrite Hb.
  * now rewrite H.
  * (* EValues *)
    f_equal. apply (map_map_Forall _ _ _ _ _ _ H); auto.
  * now rewrite H, H0.
  * (* ETuple *)
    f_equal. apply (map_map_Forall _ _ _ _ _ _ H); auto.
  * (* EMap *)
    f_equal. apply (map_map_Forall _ _ _ _ _ _ H).
    intros [x y] [Hx Hy]. cbn in *. by rewrite Hx, Hy.
  * (* ECall *)
    rewrite H, H0. f_equal. apply (map_map_Forall _ _ _ _ _ _ H1); auto.
  * (* EPrimOp *)
    f_equal. apply (map_map_Forall _ _ _ _ _ _ H); auto.
  * (* EApp *)
    rewrite H. f_equal. apply (map_map_Forall _ _ _ _ _ _ H0); auto.
  * (* ECase *)
    rewrite H. f_equal. apply (map_map_Forall _ _ _ _ _ _ H0).
    intros [[ps g] b] (Hps & Hg & Hb). cbn.
    rewrite PatListVars_renamePID, Hg, Hb. f_equal. f_equal.
    apply (map_map_Forall _ _ _ _ _ _ Hps); auto.
  * now rewrite H, H0.
  * now rewrite H, H0.
  * (* ELetRec *)
    rewrite length_map, H. f_equal. apply (map_map_Forall _ _ _ _ _ _ H0).
    intros [? b] Hb. by rewrite Hb.
  * now rewrite H, H0, H1.
  * (* EBin *)
    f_equal. apply (map_map_Forall _ _ _ _ _ _ H); auto.
  * (* ESeg *)
    destruct seg as [v s u t sg en]. cbn in *. by rewrite H, H0.
  * (* PCons *)
    now rewrite H, H0.
  * (* PTuple *)
    f_equal. apply (map_map_Forall _ _ _ _ _ _ H); auto.
  * (* PMap *)
    f_equal. apply (map_map_Forall _ _ _ _ _ _ H).
    intros [x y] [Hx Hy]. cbn in *. by rewrite Hx, Hy.
  * (* PBin *)
    f_equal. apply (map_map_Forall _ _ _ _ _ _ H).
    intros [v s u t sg en] [Hv Hs]. cbn in *. by rewrite Hv, Hs.
Qed.

(** PID renaming in substitutions commutes with `up_subst`. *)
Lemma renamePID_subst_up :
  forall σ from to, up_subst (renamePID_subst from to σ) =
                    renamePID_subst from to (up_subst σ).
Proof.
  unfold renamePID_subst, up_subst. intros.
  extensionality x. destruct x; auto.
  unfold Manipulation.shift. destruct σ; auto.
  now rewrite (proj1 (proj2 (proj2 rename_renamePID))).
Qed.

(** PID renaming in substitutions commutes with `upn`. *)
Corollary renamePID_upn :
  forall n σ from to, upn n (renamePID_subst from to σ) =
                      renamePID_subst from to (upn n σ).
Proof.
  induction n; intros; simpl; auto.
  now rewrite IHn, renamePID_subst_up.
Qed.

(** PID renaming in a substituted term is substituting the renamed substitution into
    the renamed term. *)
Theorem split_renamePID_subst :
     (forall e from to σ, renamePID from to e.[σ] =
       (renamePID from to e).[renamePID_subst from to σ])
  /\ (forall e from to σ, renamePIDNVal from to e.[σ]ₑ = 
       (renamePIDNVal from to e).[renamePID_subst from to σ]ₑ)
  /\ (forall e from to σ, renamePIDVal from to e.[σ]ᵥ =
       (renamePIDVal from to e).[renamePID_subst from to σ]ᵥ)
  /\ (forall p from to σ, renamePIDPat from to p.[σ]ₚ =
       (renamePIDPat from to p).[renamePID_subst from to σ]ₚ).
Proof.
  eapply Exp_ind with
    (PQ := Forall (fun p => forall from to σ, renamePIDPat from to p.[σ]ₚ =
                      (renamePIDPat from to p).[renamePID_subst from to σ]ₚ))
    (PR := Forall (PBoth (fun p => forall from to σ, renamePIDPat from to p.[σ]ₚ =
                      (renamePIDPat from to p).[renamePID_subst from to σ]ₚ)))
    (PT := Forall (fun seg =>
       (forall from to σ, renamePIDPat from to (seg_val seg).[σ]ₚ =
                      (renamePIDPat from to (seg_val seg)).[renamePID_subst from to σ]ₚ) /\
       (forall from to σ, renamePIDVal from to (seg_size seg).[σ]ᵥ =
                      (renamePIDVal from to (seg_size seg)).[renamePID_subst from to σ]ᵥ)))
    (QV := Forall (fun e => forall from to σ, renamePIDVal from to e.[σ]ᵥ =
                      (renamePIDVal from to e).[renamePID_subst from to σ]ᵥ))
    (Q := Forall (fun e => forall from to σ, renamePID from to e.[σ] =
                      (renamePID from to e).[renamePID_subst from to σ]))
    (RV := Forall (PBoth (fun e => forall from to σ, renamePIDVal from to e.[σ]ᵥ =
                      (renamePIDVal from to e).[renamePID_subst from to σ]ᵥ)))
    (R := Forall (PBoth (fun e => forall from to σ, renamePID from to e.[σ] =
                      (renamePID from to e).[renamePID_subst from to σ])))
    (W := Forall (fun '(pl, g, e) =>
       Forall (fun p => forall from to σ, renamePIDPat from to p.[σ]ₚ =
                      (renamePIDPat from to p).[renamePID_subst from to σ]ₚ) pl /\
       (forall from to σ, renamePID from to g.[σ] =
                      (renamePID from to g).[renamePID_subst from to σ]) /\
       (forall from to σ, renamePID from to e.[σ] =
                      (renamePID from to e).[renamePID_subst from to σ])))
    (Z := Forall (fun '(_, e) => forall from to σ, renamePID from to e.[σ] =
                      (renamePID from to e).[renamePID_subst from to σ]))
    (VV := Forall (fun '(_, _, e) => forall from to σ, renamePID from to e.[σ] =
                      (renamePID from to e).[renamePID_subst from to σ])).
  all: intros; cbn; auto.
  1-2: now rewrite H.
  * now break_match_goal.
  * now rewrite H, H0.
  * (* VTuple *)
    f_equal. apply (map_map_Forall _ _ _ _ _ _ H); auto.
  * (* VMap *)
    f_equal. apply (map_map_Forall _ _ _ _ _ _ H).
    intros [x y] [Hx Hy]. cbn in *. by rewrite Hx, Hy.
  * (* VVar *)
    unfold renamePID_subst. now destruct σ.
  * (* VFunId *)
    unfold renamePID_subst. destruct n. now destruct σ.
  * (* VClos *)
    rewrite length_map, H0, renamePID_upn. f_equal. apply (map_map_Forall _ _ _ _ _ _ H).
    intros [[? ?] b] Hb. by rewrite Hb, renamePID_upn.
  * now rewrite H, renamePID_upn.
  * (* EValues *)
    f_equal. apply (map_map_Forall _ _ _ _ _ _ H); auto.
  * now rewrite H, H0.
  * (* ETuple *)
    f_equal. apply (map_map_Forall _ _ _ _ _ _ H); auto.
  * (* EMap *)
    f_equal. apply (map_map_Forall _ _ _ _ _ _ H).
    intros [x y] [Hx Hy]. cbn in *. by rewrite Hx, Hy.
  * (* ECall *)
    rewrite H, H0. f_equal. apply (map_map_Forall _ _ _ _ _ _ H1); auto.
  * (* EPrimOp *)
    f_equal. apply (map_map_Forall _ _ _ _ _ _ H); auto.
  * (* EApp *)
    rewrite H. f_equal. apply (map_map_Forall _ _ _ _ _ _ H0); auto.
  * (* ECase *)
    rewrite H. f_equal. apply (map_map_Forall _ _ _ _ _ _ H0).
    intros [[ps g] b] (Hps & Hg & Hb). cbn.
    rewrite PatListVars_renamePID, Hg, Hb, renamePID_upn. f_equal. f_equal.
    apply (map_map_Forall _ _ _ _ _ _ Hps); auto.
  * now rewrite H, H0, renamePID_upn.
  * now rewrite H, H0.
  * (* ELetRec *)
    rewrite length_map, H, renamePID_upn. f_equal. apply (map_map_Forall _ _ _ _ _ _ H0).
    intros [? b] Hb. by rewrite Hb, renamePID_upn.
  * now rewrite H, H0, H1, !renamePID_upn.
  * (* EBin *)
    f_equal. apply (map_map_Forall _ _ _ _ _ _ H); auto.
  * (* ESeg *)
    destruct seg as [v s u t sg en]. cbn in *. by rewrite H, H0.
  * (* PCons *)
    now rewrite H, H0.
  * (* PTuple *)
    f_equal. apply (map_map_Forall _ _ _ _ _ _ H); auto.
  * (* PMap *)
    f_equal. apply (map_map_Forall _ _ _ _ _ _ H).
    intros [x y] [Hx Hy]. cbn in *. by rewrite Hx, Hy.
  * (* PBin *)
    f_equal. apply (map_map_Forall _ _ _ _ _ _ H).
    intros [v s u t sg en] [Hv Hs]. cbn in *. by rewrite Hv, Hs.
Qed.

(** PID renaming in a substituted expression is substituting the renamed
    substitution into the renamed expression. *)
Corollary split_renamePID_subst_exp :
  (forall e from to σ, renamePID from to e.[σ] = 
    (renamePID from to e).[renamePID_subst from to σ]).
Proof.
  apply split_renamePID_subst.
Qed.

(** PID renaming in a substituted value is substituting the renamed substitution
    into the renamed value. *)
Corollary split_renamePID_subst_val :
  (forall e from to σ, renamePIDVal from to e.[σ]ᵥ = 
       (renamePIDVal from to e).[renamePID_subst from to σ]ᵥ).
Proof.
  apply split_renamePID_subst.
Qed.

(** PID renaming in a substituted non-value expression is substituting the renamed
    substitution into the renamed non-value expression. *)
Corollary split_renamePID_subst_nval :
  (forall e from to σ, renamePIDNVal from to e.[σ]ₑ = 
    (renamePIDNVal from to e).[renamePID_subst from to σ]ₑ).
Proof.
  apply split_renamePID_subst.
Qed.

(** PID renaming in a substituted pattern is substituting the renamed substitution
    into the renamed pattern. *)
Corollary split_renamePID_subst_pat :
  (forall p from to σ, renamePIDPat from to p.[σ]ₚ = 
       (renamePIDPat from to p).[renamePID_subst from to σ]ₚ).
Proof.
  apply split_renamePID_subst.
Qed.

(** PID renaming does not change the identity substitution. *)
Proposition renamePID_subst_id :
  forall from to, renamePID_subst from to idsubst = idsubst.
Proof.
  now intros.
Qed.

(** PID renaming in `list_subst` renames the substituted values. *)
Proposition renamePID_subst_list_subst :
  forall vs from to σ,
    renamePID_subst from to (list_subst vs σ) =
    list_subst (map (renamePIDVal from to) vs) (renamePID_subst from to σ).
Proof.
  induction vs; simpl; intros; auto.
  rewrite <- IHvs. clear. unfold scons, renamePID_subst.
  extensionality x. destruct x; auto.
Qed.

(** PID renaming commutes with `flatten_list`. *)
Proposition renamePID_flatten_list :
  forall el from to, 
    map (renamePID from to) (flatten_list el) =
    flatten_list (map (prod_map (renamePID from to) (renamePID from to)) el).
Proof.
  induction el using list_length_ind; destruct el; intros; simpl; auto.
  destruct p. simpl. do 2 f_equal. rewrite H. reflexivity. slia.
Qed.

(** PID renaming commutes with `deflatten_list`. *)
Proposition renamePID_deflatten_list_val :
  forall el from to, 
    map (fun '(x, y) => (renamePIDVal from to x, renamePIDVal from to y)) (deflatten_list el) =
    deflatten_list (map (renamePIDVal from to) el).
Proof.
  induction el using list_length_ind; destruct el; intros; simpl; auto.
  destruct el; auto. simpl.
  do 2 f_equal. rewrite H. reflexivity. slia.
Qed.

(** * PID renaming and pattern matching *)

(** Decoded segment values (integers, bitstrings) never contain PIDs. *)
Lemma decode_bits_pidfree : forall bits type unit sign endi dv,
  decode_bits bits type unit sign endi = Matches dv ->
  forall from to, renamePIDVal from to dv = dv.
Proof.
  unfold decode_bits. intros. destruct type; try discriminate;
    try (inv H; reflexivity).
  case_match; inv H; reflexivity.
Qed.

(** Matching the decoded value of a segment binds no PIDs, so renaming PIDs
    in the bindings is the identity. *)
Lemma bind_decode_pidfree : forall p bits type unit sign endi from to,
  (forall v, match_pattern p (renamePIDVal from to v) =
             fmap (map (renamePIDVal from to)) (match_pattern p v)) ->
  fmap (map (renamePIDVal from to))
    (bind_match (decode_bits bits type unit sign endi) (match_pattern p)) =
  bind_match (decode_bits bits type unit sign endi) (match_pattern p).
Proof.
  intros p bits type unit sign endi from to Hp.
  rewrite map_match_bind_id.
  destruct (decode_bits bits type unit sign endi) eqn:E; try reflexivity.
  simpl. specialize (Hp v). erewrite decode_bits_pidfree in Hp; [|exact E].
  symmetry. exact Hp.
Qed.

(** Matching a bitstring never binds PIDs, so renaming PIDs in the bindings
    is a no-op. *)
Lemma match_PBin_pidfree : forall l from to,
  Forall (fun seg => forall v, match_pattern (seg_val seg) (renamePIDVal from to v) =
            fmap (map (renamePIDVal from to)) (match_pattern (seg_val seg) v)) l ->
  forall bits,
    fmap (map (renamePIDVal from to)) (match_pattern (PBin l) (VBitstring bits)) =
    match_pattern (PBin l) (VBitstring bits).
Proof.
  intros l from to H. induction H; intros bits; simpl.
  * destruct (bvn_n bits =? 0)%N; reflexivity.
  * destruct x as [v s u t sg en]. simpl in *.
    destruct s; try reflexivity.
    destruct (null l && Lit_beq l0 "all"%string) eqn:Hb.
    - apply (bind_decode_pidfree v bits t (N.of_nat u) sg en from to H).
    - destruct l0 as [a|z]; [reflexivity|].
      destruct ((z <? 0)%Z || (bvn_n bits <? Z.to_N z * N.of_nat u)%N) eqn:Hc; [reflexivity|].
      rewrite map_match_and_app.
      rewrite (bind_decode_pidfree v _ t (N.of_nat u) sg en from to H).
      rewrite IHForall. reflexivity.
Qed.

(** Matching a renamed value results in the renamed bindings. *)
Lemma renamePID_match_pattern_eq : forall p v from to,
  match_pattern p (renamePIDVal from to v) =
  fmap (map (renamePIDVal from to)) (match_pattern p v).
Proof.
  intros p. induction p using Pat_ind_weakened with
    (Q := Forall (fun p => forall v from to, match_pattern p (renamePIDVal from to v) =
            fmap (map (renamePIDVal from to)) (match_pattern p v)))
    (R := Forall (PBoth (fun p => forall v from to, match_pattern p (renamePIDVal from to v) =
            fmap (map (renamePIDVal from to)) (match_pattern p v))))
    (T := Forall (fun seg => forall v from to, match_pattern (seg_val seg) (renamePIDVal from to v) =
            fmap (map (renamePIDVal from to)) (match_pattern (seg_val seg) v))).
  all: try (intros v from to; destruct v; simpl; auto).
  all: try (destruct (from =? p); reflexivity).
  * destruct Lit_beq; reflexivity.
  * rewrite IHp1, IHp2, map_match_and_app. reflexivity.
  * revert l0. induction IHp; intros l0; destruct l0; simpl; try reflexivity.
    rewrite H, IHIHp, map_match_and_app. reflexivity.
  * revert l0. induction IHp; intros l0.
    - destruct l0 as [|[v1 v2] l0]; reflexivity.
    - destruct x as [p p0]; destruct H as [H_1 H_2]; simpl in H_1, H_2.
      destruct l0 as [|[v1 v2] l0]; simpl; [reflexivity|].
      rewrite H_1, H_2, IHIHp.
      rewrite map_match_and_app, map_match_and_app. reflexivity.
  * symmetry. apply (match_PBin_pidfree l from to).
    eapply Forall_impl; [exact IHp|]. intros seg Hseg v. apply Hseg.
  * constructor; auto.
  * constructor; auto.
  * constructor; auto.
  * constructor; auto.
  * constructor; auto.
  * constructor; auto.
Qed.

(** Successful matches are preserved by renaming PIDs in the value. *)
Proposition renamePID_match_pattern :
  forall p v vs', match_pattern p v = Matches vs' ->
    forall from to,
      match_pattern p (renamePIDVal from to v) = Matches (map (renamePIDVal from to) vs').
Proof.
  intros. rewrite renamePID_match_pattern_eq, H. reflexivity.
Qed.

(** Failed matches are preserved by renaming PIDs in the value. *)
Proposition renamePID_nomatch_pattern :
  forall p v, match_pattern p v = NotMatches ->
    forall from to,
      match_pattern p (renamePIDVal from to v) = NotMatches.
Proof.
  intros. rewrite renamePID_match_pattern_eq, H. reflexivity.
Qed.

(** Matching a list of renamed values results in the renamed bindings. *)
Lemma renamePID_match_pattern_list_eq : forall lp vs from to,
  match_pattern_list lp (map (renamePIDVal from to) vs) =
  fmap (map (renamePIDVal from to)) (match_pattern_list lp vs).
Proof.
  induction lp; destruct vs; intros; simpl; try reflexivity.
  rewrite renamePID_match_pattern_eq, IHlp, map_match_and_app.
  reflexivity.
Qed.

(** Successful list matches are preserved by renaming PIDs in the values. *)
Corollary renamePID_match_pattern_list :
  forall lp vs vs', match_pattern_list lp vs = Matches vs' ->
    forall from to,
      match_pattern_list lp (map (renamePIDVal from to) vs) = Matches (map (renamePIDVal from to) vs').
Proof.
  intros. rewrite renamePID_match_pattern_list_eq, H. reflexivity.
Qed.

(** Failed list matches are preserved by renaming PIDs in the values. *)
Corollary renamePID_nomatch_pattern_list :
  forall lp vs, match_pattern_list lp vs = NotMatches ->
    forall from to,
      match_pattern_list lp (map (renamePIDVal from to) vs) = NotMatches.
Proof.
  intros. rewrite renamePID_match_pattern_list_eq, H. reflexivity.
Qed.

(** Renaming PIDs inside patterns (only the sizes of binary segments can
    contain values) does not influence matching: sizes only matter if they are
    literals, which are not changed by the PID renaming. *)
Lemma match_PBin_renamePIDPat : forall l from to,
  Forall (fun seg => forall v, match_pattern (renamePIDPat from to (seg_val seg)) v =
                               match_pattern (seg_val seg) v) l ->
  forall bits,
    match_pattern (renamePIDPat from to (PBin l)) (VBitstring bits) =
    match_pattern (PBin l) (VBitstring bits).
Proof.
  intros l from to H. induction H; intros bits; simpl.
  * reflexivity.
  * destruct x as [v s u t sg en]. simpl in *.
    destruct s; try reflexivity.
    all: try (simpl; destruct (from =? p); reflexivity).
    simpl. rewrite null_map.
    destruct (null l && Lit_beq l0 "all"%string) eqn:Hb.
    - destruct (decode_bits bits t (N.of_nat u) sg en) as [v0| |]; simpl; try rewrite H; reflexivity.
    - destruct l0 as [a|z]; [reflexivity|].
      destruct ((z <? 0)%Z || (bvn_n bits <? Z.to_N z * N.of_nat u)%N); [reflexivity|].
      rewrite IHForall.
      destruct (decode_bits (bv_extract (bvn_n bits - Z.to_N z * N.of_nat u) (Z.to_N z * N.of_nat u) (bvn_val bits)) t (N.of_nat u) sg en) as [v0| |];
        simpl; try rewrite H; reflexivity.
Qed.

(** PID renaming in patterns does not change the result of matching. *)
Lemma renamePIDPat_match_pattern : forall p v from to,
  match_pattern (renamePIDPat from to p) v = match_pattern p v.
Proof.
  intros p. induction p using Pat_ind_weakened with
    (Q := Forall (fun p => forall v from to, match_pattern (renamePIDPat from to p) v = match_pattern p v))
    (R := Forall (PBoth (fun p => forall v from to, match_pattern (renamePIDPat from to p) v = match_pattern p v)))
    (T := Forall (fun seg => forall v from to, match_pattern (renamePIDPat from to (seg_val seg)) v = match_pattern (seg_val seg) v)).
  all: try (intros v from to; destruct v; simpl; auto).
  * rewrite IHp1, IHp2. reflexivity.
  * revert l0. induction IHp; intros l0; destruct l0; simpl; try reflexivity.
    rewrite H, IHIHp. reflexivity.
  * revert l0. induction IHp; intros l0.
    - destruct l0 as [|[v1 v2] l0]; reflexivity.
    - destruct x as [p p0]; destruct H as [H_1 H_2]; simpl in H_1, H_2.
      destruct l0 as [|[v1 v2] l0]; simpl; [reflexivity|].
      rewrite H_1, H_2, IHIHp. reflexivity.
  * apply match_PBin_renamePIDPat. eapply Forall_impl; [exact IHp|]. intros seg Hseg v. apply Hseg.
  * constructor; auto.
  * constructor; auto.
  * constructor; auto.
  * constructor; auto.
  * constructor; auto.
  * constructor; auto.
Qed.

(** PID renaming in lists of patterns does not change the result of matching. *)
Lemma renamePIDPat_match_pattern_list : forall lp vs from to,
  match_pattern_list (map (renamePIDPat from to) lp) vs = match_pattern_list lp vs.
Proof.
  induction lp; destruct vs; intros; simpl; try reflexivity.
  rewrite renamePIDPat_match_pattern, IHlp. reflexivity.
Qed.

(** * PID renaming and the comparison of values *)

(** Renaming PIDs in a value results in an equal value according to `Val_eqb`,
    since `Val_eqb` is weakened for PIDs (it considers all PIDs equal), see
    `Equalities.v`. *)
Proposition renamePID_Val_eqb :
  forall v from to,
    v =ᵥ renamePIDVal from to v = true.
Proof.
  valinduction; intros; simpl; auto.
  2: try now destruct Nat.eqb eqn:P.
  * apply Lit_eqb_refl.
  * erewrite IHv1, IHv2. reflexivity.
  * induction IHv; simpl; auto.
    now erewrite IHIHv, H.
  * induction IHv; simpl; try reflexivity. destruct x; auto.
    destruct H. simpl in *. now erewrite IHIHv, H, H0.
  * apply Nat.eqb_refl.
  * destruct n. simpl. now do 2 rewrite Nat.eqb_refl.
  * apply Nat.eqb_refl.
  * apply bvn_eqb_refl.
Qed.

(** PID renaming does not change the result of `Val_eqb`. *)
Proposition renamePID_Val_eqb_alt :
  forall v v' from to, v =ᵥ v' = renamePIDVal from to v =ᵥ renamePIDVal from to v'.
Proof.
  valinduction; try destruct v'; intros; simpl; auto.
  all: try now destruct Nat.eqb eqn:P.
  * repeat break_match_goal; auto.
  * erewrite IHv1, IHv2. reflexivity.
  * revert l0. induction IHv; destruct l0; simpl; auto.
    now erewrite IHIHv, H.
  * revert l0. induction IHv; destruct l0; simpl; auto.
    - destruct x; auto.
    - destruct x; simpl. destruct H, p. simpl in *. now erewrite IHIHv, H, H0.
Qed.

(** PID renaming does not change the result of `Val_ltb`. *)
Proposition renamePID_Val_ltb :
  forall v v' from to, v <ᵥ v' = renamePIDVal from to v <ᵥ renamePIDVal from to v'.
Proof.
  valinduction; try destruct v'; intros; simpl; auto.
  all: try now destruct Nat.eqb eqn:P.
  * repeat break_match_goal; auto.
  * by rewrite <- renamePID_Val_eqb_alt, <- IHv1, <- IHv2.
  * rewrite !length_map. do 2 f_equal.
    revert l0. induction IHv as [|x l Hx _ IH]; intros [|x' l0]; simpl; try reflexivity.
    by rewrite <- renamePID_Val_eqb_alt, <- IH, <- Hx.
  * rewrite !length_map. do 3 f_equal; [|f_equal].
    (* the keys are equal *)
    2: {
      clear IHv. revert l0.
      induction l as [|[x y] l IH]; intros [|[x' y'] l0]; simpl; try reflexivity.
      by rewrite <- renamePID_Val_eqb_alt, IH.
    }
    (* the keys (first goal) and the values (second goal) are ordered *)
    all: revert l0; induction IHv as [|[x y] l [Hx Hy] _ IH];
      intros [|[x' y'] l0]; simpl in *; try reflexivity.
    - by rewrite <- renamePID_Val_eqb_alt, IH, <- Hx.
    - by rewrite <- renamePID_Val_eqb_alt, IH, <- Hy.
Qed.

(** PID renaming commutes with the normalisation of maps. *)
Lemma renamePID_make_val_map :
  forall vs from to,
  map (fun '(x, y) => (renamePIDVal from to x, renamePIDVal from to y))
         (make_val_map vs) =
  make_val_map (map (fun '(x, y) => (renamePIDVal from to x, renamePIDVal from to y))
         vs).
Proof.
  induction vs; intros; simpl; auto.
  destruct a. specialize (IHvs from to).
  rewrite <- IHvs. clear IHvs.
  (* map_insert *)
  remember (make_val_map vs) as vl. clear Heqvl vs.
  revert v v0 from to.
  induction vl; intros; simpl; auto.
  destruct a. erewrite (renamePID_Val_eqb_alt _ _ from to), (renamePID_Val_ltb _ _ from to).
  repeat break_match_goal; simpl; eauto.
  now rewrite IHvl.
Qed.

(** * PID renaming and the simulated BIFs

    The lemmas `renamePID_eval_*` state that the simulated BIFs commute with
    PID renaming: evaluating them on renamed arguments gives the renamed
    result. *)

(** Case-splits on the first PID equality test `if a =? b then _ else _` of
    the goal (as produced by renaming a PID). The `as` variant also names
    the resulting equation. *)
Tactic Notation "destruct_pid_equality" :=
  match goal with
  | |- context [if ?a =? ?b then _ else _] => destruct (a =? b)
  end.
Tactic Notation "destruct_pid_equality" "as" ident(EQ) :=
  match goal with
  | |- context [if ?a =? ?b then _ else _] => destruct (a =? b) eqn:EQ
  end.

(** Case-splits on the constructor of the value `v`, and solves the goals which
    can be decided by computation (`reflexivity`), potentially after checking
    whether a PID is the renamed one. *)
Tactic Notation "destruct_bif_arg" constr(v) :=
  destruct v as [|[?a|?z]|?p|?v1 ?v2|?l|?l|?x|?n|?ext ?id ?vl ?e|?b]; simpl;
  try reflexivity; try (destruct_pid_equality; reflexivity).

(** Evaluating an arithmetic BIF on renamed arguments gives the renamed
    result. *)
Lemma renamePID_eval_arith :
  forall m f vs from to,
    eval_arith m f (map (renamePIDVal from to) vs) =
    renamePIDRed from to (eval_arith m f vs).
Proof.
  intros. unfold eval_arith.
  destruct vs as [|v1 [|v2 [|v3 vs]]]; case_match; simpl; try reflexivity.
  all: destruct_bif_arg v1.
  all: destruct_bif_arg v2.
  all: by destruct z0.
Qed.

(** Evaluating a logical BIF on renamed arguments gives the renamed
    result. *)
Lemma renamePID_eval_logical :
  forall m f vs from to,
    eval_logical m f (map (renamePIDVal from to) vs) =
    renamePIDRed from to (eval_logical m f vs).
Proof.
  intros. unfold eval_logical.
  assert (Htrue : forall v, v.⟦from ↦ to⟧ᵥ =ᵥ VLit "true"%string = v =ᵥ VLit "true"%string)
    by (intros v; symmetry; exact (renamePID_Val_eqb_alt v (VLit "true"%string) from to)).
  assert (Hfalse : forall v, v.⟦from ↦ to⟧ᵥ =ᵥ VLit "false"%string = v =ᵥ VLit "false"%string)
    by (intros v; symmetry; exact (renamePID_Val_eqb_alt v (VLit "false"%string) from to)).
  destruct vs as [|v1 [|v2 [|v3 vs]]]; case_match; cbn [map];
    rewrite ?Htrue, ?Hfalse; repeat case_match; reflexivity.
Qed.

(** Evaluating an equality BIF on renamed arguments gives the renamed
    result. *)
Lemma renamePID_eval_equality :
  forall m f vs from to,
    eval_equality m f (map (renamePIDVal from to) vs) =
    renamePIDRed from to (eval_equality m f vs).
Proof.
  intros. unfold eval_equality.
  destruct vs as [|v1 [|v2 [|v3 vs]]]; case_match; cbn [map];
    rewrite <- ?renamePID_Val_eqb_alt; repeat case_match; reflexivity.
Qed.

(** Evaluating a comparison BIF on renamed arguments gives the renamed
    result. *)
Lemma renamePID_eval_cmp :
  forall m f vs from to,
    eval_cmp m f (map (renamePIDVal from to) vs) =
    renamePIDRed from to (eval_cmp m f vs).
Proof.
  intros. unfold eval_cmp.
  destruct vs as [|v1 [|v2 [|v3 vs]]]; case_match; cbn [map];
    rewrite <- ?renamePID_Val_eqb_alt, <- ?renamePID_Val_ltb;
    repeat case_match; reflexivity.
Qed.

(** Evaluating `hd` or `tl` on a renamed argument gives the renamed
    result. *)
Lemma renamePID_eval_hd_tl :
  forall m f vs from to,
    eval_hd_tl m f (map (renamePIDVal from to) vs) =
    renamePIDRed from to (eval_hd_tl m f vs).
Proof.
  intros. unfold eval_hd_tl.
  destruct vs as [|v1 [|v2 vs]]; case_match; simpl; try reflexivity.
  all: destruct_bif_arg v1.
Qed.

(** Evaluating a bitstring size BIF on renamed arguments gives the renamed
    result. *)
Lemma renamePID_eval_bin_size :
  forall m f vs from to,
    eval_bin_size m f (map (renamePIDVal from to) vs) =
    renamePIDRed from to (eval_bin_size m f vs).
Proof.
  intros. unfold eval_bin_size.
  destruct vs as [|v1 [|v2 vs]]; case_match; simpl; try reflexivity.
  all: destruct_bif_arg v1.
Qed.

(** PID renaming commutes with converting meta-level lists to Core Erlang
    lists. *)
Lemma renamePID_meta_to_cons : forall l from to,
  renamePIDVal from to (meta_to_cons l) = meta_to_cons (map (renamePIDVal from to) l).
Proof.
  induction l; intros; simpl; auto. now rewrite IHl.
Qed.

(** Integer literals do not contain PIDs. *)
Lemma renamePID_map_lit_integer : forall l from to,
  map (renamePIDVal from to) (map (VLit ∘ Integer) l) = map (VLit ∘ Integer) l.
Proof.
  induction l; intros; simpl; auto. now rewrite IHl.
Qed.

(** Evaluating a bitstring-to-list conversion BIF on renamed arguments gives
    the renamed result. *)
Lemma renamePID_eval_bin_to_list :
  forall m f vs from to,
    eval_bin_to_list m f (map (renamePIDVal from to) vs) =
    renamePIDRed from to (eval_bin_to_list m f vs).
Proof.
  intros. unfold eval_bin_to_list.
  destruct vs as [|v1 [|v2 vs]]; case_match; simpl; try reflexivity.
  all: destruct_bif_arg v1.
  * destruct (_ =? 0)%N; simpl; [|reflexivity].
    now rewrite renamePID_meta_to_cons, renamePID_map_lit_integer.
  * rewrite renamePID_meta_to_cons, map_app, renamePID_map_lit_integer.
    destruct (_ =? 0)%N; reflexivity.
Qed.

(** Evaluating a type checking BIF on renamed arguments gives the renamed
    result. *)
Lemma renamePID_eval_check :
  forall m f vs from to,
    eval_check m f (map (renamePIDVal from to) vs) =
    renamePIDRed from to (eval_check m f vs).
Proof.
  intros. unfold eval_check.
  assert (Htrue : forall v, v.⟦from ↦ to⟧ᵥ =ᵥ VLit "true"%string = v =ᵥ VLit "true"%string)
    by (intros v; symmetry; exact (renamePID_Val_eqb_alt v (VLit "true"%string) from to)).
  assert (Hfalse : forall v, v.⟦from ↦ to⟧ᵥ =ᵥ VLit "false"%string = v =ᵥ VLit "false"%string)
    by (intros v; symmetry; exact (renamePID_Val_eqb_alt v (VLit "false"%string) from to)).
  destruct vs as [|v1 [|v2 [|v3 vs]]]; case_match; cbn [map];
    rewrite ?Htrue, ?Hfalse; try reflexivity.
  (* is_boolean *)
  4: by case_match.
  all: destruct_bif_arg v1.
  (* is_binary *)
  1: by case_match.
  (* is_function/2 *)
  all: destruct_bif_arg v2.
  all: try (repeat destruct_pid_equality; reflexivity).
  all: destruct (_ <? 0)%Z; simpl; try destruct_pid_equality; try reflexivity.
  by case_match.
Qed.

(** Evaluating `fun_info` on renamed arguments gives the renamed result. *)
Lemma renamePID_eval_funinfo :
  forall vs from to,
    eval_funinfo (map (renamePIDVal from to) vs) =
    renamePIDRed from to (eval_funinfo vs).
Proof.
  intros. unfold eval_funinfo.
  destruct vs as [|v1 [|v2 [|v3 vs]]]; simpl; try reflexivity.
  all: destruct_bif_arg v1.
  assert (Harity : v2.⟦from ↦ to⟧ᵥ =ᵥ VLit "arity"%string = v2 =ᵥ VLit "arity"%string)
    by (symmetry; exact (renamePID_Val_eqb_alt v2 (VLit "arity"%string) from to)).
  rewrite Harity. case_match; reflexivity.
Qed.

(** PID renaming does not change whether a value is a proper list. *)
Lemma renamePID_is_shallow_proper_list :
  forall v from to, is_shallow_proper_list v = is_shallow_proper_list (renamePIDVal from to v).
Proof.
  induction v; intros; simpl; try reflexivity.
  * by case_match.
  * by erewrite IHv2.
Qed.

(** Splitting a renamed list results in the renamed parts. *)
Lemma renamePID_split_cons : forall n v from to,
  split_cons n (renamePIDVal from to v) =
  match split_cons n v with
  | Some (l1, l2) => Some (renamePIDVal from to l1, renamePIDVal from to l2)
  | None => None
  end.
Proof.
  induction n; intros; simpl; try reflexivity.
  destruct v; simpl; try reflexivity.
  - destruct (_ =? _); reflexivity.
  - rewrite IHn. destruct split_cons as [[l1 l2]|]; reflexivity.
Qed.

(** PID renaming commutes with `eval_append`. *)
Lemma renamePID_eval_append : forall v1 v2 from to,
  eval_append v1.⟦from ↦ to⟧ᵥ v2.⟦from ↦ to⟧ᵥ = renamePIDRed from to (eval_append v1 v2).
Proof.
  induction v1; intros; simpl; try reflexivity.
  * destruct_pid_equality; reflexivity.
  * rewrite IHv1_2. destruct eval_append as [| [|? []] | [[? ?] ?] |]; reflexivity.
Qed.

(** PID renaming commutes with `subtract_elem`. *)
Lemma renamePID_subtract_elem : forall v1 v2 from to,
  subtract_elem v1.⟦from ↦ to⟧ᵥ v2.⟦from ↦ to⟧ᵥ = (subtract_elem v1 v2).⟦from ↦ to⟧ᵥ.
Proof.
  induction v1; intros; simpl; try reflexivity.
  * by destruct_pid_equality.
  * rewrite <- !renamePID_Val_eqb_alt. case_match; [reflexivity|].
    by rewrite IHv1_2.
Qed.

(** PID renaming commutes with `eval_subtract`. *)
Lemma renamePID_eval_subtract : forall v2 v1 from to,
  eval_subtract v1.⟦from ↦ to⟧ᵥ v2.⟦from ↦ to⟧ᵥ = renamePIDRed from to (eval_subtract v1 v2).
Proof.
  induction v2; intros; simpl; rewrite ?andb_false_r; simpl;
    try destruct_pid_equality; simpl; rewrite ?andb_false_r; try reflexivity.
  * rewrite <- renamePID_is_shallow_proper_list. by case_match.
  * rewrite <- !renamePID_is_shallow_proper_list. case_match; [|reflexivity].
    by rewrite renamePID_subtract_elem, IHv2_2.
Qed.

(** Evaluating a list transformation BIF (`++`, `--`, `split`) on renamed
    arguments gives the renamed result. *)
Lemma renamePID_eval_transform_list :
  forall m f vs from to,
    eval_transform_list m f (map (renamePIDVal from to) vs) =
    renamePIDRed from to (eval_transform_list m f vs).
Proof.
  intros. unfold eval_transform_list.
  destruct vs as [|v1 [|v2 [|v3 vs]]]; case_match; simpl; try reflexivity.
  * apply renamePID_eval_append.
  * apply renamePID_eval_subtract.
  * (* eval_split *)
    destruct_bif_arg v1. rewrite renamePID_split_cons.
    destruct_bif_arg v2.
    all: case_match; simpl; try reflexivity.
    all: by destruct split_cons as [[l1 l2]|].
Qed.

(** Evaluating `element` or `setelement` on renamed arguments gives the
    renamed result. *)
Lemma renamePID_eval_elem_tuple :
  forall m f vs from to,
    eval_elem_tuple m f (map (renamePIDVal from to) vs) =
    renamePIDRed from to (eval_elem_tuple m f vs).
Proof.
  intros. unfold eval_elem_tuple.
  destruct vs as [|v1 [|v2 [|v3 [|v4 vs]]]]; case_match; simpl; try reflexivity.
  all: destruct_bif_arg v1.
  all: destruct_bif_arg v2.
  all: destruct z; simpl; try reflexivity.
  * rewrite nth_error_map. by destruct nth_error.
  * rewrite replace_nth_error_map. by destruct replace_nth_error.
Qed.

(** PID renaming commutes with converting Core Erlang lists to meta-level
    lists. *)
Lemma renamePID_mk_list : forall v from to,
  mk_list (renamePIDVal from to v) = option_map (map (renamePIDVal from to)) (mk_list v).
Proof.
  induction v; intros; simpl; try reflexivity.
  * now destruct Nat.eqb.
  * rewrite IHv2. destruct (mk_list v2); reflexivity.
Qed.

(** Evaluating a list-tuple conversion BIF on renamed arguments gives the
    renamed result. *)
Lemma renamePID_eval_list_tuple :
  forall m f vs from to,
    eval_list_tuple m f (map (renamePIDVal from to) vs) =
    renamePIDRed from to (eval_list_tuple m f vs).
Proof.
  intros. unfold eval_list_tuple.
  destruct vs as [|v1 [|v2 vs]]; case_match; simpl; try reflexivity.
  * destruct_bif_arg v1. by rewrite <- renamePID_meta_to_cons.
  * rewrite renamePID_mk_list. by destruct mk_list.
Qed.

(** PID renaming does not change character lists. *)
Lemma renamePID_mk_ascii_list :
  forall v from to,
    mk_ascii_list v = mk_ascii_list (renamePIDVal from to v).
Proof.
  intros. induction v; simpl; try reflexivity.
  * case_match; reflexivity.
  * rewrite IHv2. destruct v1; simpl; try reflexivity.
    destruct Nat.eqb; reflexivity.
Qed.

(** PID renaming does not change byte lists. *)
Lemma renamePID_mk_byte_list :
  forall v from to,
    mk_byte_list v = mk_byte_list (renamePIDVal from to v).
Proof.
  intros. induction v; simpl; try reflexivity.
  * case_match; reflexivity.
  * rewrite IHv2. destruct v1; simpl; try reflexivity.
    destruct Nat.eqb; reflexivity.
Qed.

(** Strings converted to lists do not contain PIDs. *)
Lemma renamePID_string_to_vcons :
  forall s from to,
    renamePIDVal from to (string_to_vcons s) = string_to_vcons s.
Proof.
  induction s; intros; simpl.
  * reflexivity.
  * rewrite IHs; reflexivity.
Qed.

(** Evaluating a conversion BIF of `eval_convert` (e.g., `list_to_atom`) on
    renamed arguments gives the renamed result and side effect. *)
Lemma renamePID_eval_convert :
  forall m f vs from to,
    eval_convert m f (map (renamePIDVal from to) vs) =
    (renamePIDRed from to (fst (eval_convert m f vs)),
     fmap (fun e => (fst e, map (renamePIDVal from to) (snd e))) (snd (eval_convert m f vs))).
Proof.
  intros. unfold eval_convert.
  destruct vs as [|v1 [|v2 [|v3 vs]]]; case_match; simpl; try reflexivity.
  (* list_to_atom *)
  1: { rewrite <- renamePID_mk_ascii_list. by case_match. }
  all: destruct_bif_arg v1.
  all: try destruct_bif_arg v2.
  * (* integer_to_list/1 *)
    by rewrite renamePID_string_to_vcons.
  * (* integer_to_list/2 *)
    case_match; simpl; [reflexivity|]. by rewrite renamePID_string_to_vcons.
Qed.

(** Evaluating `length` on a renamed argument gives the renamed result. *)
Lemma renamePID_eval_length :
  forall vs from to,
    eval_length (map (renamePIDVal from to) vs) =
    renamePIDRed from to (eval_length vs).
Proof.
  intros. unfold eval_length.
  destruct vs as [|v1 [|v2 vs]]; simpl; try reflexivity.
  assert (Hlen : len v1.⟦from ↦ to⟧ᵥ = len v1). {
    clear. induction v1; simpl; try reflexivity.
    * by destruct_pid_equality.
    * by rewrite IHv1_2.
  }
  rewrite Hlen. by case_match.
Qed.

(** Evaluating `tuple_size` on a renamed argument gives the renamed
    result. *)
Lemma renamePID_eval_tuple_size :
  forall vs from to,
    eval_tuple_size (map (renamePIDVal from to) vs) =
    renamePIDRed from to (eval_tuple_size vs).
Proof.
  intros. unfold eval_tuple_size.
  destruct vs as [|v1 [|v2 vs]]; simpl; try reflexivity.
  all: destruct_bif_arg v1.
  by rewrite length_map.
Qed.

(** Evaluating an IO BIF on renamed arguments gives the renamed result and
    the renamed side effect. *)
Lemma renamePID_eval_io :
  forall m f vs from to,
    eval_io m f (map (renamePIDVal from to) vs) =
    (renamePIDRed from to (fst (eval_io m f vs)),
     fmap (fun e => (fst e, map (renamePIDVal from to) (snd e))) (snd (eval_io m f vs))).
Proof.
  intros. unfold eval_io.
  destruct vs as [|v1 [|v2 [|v3 vs]]]; case_match; reflexivity.
Qed.

(** Concurrent BIFs: in the sequential semantics, they only raise `undef`
    for wrong arities. *)
Lemma renamePID_eval_concurrent :
  forall m f vs class reas det,
    eval_concurrent m f vs = Some (class, reas, det) ->
    forall from to,
      eval_concurrent m f (map (renamePIDVal from to) vs) = Some (class, renamePIDVal from to reas, renamePIDVal from to det).
Proof.
  intros * Heval from to. unfold eval_concurrent in *.
  destruct vs as [|v1 [|v2 [|v3 vs]]]; case_match; by inv Heval.
Qed.

(** Evaluating an exception raising BIF (`error`, `exit`, `throw`) on renamed
    arguments raises the renamed exception. *)
Lemma renamePID_eval_error :
  forall m f vs class reas det,
    eval_error m f vs = Some (class, reas, det) ->
    forall from to,
      eval_error m f (map (renamePIDVal from to) vs) = Some (class, renamePIDVal from to reas, renamePIDVal from to det).
Proof.
  intros * Heval from to. unfold eval_error in *.
  destruct vs as [|v1 [|v2 [|v3 [|v4 vs]]]]; case_match; by inv Heval.
Qed.

(** PID renaming commutes with `map_put`. *)
Lemma renamePID_map_put : forall l k v from to,
  map (λ '(x, y), (x .⟦ from ↦ to ⟧ᵥ, y .⟦ from ↦ to ⟧ᵥ)) (map_put k v l) =
  map_put k.⟦ from ↦ to ⟧ᵥ v.⟦ from ↦ to ⟧ᵥ
          (map (λ '(x, y), (x .⟦ from ↦ to ⟧ᵥ, y .⟦ from ↦ to ⟧ᵥ)) l).
Proof.
  induction l as [|[k' v'] l IH]; intros; simpl; auto.
  rewrite <- renamePID_Val_ltb, <- renamePID_Val_eqb_alt.
  destruct (k <ᵥ k'); simpl; auto.
  destruct (k =ᵥ k'); simpl; auto.
  now rewrite IH.
Qed.

(** PID renaming commutes with `map_get`. *)
Lemma renamePID_map_get : forall l k from to,
  map_get k.⟦ from ↦ to ⟧ᵥ (map (λ '(x, y), (x .⟦ from ↦ to ⟧ᵥ, y .⟦ from ↦ to ⟧ᵥ)) l) =
  option_map (renamePIDVal from to) (map_get k l).
Proof.
  induction l as [|[k' v'] l IH]; intros; simpl; auto.
  rewrite <- renamePID_Val_ltb, <- renamePID_Val_eqb_alt.
  destruct (k' <ᵥ k); simpl; auto.
  destruct (k =ᵥ k'); simpl; auto.
Qed.

(** PID renaming commutes with inserting a list of keys into a map. *)
Lemma renamePID_fold_map_put : forall l value from to m,
  map (λ '(x, y), (x .⟦ from ↦ to ⟧ᵥ, y .⟦ from ↦ to ⟧ᵥ))
      (fold_left (λ m0 k, map_put k value m0) l m) =
  fold_left (λ m0 k, map_put k value.⟦ from ↦ to ⟧ᵥ m0) (map (renamePIDVal from to) l)
            (map (λ '(x, y), (x .⟦ from ↦ to ⟧ᵥ, y .⟦ from ↦ to ⟧ᵥ)) m).
Proof.
  induction l; intros; simpl; auto.
  rewrite IHl. now rewrite renamePID_map_put.
Qed.

(** Evaluating a map BIF on renamed arguments gives the renamed result. *)
Lemma renamePID_eval_map_bifs :
  forall m f vs from to,
    eval_map_bifs m f (map (renamePIDVal from to) vs) =
    renamePIDRed from to (eval_map_bifs m f vs).
Proof.
  intros. unfold eval_map_bifs.
  case_match; try reflexivity.
  * (* get *)
    destruct vs as [|k [|mp [|d [|d2 ds]]]]; simpl; try reflexivity.
    all: destruct_bif_arg mp.
    all: rewrite renamePID_map_get; by destruct map_get.
  * (* put *)
    destruct vs as [|k [|v [|mp [|d ds]]]]; simpl; try reflexivity.
    destruct_bif_arg mp. by rewrite renamePID_map_put.
  * (* map_size *)
    destruct vs as [|mp [|d ds]]; simpl; try reflexivity.
    all: destruct_bif_arg mp. by rewrite length_map.
  * (* from_keys *)
    destruct vs as [|ks [|v [|d ds]]]; simpl; try reflexivity.
    rewrite renamePID_mk_list. destruct (mk_list ks); simpl; [|reflexivity].
    by rewrite renamePID_fold_map_put.
Qed.

(** PID renaming does not change the bits of an iolist. *)
Lemma renamePID_iolist_bits : forall v from to,
  iolist_bits (renamePIDVal from to v) = iolist_bits v.
Proof.
  induction v; intros; simpl; try reflexivity.
  * now destruct Nat.eqb.
  * pose proof (IHv1 from to) as H1. rewrite IHv2.
    destruct v1; simpl in H1 |- *; try rewrite ?H1; try reflexivity.
    destruct Nat.eqb; reflexivity.
Qed.

(** PID renaming commutes with `find_key` (used by `lists:keyfind` and
    `lists:keymember`). *)
Lemma renamePID_find_key : forall items key n from to,
  find_key key.⟦ from ↦ to ⟧ᵥ n (map (renamePIDVal from to) items) =
  option_map (renamePIDVal from to) (find_key key n items).
Proof.
  induction items; intros; simpl; auto.
  unfold find_key in *. simpl.
  destruct a; simpl; try (apply IHitems; fail).
  * destruct Nat.eqb; apply IHitems.
  * rewrite nth_error_map.
    destruct (nth_error l (Z.to_nat n - 1)) eqn:E; simpl.
    - rewrite <- renamePID_Val_eqb_alt.
      destruct (key =ᵥ v); simpl; auto.
    - apply IHitems.
Qed.

(** PID renaming does not change membership tests based on `Val_eqb`. *)
Lemma renamePID_existsb : forall items x from to,
  existsb (Val_eqb x.⟦ from ↦ to ⟧ᵥ) (map (renamePIDVal from to) items) =
  existsb (Val_eqb x) items.
Proof.
  induction items; intros; simpl; auto.
  rewrite <- renamePID_Val_eqb_alt, IHitems. reflexivity.
Qed.

(** PID renaming commutes with prepending a list to a Core Erlang list in
    reverse order. *)
Lemma renamePID_fold_cons : forall items tail from to,
  renamePIDVal from to (fold_left (λ acc x, VCons x acc) items tail) =
  fold_left (λ acc x, VCons x acc) (map (renamePIDVal from to) items) tail.⟦ from ↦ to ⟧ᵥ.
Proof.
  induction items; intros; simpl; auto.
Qed.

(** Evaluating a simulated function of the `lists` module on renamed
    arguments gives the renamed result. *)
Lemma renamePID_eval_lists_bifs :
  forall m f vs from to,
    eval_lists_bifs m f (map (renamePIDVal from to) vs) =
    renamePIDRed from to (eval_lists_bifs m f vs).
Proof.
  intros. unfold eval_lists_bifs.
  case_match; try reflexivity.
  * (* member *)
    destruct vs as [|x [|l [|d ds]]]; simpl; try reflexivity.
    rewrite renamePID_mk_list. destruct (mk_list l); simpl; [|reflexivity].
    rewrite renamePID_existsb. by case_match.
  * (* keyfind *)
    destruct vs as [|key [|pos [|l [|d ds]]]]; simpl; try reflexivity.
    rewrite renamePID_mk_list. destruct_bif_arg pos.
    destruct (mk_list l); simpl; [|reflexivity].
    case_match; [|reflexivity]. rewrite renamePID_find_key. by destruct find_key.
  * (* keymember *)
    destruct vs as [|key [|pos [|l [|d ds]]]]; simpl; try reflexivity.
    rewrite renamePID_mk_list. destruct_bif_arg pos.
    destruct (mk_list l); simpl; [|reflexivity].
    case_match; [|reflexivity]. rewrite renamePID_find_key. by destruct find_key.
  * (* reverse *)
    destruct vs as [|l [|tail [|d ds]]]; simpl; try reflexivity.
    all: rewrite renamePID_mk_list; destruct (mk_list l); simpl; try reflexivity.
    - by rewrite renamePID_meta_to_cons, map_rev.
    - by rewrite renamePID_fold_cons.
Qed.

(** Evaluating a tuple BIF of `eval_tuple_bifs` (e.g., `delete_element`) on
    renamed arguments gives the renamed result. *)
Lemma renamePID_eval_tuple_bifs :
  forall m f vs from to,
    eval_tuple_bifs m f (map (renamePIDVal from to) vs) =
    renamePIDRed from to (eval_tuple_bifs m f vs).
Proof.
  intros. unfold eval_tuple_bifs.
  destruct vs as [|v1 [|v2 [|v3 [|v4 vs]]]]; case_match; simpl; try reflexivity.
  all: destruct_bif_arg v1.
  all: try (by destruct_bif_arg v2).
  * (* size *)
    by rewrite length_map.
  * (* delete_element *)
    destruct_bif_arg v2. rewrite length_map. case_match; [|reflexivity].
    simpl. by rewrite map_app, firstn_map, skipn_map.
  * (* make_tuple *)
    case_match; [|reflexivity]. simpl. by rewrite map_repeat.
  * (* insert_element *)
    destruct_bif_arg v2. rewrite length_map. case_match; [|reflexivity].
    simpl. by rewrite map_app, firstn_map, map_cons, skipn_map.
Qed.

(** Evaluating `split_binary` on renamed arguments gives the renamed
    result. *)
Lemma renamePID_eval_split_binary :
  forall m f vs from to,
    eval_split_binary m f (map (renamePIDVal from to) vs) =
    renamePIDRed from to (eval_split_binary m f vs).
Proof.
  intros. unfold eval_split_binary.
  destruct vs as [|v1 [|v2 [|v3 vs]]]; case_match; simpl; try reflexivity.
  all: destruct_bif_arg v1.
  all: try destruct_bif_arg v2.
  by case_match.
Qed.

(** Evaluating a conversion BIF of `eval_conversion` (e.g.,
    `list_to_integer`) on renamed arguments gives the renamed result and side
    effect. *)
Lemma renamePID_eval_conversion :
  forall m f vs from to,
    eval_conversion m f (map (renamePIDVal from to) vs) =
    (renamePIDRed from to (fst (eval_conversion m f vs)),
     fmap (fun e => (fst e, map (renamePIDVal from to) (snd e))) (snd (eval_conversion m f vs))).
Proof.
  intros. unfold eval_conversion.
  destruct vs as [|v1 [|v2 [|v3 vs]]]; case_match; simpl; try reflexivity.
  all: rewrite <- ?renamePID_mk_byte_list, ?renamePID_iolist_bits.
  all: try (by destruct_bif_arg v1).
  all: try (by destruct_bif_arg v1; destruct_bif_arg v2).
  * (* list_to_integer/1 *)
    repeat case_match; reflexivity.
  * (* binary_to_integer/1 *)
    destruct_bif_arg v1. by case_match.
  * (* atom_to_list *)
    destruct_bif_arg v1. by rewrite renamePID_string_to_vcons.
  * (* list_to_binary *)
    destruct (iolist_bits v1); by destruct_bif_arg v1.
  * (* iolist_to_binary *)
    by case_match.
  * (* iolist_size *)
    by case_match.
  * (* list_to_integer/2 *)
    destruct_bif_arg v2. repeat case_match; reflexivity.
  * (* binary_to_integer/2 *)
    destruct_bif_arg v1. all: destruct_bif_arg v2. by case_match.
  * (* binary_to_atom *)
    destruct_bif_arg v1. all: destruct_bif_arg v2. by case_match.
Qed.

(** All simulated BIFs commute with PID renaming. *)
Proposition renamePID_eval :
  forall m f vs r eff',
    eval m f vs = Some (r, eff') ->
    forall from to,
      eval m f (map (renamePIDVal from to) vs) =
        Some (renamePIDRed from to r, fmap (fun e => (fst e, map (renamePIDVal from to) (snd e))) eff').
Proof.
  intros * Heval from to. unfold eval in *.
  case_match; inv Heval; try reflexivity.
  (* BIFs with no side effects *)
  all: try by rewrite ?renamePID_eval_arith, ?renamePID_eval_logical,
    ?renamePID_eval_equality, ?renamePID_eval_cmp, ?renamePID_eval_hd_tl,
    ?renamePID_eval_funinfo, ?renamePID_eval_length, ?renamePID_eval_elem_tuple,
    ?renamePID_eval_transform_list, ?renamePID_eval_list_tuple,
    ?renamePID_eval_tuple_size, ?renamePID_eval_check, ?renamePID_eval_bin_size,
    ?renamePID_eval_bin_to_list, ?renamePID_eval_lists_bifs,
    ?renamePID_eval_tuple_bifs, ?renamePID_eval_split_binary,
    ?renamePID_eval_map_bifs.
  (* BIFs with potential side effects *)
  all: try by rewrite ?renamePID_eval_io, ?renamePID_eval_convert,
    ?renamePID_eval_conversion, H1.
  (* exceptions and concurrent BIFs *)
  all: case_match; [|congruence]; destruct e as [[class reas] det]; inv H1.
  all: first [ by erewrite renamePID_eval_error by eassumption
             | by erewrite renamePID_eval_concurrent by eassumption ].
Qed.

(** The simulated primitive operations commute with PID renaming. *)
Proposition renamePID_primop_eval :
  forall f vs r eff',
    primop_eval f vs = Some (r, eff') ->
    forall from to,
      primop_eval f (map (renamePIDVal from to) vs) = Some (renamePIDRed from to r, fmap (fun e => (fst e, map (renamePIDVal from to) (snd e))) eff').
Proof.
  intros * Heval from to. unfold primop_eval, eval_primop_error in *.
  case_match; try by inv Heval.
  * (* match_fail *)
    destruct vs as [|v1 [|v2 vs]]; simpl in *; [congruence| |by repeat case_match].
    (* function_clause is converted *)
    destruct v1 as [| | | |[|v l]| | | | |]; try (by inv Heval).
    1: { inv Heval. simpl. by destruct_pid_equality. }
    destruct v as [|[]| | | | | | | |]; try (by inv Heval).
    - simpl in *. destruct (_ =? _)%string; by inv Heval.
    - inv Heval. simpl. by destruct_pid_equality.
  * (* raise *)
    destruct vs as [|v1 [|v2 [|v3 vs]]]; by inv Heval.
Qed.

(** * PID renaming and the reduction steps *)

(** PID renaming does not change bitstrings constructed from segment values. *)
Lemma renamePID_construct_bitstring : forall vs from to,
  construct_bitstring (map (renamePIDVal from to) vs) = construct_bitstring vs.
Proof.
  induction vs; intros; simpl; auto.
  destruct a; simpl; try reflexivity.
  * destruct (from =? p); reflexivity.
  * now rewrite IHvs.
Qed.

(** `create_result` commutes with PID renaming. *)
Corollary renamePID_create_result :
  forall vs ident r eff',
    create_result ident vs = Some (r, eff') ->
    forall from to, create_result (renamePIDFrameId from to ident)
                                  (map (renamePIDVal from to) vs) =
                                  Some (renamePIDRed from to r, fmap (fun e => (fst e, map (renamePIDVal from to) (snd e))) eff').
Proof.
  intros. destruct ident; simpl in *.
  * now inv H.
  * now inv H.
  * inv H. cbn.
    now rewrite <- renamePID_deflatten_list_val, renamePID_make_val_map.
  * rewrite renamePID_construct_bitstring.
    destruct (construct_bitstring vs); inv H; reflexivity.
  * destruct m, f; simpl in *.
    all: try (destruct (from =? p) eqn:P).
    all: try (destruct (from =? p0) eqn:P0).
    all: try (destruct l); try (destruct l0).
    (* calls with non-atom module or function names: badarg *)
    all: try (inv H; cbn; try rewrite P; try rewrite P0;
              rewrite renamePID_meta_to_cons; reflexivity).
    eapply renamePID_eval in H. simpl in H. exact H.
  * eapply renamePID_primop_eval in H. exact H.
  * rewrite length_map.
    destruct v; simpl. all: try now inv H.
    - destruct Nat.eqb eqn:P; inv H; cbn; now rewrite P.
    - break_match_hyp; try now inv H.
      inv H. simpl. rewrite split_renamePID_subst_exp, renamePID_subst_list_subst.
      unfold convert_to_closlist. repeat f_equal.
      rewrite map_map, map_app. f_equal. rewrite map_map.
      f_equal. extensionality x. destruct x, p. cbn. f_equal.
      (* arity mismatch: badarity carries the arguments *)
      inv H. cbn. now rewrite renamePID_meta_to_cons.
Qed.

(** PID renaming does not change the size of a segment value. *)
Lemma renamePID_get_bin_size : forall v unit default from to,
  get_bin_size (renamePIDVal from to v) unit default = get_bin_size v unit default.
Proof.
  intros. destruct v; cbn; try destruct_pid_equality; reflexivity.
Qed.

(** Converting segments to bitstrings commutes with PID renaming. *)
Lemma renamePID_segment_to_bitstring : forall v vsize unit type endian r from to,
  segment_to_bitstring v vsize unit type endian = Some r ->
  segment_to_bitstring (renamePIDVal from to v) (renamePIDVal from to vsize) unit type endian =
  Some (renamePIDRed from to r).
Proof.
  intros * H. rewrite <- (fmap_Some_2 (renamePIDRed from to) _ _ H). clear H.
  unfold segment_to_bitstring. destruct type; try reflexivity.
  * (* IntType *)
    destruct_bif_arg vsize. case_match; [reflexivity|].
    destruct_bif_arg v. by destruct endian.
  * (* BinaryType *)
    destruct_bif_arg v. rewrite renamePID_get_bin_size.
    case_match; [|reflexivity]. by case_match.
  * (* BitstringType *)
    case_match; [|reflexivity].
    destruct_bif_arg v. rewrite renamePID_get_bin_size.
    case_match; [|reflexivity]. by case_match.
Qed.

(** The reduction steps of the frame stack semantics are preserved by PID
    renaming. *)
Theorem renamePID_is_preserved :
  forall fs r fs' r', ⟨fs, r⟩ --> ⟨fs', r'⟩ ->
    forall from to,
      ⟨renamePIDStack from to fs, renamePIDRed from to r⟩ -->
      ⟨renamePIDStack from to fs', renamePIDRed from to r'⟩.
Proof.
  intros. inv H; cbn; try now constructor.
  * rewrite map_app. constructor.
  * constructor. destruct ident; cbn; congruence.
  * econstructor.
    - destruct ident; cbn; congruence.
    - eapply eq_sym, renamePID_create_result in H1. symmetry. eassumption.
  * econstructor.
    - replace (map (renamePIDVal from to) vl ++ [renamePIDVal from to v]) with
              (map (renamePIDVal from to) (vl ++ [v])) by now rewrite map_app.
      eapply eq_sym, renamePID_create_result in H0. symmetry. eassumption.
  * rewrite renamePID_flatten_list. constructor.
  * rewrite split_renamePID_subst_exp,
            renamePID_subst_list_subst,
            renamePID_subst_id.
    constructor. now rewrite length_map.
  * repeat rewrite split_renamePID_subst_exp,
                   renamePID_subst_list_subst,
                   renamePID_subst_id.
    constructor. rewrite renamePIDPat_match_pattern_list.
    now apply renamePID_match_pattern_list.
  * econstructor. rewrite renamePIDPat_match_pattern_list.
    now apply renamePID_nomatch_pattern_list.
  * (* non-true guard *)
    constructor. destruct v; cbn; try congruence.
    destruct (_ =? _); congruence.
  * (* heating a segment *)
    destruct seg as [v s u t sg en]. simpl. constructor.
  * (* cooling a segment *)
    constructor. now apply renamePID_segment_to_bitstring.
  * rewrite split_renamePID_subst_exp,
            renamePID_subst_list_subst,
            renamePID_subst_id.
    constructor.
    unfold convert_to_closlist. repeat rewrite map_map. f_equal.
    extensionality x. destruct x. simpl. rewrite map_map. do 2 f_equal.
    extensionality x. now destruct x.
  * rewrite split_renamePID_subst_exp,
            renamePID_subst_list_subst,
            renamePID_subst_id.
    constructor. now rewrite length_map.
  * rewrite split_renamePID_subst_exp.
    pose proof (renamePID_subst_list_subst [exclass_to_value class; reason; details]).
    simpl in H. rewrite H.
    destruct class; cbn; constructor.
  * destruct exc, p. constructor.
    destruct F; auto.
Qed.

(** * PIDs used in expressions, values, patterns and frame stacks *)

(** The PIDs used in expressions, values, non-value expressions and
    patterns *)
Fixpoint usedPIDsExp (e : Exp) : gset PID :=
match e with
 | VVal e => usedPIDsVal e
 | EExp e => usedPIDsNVal e
end
with usedPIDsVal (v : Val) : gset PID :=
match v with
 | VNil                  => ∅
 | VLit l                => ∅
 | VPid p                => {[p]}
 | VCons hd tl           => usedPIDsVal hd ∪ usedPIDsVal tl
 | VTuple l              => flat_union usedPIDsVal l
 | VMap l                => flat_union (fun x => usedPIDsVal x.1 ∪ usedPIDsVal x.2) l
 | VVar n                => ∅
 | VFunId n              => ∅
 | VClos ext id params e => usedPIDsExp e ∪ flat_union (fun x => usedPIDsExp x.2) ext
 | VBitstring bits       => ∅
end

with usedPIDsNVal (n : NonVal) : gset PID :=
match n with
 | EFun vl e    => usedPIDsExp e
 | EValues el   => flat_union usedPIDsExp el
 | ECons hd tl  => usedPIDsExp hd ∪ usedPIDsExp tl
 | ETuple l     => flat_union usedPIDsExp l
 | EMap l       => flat_union (fun x => usedPIDsExp x.1 ∪ usedPIDsExp x.2) l
 | ECall m f l  => usedPIDsExp m ∪ usedPIDsExp f ∪ flat_union usedPIDsExp l
 | EPrimOp f l  => flat_union usedPIDsExp l
 | EApp exp l   => usedPIDsExp exp ∪ flat_union usedPIDsExp l
 | ECase e l    => usedPIDsExp e ∪ flat_union (fun x =>
     flat_union usedPIDsPat x.1.1 ∪ usedPIDsExp x.1.2 ∪ usedPIDsExp x.2) l
 | ELet l e1 e2 => usedPIDsExp e1 ∪ usedPIDsExp e2
 | ESeq e1 e2   => usedPIDsExp e1 ∪ usedPIDsExp e2
 | ELetRec l e  => usedPIDsExp e ∪ flat_union (fun x => usedPIDsExp x.2) l
 | ETry e1 vl1 e2 vl2 e3 => usedPIDsExp e1 ∪ usedPIDsExp e2 ∪ usedPIDsExp e3
 | EBin l       => flat_union usedPIDsExp l
 | ESeg seg     => usedPIDsExp (seg_val seg) ∪ usedPIDsExp (seg_size seg)
end
with usedPIDsPat (p : Pat) : gset PID :=
match p with
 | PVar => ∅
 | PLit l        => ∅
 | PCons hd tl   => usedPIDsPat hd ∪ usedPIDsPat tl
 | PTuple l      => flat_union usedPIDsPat l
 | PMap l        => flat_union (fun x => usedPIDsPat x.1 ∪ usedPIDsPat x.2) l
 | PNil          => ∅
 | PBin segments => flat_union (fun x => usedPIDsPat (seg_val x) ∪ usedPIDsVal (seg_size x)) segments
end
.

(** The PIDs used in redexes *)
Definition usedPIDsRed (r : Redex) : gset PID :=
match r with
 | RExp e => usedPIDsExp e
 | RValSeq vs => flat_union usedPIDsVal vs
 | RExc e => usedPIDsVal e.1.2 ∪ usedPIDsVal e.2
 | RBox => ∅
end.

(** The PIDs used in frame identifiers *)
Definition usedPIDsFrameId (i : FrameIdent) : gset PID :=
match i with
 | IValues => ∅
 | ITuple => ∅
 | IMap => ∅
 | ICall m f => usedPIDsVal m ∪ usedPIDsVal f
 | IPrimOp f => ∅
 | IApp v => usedPIDsVal v
 | IBin => ∅
end.

(** The PIDs used in frames *)
Definition usedPIDsFrame (f : Frame) : gset PID :=
match f with
 | FCons1 hd => usedPIDsExp hd
 | FCons2 tl => usedPIDsVal tl
 | FParams ident vl el => usedPIDsFrameId ident ∪
                          flat_union usedPIDsVal vl ∪
                          flat_union usedPIDsExp el
 | FApp1 l => flat_union usedPIDsExp l
 | FCallMod f l => usedPIDsExp f ∪ flat_union usedPIDsExp l
 | FCallFun m l => usedPIDsVal m ∪ flat_union usedPIDsExp l
 | FCase1 l => flat_union (fun x => flat_union usedPIDsPat x.1.1 ∪ usedPIDsExp x.1.2 ∪ usedPIDsExp x.2) l
 | FCase2 lv ex le =>
   usedPIDsExp ex ∪
   flat_union usedPIDsVal lv ∪
   flat_union (fun x => flat_union usedPIDsPat x.1.1 ∪ usedPIDsExp x.1.2 ∪ usedPIDsExp x.2) le
 | FLet l e => usedPIDsExp e
 | FSeq e => usedPIDsExp e
 | FTry vl1 e2 vl2 e3 => usedPIDsExp e2 ∪ usedPIDsExp e3
 | FSeg1 size _ _ _ _ => usedPIDsExp size
 | FSeg2 val _ _ _ _  => usedPIDsVal val
end.

(** The PIDs used in frame stacks *)
Definition usedPIDsStack (fs : FrameStack) : gset PID :=
  flat_union usedPIDsFrame fs.

(** * Identity PID renamings *)

(** Renaming a PID to itself is the identity. *)
Lemma renamePID_id :
  (forall e p, renamePID p p e = e) /\
  (forall e p, renamePIDNVal p p e = e) /\
  (forall e p, renamePIDVal p p e = e) /\
  (forall pt p, renamePIDPat p p pt = pt).
Proof.
  apply Exp_ind with
    (PQ := Forall (fun pt => forall p, renamePIDPat p p pt = pt))
    (PR := Forall (PBoth (fun pt => forall p, renamePIDPat p p pt = pt)))
    (PT := Forall (fun seg => (forall p, renamePIDPat p p (seg_val seg) = seg_val seg) /\
                              (forall p, renamePIDVal p p (seg_size seg) = seg_size seg)))
    (Q := Forall (fun e => forall p, renamePID p p e = e))
    (QV := Forall (fun e => forall p, renamePIDVal p p e = e))
    (R := Forall (PBoth (fun e => forall p, renamePID p p e = e)))
    (RV := Forall (PBoth (fun e => forall p, renamePIDVal p p e = e)))
    (VV := Forall (fun '(_, _, e) => forall p, renamePID p p e = e))
    (W := Forall (fun '(pl, g, e) => Forall (fun pt => forall p, renamePIDPat p p pt = pt) pl /\
                                     (forall p, renamePID p p g = g) /\
                                     (forall p, renamePID p p e = e)))
    (Z := Forall (fun '(_, e) => forall p, renamePID p p e = e)).
  all: try now (constructor; auto).
  all: intros; simpl; try reflexivity.
  all: try rewrite H; try rewrite H0; try rewrite H1; auto.
  * case_match; eqb_to_eq; by subst.
  * (* VTuple *)
    f_equal. apply (map_id_Forall _ _ _ H); auto.
  * (* VMap *)
    f_equal. apply (map_id_Forall _ _ _ H).
    intros [x y] [Hx Hy]. cbn in *. by rewrite Hx, Hy.
  * (* VClos *)
    f_equal. apply (map_id_Forall _ _ _ H).
    intros [[? ?] b] Hb. by rewrite Hb.
  * (* EValues *)
    f_equal. apply (map_id_Forall _ _ _ H); auto.
  * (* ETuple *)
    f_equal. apply (map_id_Forall _ _ _ H); auto.
  * (* EMap *)
    f_equal. apply (map_id_Forall _ _ _ H).
    intros [x y] [Hx Hy]. cbn in *. by rewrite Hx, Hy.
  * (* ECall *)
    f_equal. apply (map_id_Forall _ _ _ H1); auto.
  * (* EPrimOp *)
    f_equal. apply (map_id_Forall _ _ _ H); auto.
  * (* EApp *)
    f_equal. apply (map_id_Forall _ _ _ H0); auto.
  * (* ECase *)
    f_equal. apply (map_id_Forall _ _ _ H0).
    intros [[ps g] b] (Hps & Hg & Hb). rewrite Hg, Hb. do 2 f_equal.
    apply (map_id_Forall _ _ _ Hps); auto.
  * (* ELetRec *)
    f_equal. apply (map_id_Forall _ _ _ H0).
    intros [? b] Hb. by rewrite Hb.
  * (* EBin *)
    f_equal. apply (map_id_Forall _ _ _ H); auto.
  * (* ESeg *)
    destruct seg as [v s u t sg en]. simpl in *. by rewrite H, H0.
  * (* PTuple *)
    f_equal. apply (map_id_Forall _ _ _ H); auto.
  * (* PMap *)
    f_equal. apply (map_id_Forall _ _ _ H).
    intros [x y] [Hx Hy]. cbn in *. by rewrite Hx, Hy.
  * (* PBin *)
    f_equal. apply (map_id_Forall _ _ _ H).
    intros [v s u t sg en] [Hv Hs]. cbn in *. by rewrite Hv, Hs.
Qed.

(** Renaming a PID to itself leaves a value unchanged. *)
Lemma renamePID_id_val :
  (forall e p, renamePIDVal p p e = e).
Proof.
  exact (proj1 (proj2 (proj2 renamePID_id))).
Qed.

(** Renaming a PID to itself leaves an expression unchanged. *)
Lemma renamePID_id_exp :
  (forall e p, renamePID p p e = e).
Proof.
  exact (proj1 renamePID_id).
Qed.

(** Renaming a PID to itself leaves a pattern unchanged. *)
Lemma renamePID_id_pat :
  (forall pt p, renamePIDPat p p pt = pt).
Proof.
  exact (proj2 (proj2 (proj2 renamePID_id))).
Qed.

(** Renaming a PID to itself leaves a list of patterns unchanged. *)
Lemma renamePID_id_pats :
  forall l p, map (renamePIDPat p p) l = l.
Proof.
  intros. apply map_id_ext. intros. apply renamePID_id_pat.
Qed.

(** Renaming a PID to itself leaves a redex unchanged. *)
Corollary renamePID_id_red :
  forall r p, renamePIDRed p p r = r.
Proof.
  destruct r; intros; cbn; auto.
  * f_equal. apply renamePID_id.
  * f_equal. apply map_id_ext. intros. apply renamePID_id.
  * destruct e, p0.
    by do 2 rewrite renamePID_id_val.
Qed.

(** Renaming a PID to itself leaves a frame identifier unchanged. *)
Lemma renamePID_id_frameId :
  forall i p, renamePIDFrameId p p i = i.
Proof.
  destruct i; simpl; intros; try reflexivity.
  * by do 2 rewrite renamePID_id_val.
  * by rewrite renamePID_id_val.
Qed.

(** Renaming a PID to itself leaves a frame unchanged. *)
Lemma renamePID_id_frame :
  forall f p, renamePIDFrame p p f = f.
Proof.
  intros f p.
  assert (Hcl : forall le, map (fun '(ps, g, e) =>
      (map (renamePIDPat p p) ps, renamePID p p g, renamePID p p e)) le = le). {
    intros le. apply map_id_ext. intros [[ps g] e].
    by rewrite renamePID_id_pats, !renamePID_id_exp.
  }
  destruct f; simpl; rewrite ?renamePID_id_exp, ?renamePID_id_val, ?renamePID_id_frameId, ?Hcl;
    f_equal; apply map_id_ext; intros; apply renamePID_id.
Qed.

(** Renaming a PID to itself leaves a frame stack unchanged. *)
Lemma renamePID_id_stack :
  forall fs p, renamePIDStack p p fs = fs.
Proof.
  intros. apply map_id_ext. intros. apply renamePID_id_frame.
Qed.

(** * Agreeing PID renamings

    If two pairs of PID renamings have the same effect on the PIDs used in a
    term, then they have the same effect on the term itself. The properties of
    the next sections (renaming unused PIDs, reverting renamings and commuting
    renamings) are all consequences of this fact. *)

Section AgreeingRenamings.

  Variables f1 t1 f2 t2 f3 t3 f4 t4 : PID.

  (** Renaming `f2 ↦ t2` and then `f1 ↦ t1` has the same effect on the PID `ι` as
      renaming `f4 ↦ t4` and then `f3 ↦ t3`. *)
  Definition renamings_agree (ι : PID) : Prop :=
    (VPid ι).⟦f2 ↦ t2⟧ᵥ.⟦f1 ↦ t1⟧ᵥ = (VPid ι).⟦f4 ↦ t4⟧ᵥ.⟦f3 ↦ t3⟧ᵥ.

  (** Agreeing renamings have the same effect on expressions, non-value
      expressions, values and patterns. *)
  Theorem renamePID_agree :
    (forall e, (forall ι, ι ∈ usedPIDsExp e -> renamings_agree ι) ->
       e.⟦f2 ↦ t2⟧.⟦f1 ↦ t1⟧ = e.⟦f4 ↦ t4⟧.⟦f3 ↦ t3⟧) /\
    (forall e, (forall ι, ι ∈ usedPIDsNVal e -> renamings_agree ι) ->
       e.⟦f2 ↦ t2⟧ₙ.⟦f1 ↦ t1⟧ₙ = e.⟦f4 ↦ t4⟧ₙ.⟦f3 ↦ t3⟧ₙ) /\
    (forall v, (forall ι, ι ∈ usedPIDsVal v -> renamings_agree ι) ->
       v.⟦f2 ↦ t2⟧ᵥ.⟦f1 ↦ t1⟧ᵥ = v.⟦f4 ↦ t4⟧ᵥ.⟦f3 ↦ t3⟧ᵥ) /\
    (forall p, (forall ι, ι ∈ usedPIDsPat p -> renamings_agree ι) ->
       p.⟦f2 ↦ t2⟧ₚ.⟦f1 ↦ t1⟧ₚ = p.⟦f4 ↦ t4⟧ₚ.⟦f3 ↦ t3⟧ₚ).
  Proof.
    apply Exp_ind with
      (PQ := Forall (fun p => (forall ι, ι ∈ usedPIDsPat p -> renamings_agree ι) ->
         p.⟦f2 ↦ t2⟧ₚ.⟦f1 ↦ t1⟧ₚ = p.⟦f4 ↦ t4⟧ₚ.⟦f3 ↦ t3⟧ₚ))
      (PR := Forall (PBoth (fun p => (forall ι, ι ∈ usedPIDsPat p -> renamings_agree ι) ->
         p.⟦f2 ↦ t2⟧ₚ.⟦f1 ↦ t1⟧ₚ = p.⟦f4 ↦ t4⟧ₚ.⟦f3 ↦ t3⟧ₚ)))
      (PT := Forall (fun seg =>
         ((forall ι, ι ∈ usedPIDsPat (seg_val seg) -> renamings_agree ι) ->
            (seg_val seg).⟦f2 ↦ t2⟧ₚ.⟦f1 ↦ t1⟧ₚ = (seg_val seg).⟦f4 ↦ t4⟧ₚ.⟦f3 ↦ t3⟧ₚ) /\
         ((forall ι, ι ∈ usedPIDsVal (seg_size seg) -> renamings_agree ι) ->
            (seg_size seg).⟦f2 ↦ t2⟧ᵥ.⟦f1 ↦ t1⟧ᵥ = (seg_size seg).⟦f4 ↦ t4⟧ᵥ.⟦f3 ↦ t3⟧ᵥ)))
      (Q := Forall (fun e => (forall ι, ι ∈ usedPIDsExp e -> renamings_agree ι) ->
         e.⟦f2 ↦ t2⟧.⟦f1 ↦ t1⟧ = e.⟦f4 ↦ t4⟧.⟦f3 ↦ t3⟧))
      (QV := Forall (fun v => (forall ι, ι ∈ usedPIDsVal v -> renamings_agree ι) ->
         v.⟦f2 ↦ t2⟧ᵥ.⟦f1 ↦ t1⟧ᵥ = v.⟦f4 ↦ t4⟧ᵥ.⟦f3 ↦ t3⟧ᵥ))
      (R := Forall (PBoth (fun e => (forall ι, ι ∈ usedPIDsExp e -> renamings_agree ι) ->
         e.⟦f2 ↦ t2⟧.⟦f1 ↦ t1⟧ = e.⟦f4 ↦ t4⟧.⟦f3 ↦ t3⟧)))
      (RV := Forall (PBoth (fun v => (forall ι, ι ∈ usedPIDsVal v -> renamings_agree ι) ->
         v.⟦f2 ↦ t2⟧ᵥ.⟦f1 ↦ t1⟧ᵥ = v.⟦f4 ↦ t4⟧ᵥ.⟦f3 ↦ t3⟧ᵥ)))
      (VV := Forall (fun '(_, _, e) => (forall ι, ι ∈ usedPIDsExp e -> renamings_agree ι) ->
         e.⟦f2 ↦ t2⟧.⟦f1 ↦ t1⟧ = e.⟦f4 ↦ t4⟧.⟦f3 ↦ t3⟧))
      (W := Forall (fun '(pl, g, e) =>
         Forall (fun p => (forall ι, ι ∈ usedPIDsPat p -> renamings_agree ι) ->
           p.⟦f2 ↦ t2⟧ₚ.⟦f1 ↦ t1⟧ₚ = p.⟦f4 ↦ t4⟧ₚ.⟦f3 ↦ t3⟧ₚ) pl /\
         ((forall ι, ι ∈ usedPIDsExp g -> renamings_agree ι) ->
           g.⟦f2 ↦ t2⟧.⟦f1 ↦ t1⟧ = g.⟦f4 ↦ t4⟧.⟦f3 ↦ t3⟧) /\
         ((forall ι, ι ∈ usedPIDsExp e -> renamings_agree ι) ->
           e.⟦f2 ↦ t2⟧.⟦f1 ↦ t1⟧ = e.⟦f4 ↦ t4⟧.⟦f3 ↦ t3⟧)))
      (Z := Forall (fun '(_, e) => (forall ι, ι ∈ usedPIDsExp e -> renamings_agree ι) ->
         e.⟦f2 ↦ t2⟧.⟦f1 ↦ t1⟧ = e.⟦f4 ↦ t4⟧.⟦f3 ↦ t3⟧)).
    all: try now (constructor; auto).
    all: intros; simpl in *; try reflexivity.
    (* subterms not in lists *)
    all: try rewrite H by set_solver; try rewrite H0 by set_solver;
         try rewrite H1 by set_solver; try reflexivity.
    * (* VPid *)
      apply (H p). set_solver.
    * (* VTuple *)
      f_equal. rewrite !map_map. by apply (map_ext_flat_union _ _ _ _ _ _ H H0).
    * (* VMap *)
      f_equal. rewrite !map_map. apply (map_ext_flat_union _ _ _ _ _ _ H H0).
      intros [x y] [Hx Hy] Hι. cbn in *. rewrite Hx, Hy; set_solver.
    * (* VClos *)
      f_equal. rewrite !map_map.
      apply (map_ext_flat_union _ (fun x => usedPIDsExp x.2) renamings_agree _ _ _ H). 1: set_solver.
      intros [[? ?] b] Hb Hι. by rewrite Hb.
    * (* EValues *)
      f_equal. rewrite !map_map. by apply (map_ext_flat_union _ _ _ _ _ _ H H0).
    * (* ETuple *)
      f_equal. rewrite !map_map. by apply (map_ext_flat_union _ _ _ _ _ _ H H0).
    * (* EMap *)
      f_equal. rewrite !map_map. apply (map_ext_flat_union _ _ _ _ _ _ H H0).
      intros [x y] [Hx Hy] Hι. cbn in *. rewrite Hx, Hy; set_solver.
    * (* ECall *)
      f_equal. rewrite !map_map.
      apply (map_ext_flat_union _ usedPIDsExp renamings_agree _ _ _ H1); set_solver.
    * (* EPrimOp *)
      f_equal. rewrite !map_map. by apply (map_ext_flat_union _ _ _ _ _ _ H H0).
    * (* EApp *)
      f_equal. rewrite !map_map.
      apply (map_ext_flat_union _ usedPIDsExp renamings_agree _ _ _ H0); set_solver.
    * (* ECase *)
      f_equal. rewrite !map_map.
      apply (map_ext_flat_union _ (fun x =>
        flat_union usedPIDsPat x.1.1 ∪ usedPIDsExp x.1.2 ∪ usedPIDsExp x.2) renamings_agree _ _ _ H0).
      1: set_solver.
      intros [[ps g] b] (Hps & Hg & Hb) Hι. cbn in *.
      rewrite Hg, Hb by set_solver. do 2 f_equal. rewrite !map_map.
      apply (map_ext_flat_union _ usedPIDsPat renamings_agree _ _ _ Hps); set_solver.
    * (* ELetRec *)
      f_equal. rewrite !map_map.
      apply (map_ext_flat_union _ (fun x => usedPIDsExp x.2) renamings_agree _ _ _ H0). 1: set_solver.
      intros [? b] Hb Hι. by rewrite Hb.
    * (* EBin *)
      f_equal. rewrite !map_map. by apply (map_ext_flat_union _ _ _ _ _ _ H H0).
    * (* ESeg *)
      destruct seg as [v s u t sg en]. simpl in *. rewrite H, H0; set_solver.
    * (* PTuple *)
      f_equal. rewrite !map_map. by apply (map_ext_flat_union _ _ _ _ _ _ H H0).
    * (* PMap *)
      f_equal. rewrite !map_map. apply (map_ext_flat_union _ _ _ _ _ _ H H0).
      intros [x y] [Hx Hy] Hι. cbn in *. rewrite Hx, Hy; set_solver.
    * (* PBin *)
      f_equal. rewrite !map_map. apply (map_ext_flat_union _ _ _ _ _ _ H H0).
      intros [v s u t sg en] [Hv Hs] Hι. cbn in *. rewrite Hv, Hs; set_solver.
  Qed.

  (** Agreeing renamings have the same effect on lists of expressions. *)
  Corollary renamePID_agree_exps : forall l,
    (forall ι, ι ∈ flat_union usedPIDsExp l -> renamings_agree ι) ->
    map (renamePID f1 t1) (map (renamePID f2 t2) l) =
    map (renamePID f3 t3) (map (renamePID f4 t4) l).
  Proof.
    intros l Hl. rewrite !map_map.
    apply (map_ext_flat_union (fun _ => True) _ _ _ _ _ (Forall_true _ l (fun _ => I)) Hl).
    intros e _. apply renamePID_agree.
  Qed.

  (** Agreeing renamings have the same effect on lists of values. *)
  Corollary renamePID_agree_vals : forall l,
    (forall ι, ι ∈ flat_union usedPIDsVal l -> renamings_agree ι) ->
    map (renamePIDVal f1 t1) (map (renamePIDVal f2 t2) l) =
    map (renamePIDVal f3 t3) (map (renamePIDVal f4 t4) l).
  Proof.
    intros l Hl. rewrite !map_map.
    apply (map_ext_flat_union (fun _ => True) _ _ _ _ _ (Forall_true _ l (fun _ => I)) Hl).
    intros v _. apply renamePID_agree.
  Qed.

  (** Agreeing renamings have the same effect on lists of patterns. *)
  Corollary renamePID_agree_pats : forall l,
    (forall ι, ι ∈ flat_union usedPIDsPat l -> renamings_agree ι) ->
    map (renamePIDPat f1 t1) (map (renamePIDPat f2 t2) l) =
    map (renamePIDPat f3 t3) (map (renamePIDPat f4 t4) l).
  Proof.
    intros l Hl. rewrite !map_map.
    apply (map_ext_flat_union (fun _ => True) _ _ _ _ _ (Forall_true _ l (fun _ => I)) Hl).
    intros p _. apply renamePID_agree.
  Qed.

  (** Agreeing renamings have the same effect on redexes. *)
  Corollary renamePID_agree_red : forall r,
    (forall ι, ι ∈ usedPIDsRed r -> renamings_agree ι) ->
    r.⟦f2 ↦ t2⟧ᵣ.⟦f1 ↦ t1⟧ᵣ = r.⟦f4 ↦ t4⟧ᵣ.⟦f3 ↦ t3⟧ᵣ.
  Proof.
    destruct r as [e | vs | [[c reas] det] |]; simpl; intros Hr.
    * f_equal. by apply renamePID_agree.
    * f_equal. by apply renamePID_agree_vals.
    * do 2 f_equal; [f_equal|]; apply renamePID_agree; set_solver.
    * reflexivity.
  Qed.

  (** Agreeing renamings have the same effect on frame identifiers. *)
  Corollary renamePID_agree_frameId : forall i,
    (forall ι, ι ∈ usedPIDsFrameId i -> renamings_agree ι) ->
    i.⟦f2 ↦ t2⟧ᵢ.⟦f1 ↦ t1⟧ᵢ = i.⟦f4 ↦ t4⟧ᵢ.⟦f3 ↦ t3⟧ᵢ.
  Proof.
    destruct i; simpl; intros Hi; try reflexivity; f_equal; apply renamePID_agree; set_solver.
  Qed.

  (** Agreeing renamings have the same effect on the clauses of `case`
      expressions. *)
  Corollary renamePID_agree_clauses : forall l,
    (forall ι, ι ∈ flat_union (fun x =>
       flat_union usedPIDsPat x.1.1 ∪ usedPIDsExp x.1.2 ∪ usedPIDsExp x.2) l -> renamings_agree ι) ->
    map (fun '(p, g, e) => (map (renamePIDPat f1 t1) p, g.⟦f1 ↦ t1⟧, e.⟦f1 ↦ t1⟧))
      (map (fun '(p, g, e) => (map (renamePIDPat f2 t2) p, g.⟦f2 ↦ t2⟧, e.⟦f2 ↦ t2⟧)) l) =
    map (fun '(p, g, e) => (map (renamePIDPat f3 t3) p, g.⟦f3 ↦ t3⟧, e.⟦f3 ↦ t3⟧))
      (map (fun '(p, g, e) => (map (renamePIDPat f4 t4) p, g.⟦f4 ↦ t4⟧, e.⟦f4 ↦ t4⟧)) l).
  Proof.
    intros l Hl. rewrite !map_map.
    apply (map_ext_flat_union (fun _ => True) _ _ _ _ _ (Forall_true _ l (fun _ => I)) Hl).
    intros [[ps g] e] _ Hι. cbn in Hι.
    rewrite renamePID_agree_pats by set_solver.
    rewrite (proj1 renamePID_agree g), (proj1 renamePID_agree e); set_solver.
  Qed.

  (** Agreeing renamings have the same effect on frames. *)
  Corollary renamePID_agree_frame : forall f,
    (forall ι, ι ∈ usedPIDsFrame f -> renamings_agree ι) ->
    f.⟦f2 ↦ t2⟧ₖ.⟦f1 ↦ t1⟧ₖ = f.⟦f4 ↦ t4⟧ₖ.⟦f3 ↦ t3⟧ₖ.
  Proof.
    destruct f; simpl; intros Hf; f_equal.
    (* expressions and values *)
    all: try (apply renamePID_agree; set_solver).
    * apply renamePID_agree_frameId. set_solver.
    * apply renamePID_agree_vals. set_solver.
    * apply renamePID_agree_exps. set_solver.
    * by apply renamePID_agree_exps.
    * apply renamePID_agree_exps. set_solver.
    * apply renamePID_agree_exps. set_solver.
    * by apply renamePID_agree_clauses.
    * apply renamePID_agree_vals. set_solver.
    * apply renamePID_agree_clauses. set_solver.
  Qed.

  (** Agreeing renamings have the same effect on frame stacks. *)
  Corollary renamePID_agree_stack : forall fs,
    (forall ι, ι ∈ usedPIDsStack fs -> renamings_agree ι) ->
    fs.⟦f2 ↦ t2⟧ₛₜ.⟦f1 ↦ t1⟧ₛₜ = fs.⟦f4 ↦ t4⟧ₛₜ.⟦f3 ↦ t3⟧ₛₜ.
  Proof.
    intros fs Hfs. unfold renamePIDStack. rewrite !map_map.
    apply (map_ext_flat_union (fun _ => True) _ _ _ _ _ (Forall_true _ fs (fun _ => I)) Hfs).
    intros f _. apply renamePID_agree_frame.
  Qed.
End AgreeingRenamings.

(** * Renaming unused PIDs *)

(** Renaming a PID which is not used agrees with an identity renaming. *)
Lemma renamings_agree_unused : forall from to (S : gset PID),
  from ∉ S -> forall ι, ι ∈ S -> renamings_agree 0 0 from to 0 0 0 0 ι.
Proof.
  intros from to S Hfrom ι Hι. unfold renamings_agree.
  rewrite !renamePID_id_val. cbn.
  case_match; [|reflexivity]. eqb_to_eq. by subst.
Qed.

(** Renaming a PID that does not occur in an expression leaves the
    expression unchanged. *)
Corollary isNotUsed_renamePID_exp :
  (forall e from to, from ∉ (usedPIDsExp e) -> renamePID from to e = e).
Proof.
  intros x from to Hfrom.
  pose proof (proj1 (renamePID_agree 0 0 from to 0 0 0 0) x (renamings_agree_unused _ _ _ Hfrom)) as Hx.
  by rewrite !renamePID_id_exp in Hx.
Qed.

(** Renaming a PID that does not occur in a non-value expression leaves it
    unchanged. *)
Corollary isNotUsed_renamePID_nval :
  (forall e from to, from ∉ (usedPIDsNVal e) -> renamePIDNVal from to e = e).
Proof.
  intros x from to Hfrom.
  pose proof (proj1 (proj2 (renamePID_agree 0 0 from to 0 0 0 0)) x (renamings_agree_unused _ _ _ Hfrom)) as Hx.
  by rewrite !(proj1 (proj2 renamePID_id)) in Hx.
Qed.

(** Renaming a PID that does not occur in a value leaves the value
    unchanged. *)
Corollary isNotUsed_renamePID_val :
  (forall e from to, from ∉ (usedPIDsVal e) -> renamePIDVal from to e = e).
Proof.
  intros x from to Hfrom.
  pose proof (proj1 (proj2 (proj2 (renamePID_agree 0 0 from to 0 0 0 0))) x (renamings_agree_unused _ _ _ Hfrom)) as Hx.
  by rewrite !renamePID_id_val in Hx.
Qed.

(** Renaming a PID that does not occur in a pattern leaves the pattern
    unchanged. *)
Corollary isNotUsed_renamePID_pat :
  (forall p from to, from ∉ (usedPIDsPat p) -> renamePIDPat from to p = p).
Proof.
  intros x from to Hfrom.
  pose proof (proj2 (proj2 (proj2 (renamePID_agree 0 0 from to 0 0 0 0))) x (renamings_agree_unused _ _ _ Hfrom)) as Hx.
  by rewrite !renamePID_id_pat in Hx.
Qed.

(** Renaming a PID that does not occur in a list of patterns leaves the list
    unchanged. *)
Corollary isNotUsed_renamePID_pats :
  (forall l from to, from ∉ (flat_union usedPIDsPat l) -> map (renamePIDPat from to) l = l).
Proof.
  intros x from to Hfrom.
  pose proof (renamePID_agree_pats 0 0 from to 0 0 0 0 x (renamings_agree_unused _ _ _ Hfrom)) as Hx.
  by rewrite !renamePID_id_pats in Hx.
Qed.

(** Renaming a PID that does not occur in a redex leaves the redex
    unchanged. *)
Corollary isNotUsed_renamePID_red :
  (forall e from to, from ∉ (usedPIDsRed e) -> renamePIDRed from to e = e).
Proof.
  intros x from to Hfrom.
  pose proof (renamePID_agree_red 0 0 from to 0 0 0 0 x (renamings_agree_unused _ _ _ Hfrom)) as Hx.
  by rewrite !renamePID_id_red in Hx.
Qed.

(** Renaming a PID that does not occur in a frame identifier leaves the
    identifier unchanged. *)
Corollary isNotUsed_renamePID_frameId :
  forall ident from to, from ∉ (usedPIDsFrameId ident) -> renamePIDFrameId from to ident = ident.
Proof.
  intros x from to Hfrom.
  pose proof (renamePID_agree_frameId 0 0 from to 0 0 0 0 x (renamings_agree_unused _ _ _ Hfrom)) as Hx.
  by rewrite !renamePID_id_frameId in Hx.
Qed.

(** Renaming a PID that does not occur in a frame leaves the frame
    unchanged. *)
Corollary isNotUsed_renamePID_frame :
  forall f from to, from ∉ (usedPIDsFrame f) -> renamePIDFrame from to f = f.
Proof.
  intros x from to Hfrom.
  pose proof (renamePID_agree_frame 0 0 from to 0 0 0 0 x (renamings_agree_unused _ _ _ Hfrom)) as Hx.
  by rewrite !renamePID_id_frame in Hx.
Qed.

(** Renaming a PID that does not occur in a frame stack leaves the stack
    unchanged. *)
Corollary isNotUsed_renamePID_stack :
  forall fs from to, from ∉ (usedPIDsStack fs) -> renamePIDStack from to fs = fs.
Proof.
  intros x from to Hfrom.
  pose proof (renamePID_agree_stack 0 0 from to 0 0 0 0 x (renamings_agree_unused _ _ _ Hfrom)) as Hx.
  by rewrite !renamePID_id_stack in Hx.
Qed.

(** * Reverting PID renamings *)

(** Renaming to a PID which is not used and back agrees with an identity
    renaming. *)
Lemma renamings_agree_double : forall from to (S : gset PID),
  to ∉ S -> forall ι, ι ∈ S -> renamings_agree to from from to 0 0 0 0 ι.
Proof.
  intros from to S Hto ι Hι. unfold renamings_agree.
  rewrite !renamePID_id_val. cbn.
  repeat (case_match; cbn); eqb_to_eq; subst; congruence.
Qed.

(** Renaming the PID `from` to `to` and then back restores an expression in which
    `to` does not occur. *)
Corollary double_renamePID_exp :
  forall e from to, to ∉ (usedPIDsExp e) -> e.⟦from ↦ to⟧.⟦to ↦ from⟧ = e.
Proof.
  intros x from to Hto.
  pose proof (proj1 (renamePID_agree to from from to 0 0 0 0) x (renamings_agree_double _ _ _ Hto)) as Hx.
  by rewrite !renamePID_id_exp in Hx.
Qed.

(** Renaming the PID `from` to `to` and then back restores a non-value expression in
    which `to` does not occur. *)
Corollary double_renamePID_nval :
  forall e from to, to ∉ (usedPIDsNVal e) -> e.⟦from ↦ to⟧ₙ.⟦to ↦ from⟧ₙ = e.
Proof.
  intros x from to Hto.
  pose proof (proj1 (proj2 (renamePID_agree to from from to 0 0 0 0)) x (renamings_agree_double _ _ _ Hto)) as Hx.
  by rewrite !(proj1 (proj2 renamePID_id)) in Hx.
Qed.

(** Renaming the PID `from` to `to` and then back restores a value in which `to`
    does not occur. *)
Corollary double_renamePID_val :
  forall e from to, to ∉ (usedPIDsVal e) -> e.⟦from ↦ to⟧ᵥ.⟦to ↦ from⟧ᵥ = e.
Proof.
  intros x from to Hto.
  pose proof (proj1 (proj2 (proj2 (renamePID_agree to from from to 0 0 0 0))) x (renamings_agree_double _ _ _ Hto)) as Hx.
  by rewrite !renamePID_id_val in Hx.
Qed.

(** Renaming the PID `from` to `to` and then back restores a pattern in which `to`
    does not occur. *)
Corollary double_renamePID_pat :
  forall p from to, to ∉ (usedPIDsPat p) ->
    renamePIDPat to from (renamePIDPat from to p) = p.
Proof.
  intros x from to Hto.
  pose proof (proj2 (proj2 (proj2 (renamePID_agree to from from to 0 0 0 0))) x (renamings_agree_double _ _ _ Hto)) as Hx.
  by rewrite !renamePID_id_pat in Hx.
Qed.

(** Renaming the PID `from` to `to` and then back restores a list of patterns in
    which `to` does not occur. *)
Corollary double_renamePID_pats :
  forall l from to, to ∉ (flat_union usedPIDsPat l) ->
    map (renamePIDPat to from) (map (renamePIDPat from to) l) = l.
Proof.
  intros x from to Hto.
  pose proof (renamePID_agree_pats to from from to 0 0 0 0 x (renamings_agree_double _ _ _ Hto)) as Hx.
  by rewrite !renamePID_id_pats in Hx.
Qed.

(** Renaming the PID `from` to `to` and then back restores a redex in which `to`
    does not occur. *)
Corollary double_renamePID_red :
  forall e from to, to ∉ (usedPIDsRed e) -> e.⟦from ↦ to⟧ᵣ.⟦to ↦ from⟧ᵣ = e.
Proof.
  intros x from to Hto.
  pose proof (renamePID_agree_red to from from to 0 0 0 0 x (renamings_agree_double _ _ _ Hto)) as Hx.
  by rewrite !renamePID_id_red in Hx.
Qed.

(** Renaming the PID `from` to `to` and then back restores a frame identifier in
    which `to` does not occur. *)
Corollary double_renamePID_frameId :
  forall ident from to, to ∉ (usedPIDsFrameId ident) -> ident.⟦from ↦ to⟧ᵢ.⟦to ↦ from⟧ᵢ = ident.
Proof.
  intros x from to Hto.
  pose proof (renamePID_agree_frameId to from from to 0 0 0 0 x (renamings_agree_double _ _ _ Hto)) as Hx.
  by rewrite !renamePID_id_frameId in Hx.
Qed.

(** Renaming the PID `from` to `to` and then back restores a frame in which `to`
    does not occur. *)
Corollary double_renamePID_frame :
  forall f from to, to ∉ (usedPIDsFrame f) -> f.⟦from ↦ to⟧ₖ.⟦to ↦ from⟧ₖ = f.
Proof.
  intros x from to Hto.
  pose proof (renamePID_agree_frame to from from to 0 0 0 0 x (renamings_agree_double _ _ _ Hto)) as Hx.
  by rewrite !renamePID_id_frame in Hx.
Qed.

(** Renaming the PID `from` to `to` and then back restores a frame stack in which
    `to` does not occur. *)
Corollary double_renamePID_stack :
  forall fs from to, to ∉ (usedPIDsStack fs) -> fs.⟦from ↦ to⟧ₛₜ.⟦to ↦ from⟧ₛₜ = fs.
Proof.
  intros x from to Hto.
  pose proof (renamePID_agree_stack to from from to 0 0 0 0 x (renamings_agree_double _ _ _ Hto)) as Hx.
  by rewrite !renamePID_id_stack in Hx.
Qed.

(** * The used PIDs of renamed terms

    Renaming the PID `p` to `p'` removes `p` from the used PIDs, and adds `p'` if `p`
    was used. *)

(** The effect of renaming the PID `p` to `p'` on a set of PIDs. *)
Definition renamePIDSet (p p' : PID) (S : gset PID) : gset PID :=
  if decide (p ∈ S) then {[p']} ∪ S ∖ {[p]} else S ∖ {[p]}.

(** `renamePIDSet` does not change the empty set. *)
Lemma renamePIDSet_empty : forall p p', renamePIDSet p p' ∅ = ∅.
Proof.
  intros. unfold renamePIDSet. destruct decide; set_solver.
Qed.

(** `renamePIDSet` distributes over unions. *)
Lemma renamePIDSet_union : forall p p' S1 S2,
  renamePIDSet p p' (S1 ∪ S2) = renamePIDSet p p' S1 ∪ renamePIDSet p p' S2.
Proof.
  intros. unfold renamePIDSet. repeat destruct decide; set_solver.
Qed.

(** If `f` changes the PIDs (`used`) of each element of a list as
    `renamePIDSet`, then it changes the PIDs of the whole list in the same way.
    `P` is some property of the elements (typically, an induction
    hypothesis). *)
Lemma flat_union_renamePIDSet {A} (P : A -> Prop) (used : A -> gset PID) (f : A -> A) p p' l :
  Forall P l -> (forall x, P x -> used (f x) = renamePIDSet p p' (used x)) ->
  flat_union used (map f l) = renamePIDSet p p' (flat_union used l).
Proof.
  intros Hl Hf. induction Hl as [|x l Hx _ IH]; simpl.
  * by rewrite renamePIDSet_empty.
  * by rewrite renamePIDSet_union, IH, Hf.
Qed.

(** The used PIDs of renamed terms *)
Lemma usedPIDs_rename_ind : forall p p',
  (forall e, usedPIDsExp (renamePID p p' e) = renamePIDSet p p' (usedPIDsExp e)) /\
  (forall e, usedPIDsNVal (renamePIDNVal p p' e) = renamePIDSet p p' (usedPIDsNVal e)) /\
  (forall v, usedPIDsVal (renamePIDVal p p' v) = renamePIDSet p p' (usedPIDsVal v)) /\
  (forall pt, usedPIDsPat (renamePIDPat p p' pt) = renamePIDSet p p' (usedPIDsPat pt)).
Proof.
  intros p p'. apply Exp_ind with
    (PQ := Forall (fun pt => usedPIDsPat (renamePIDPat p p' pt) = renamePIDSet p p' (usedPIDsPat pt)))
    (PR := Forall (PBoth (fun pt => usedPIDsPat (renamePIDPat p p' pt) = renamePIDSet p p' (usedPIDsPat pt))))
    (PT := Forall (fun seg =>
       usedPIDsPat (renamePIDPat p p' (seg_val seg)) = renamePIDSet p p' (usedPIDsPat (seg_val seg)) /\
       usedPIDsVal (renamePIDVal p p' (seg_size seg)) = renamePIDSet p p' (usedPIDsVal (seg_size seg))))
    (Q := Forall (fun e => usedPIDsExp (renamePID p p' e) = renamePIDSet p p' (usedPIDsExp e)))
    (QV := Forall (fun v => usedPIDsVal (renamePIDVal p p' v) = renamePIDSet p p' (usedPIDsVal v)))
    (R := Forall (PBoth (fun e => usedPIDsExp (renamePID p p' e) = renamePIDSet p p' (usedPIDsExp e))))
    (RV := Forall (PBoth (fun v => usedPIDsVal (renamePIDVal p p' v) = renamePIDSet p p' (usedPIDsVal v))))
    (VV := Forall (fun '(_, _, e) => usedPIDsExp (renamePID p p' e) = renamePIDSet p p' (usedPIDsExp e)))
    (W := Forall (fun '(pl, g, e) =>
       Forall (fun pt => usedPIDsPat (renamePIDPat p p' pt) = renamePIDSet p p' (usedPIDsPat pt)) pl /\
       usedPIDsExp (renamePID p p' g) = renamePIDSet p p' (usedPIDsExp g) /\
       usedPIDsExp (renamePID p p' e) = renamePIDSet p p' (usedPIDsExp e)))
    (Z := Forall (fun '(_, e) => usedPIDsExp (renamePID p p' e) = renamePIDSet p p' (usedPIDsExp e))).
  all: try now (constructor; auto).
  all: intros; simpl; rewrite ?renamePIDSet_union, ?renamePIDSet_empty; try congruence.
  * (* VPid *)
    unfold renamePIDSet. case_match; eqb_to_eq; subst; simpl; destruct decide; set_solver.
  * (* VTuple *)
    by apply (flat_union_renamePIDSet _ _ _ _ _ _ H).
  * (* VMap *)
    apply (flat_union_renamePIDSet _ _ _ _ _ _ H).
    intros [x y] [Hx Hy]. cbn in *. by rewrite Hx, Hy, renamePIDSet_union.
  * (* VClos *)
    rewrite H0. f_equal. apply (flat_union_renamePIDSet _ _ _ _ _ _ H).
    by intros [[? ?] b] Hb.
  * (* EValues *)
    by apply (flat_union_renamePIDSet _ _ _ _ _ _ H).
  * (* ETuple *)
    by apply (flat_union_renamePIDSet _ _ _ _ _ _ H).
  * (* EMap *)
    apply (flat_union_renamePIDSet _ _ _ _ _ _ H).
    intros [x y] [Hx Hy]. cbn in *. by rewrite Hx, Hy, renamePIDSet_union.
  * (* ECall *)
    rewrite H, H0. f_equal. by apply (flat_union_renamePIDSet _ _ _ _ _ _ H1).
  * (* EPrimOp *)
    by apply (flat_union_renamePIDSet _ _ _ _ _ _ H).
  * (* EApp *)
    rewrite H. f_equal. by apply (flat_union_renamePIDSet _ _ _ _ _ _ H0).
  * (* ECase *)
    rewrite H. f_equal. apply (flat_union_renamePIDSet _ _ _ _ _ _ H0).
    intros [[ps g] b] (Hps & Hg & Hb). cbn.
    rewrite Hg, Hb, !renamePIDSet_union. do 2 f_equal.
    by apply (flat_union_renamePIDSet _ _ _ _ _ _ Hps).
  * (* ELetRec *)
    rewrite H. f_equal. apply (flat_union_renamePIDSet _ _ _ _ _ _ H0).
    by intros [? b] Hb.
  * (* EBin *)
    by apply (flat_union_renamePIDSet _ _ _ _ _ _ H).
  * (* ESeg *)
    destruct seg as [v s u t sg en]. simpl in *.
    by rewrite H, H0.
  * (* PTuple *)
    by apply (flat_union_renamePIDSet _ _ _ _ _ _ H).
  * (* PMap *)
    apply (flat_union_renamePIDSet _ _ _ _ _ _ H).
    intros [x y] [Hx Hy]. cbn in *. by rewrite Hx, Hy, renamePIDSet_union.
  * (* PBin *)
    apply (flat_union_renamePIDSet _ _ _ _ _ _ H).
    intros seg [Hv Hs]. cbn. by rewrite Hv, Hs, renamePIDSet_union.
Qed.

(** Renaming the PID `p` to `p'` in a value removes `p` from its used PIDs, and adds
    `p'` if `p` was used. *)
Corollary usedPIDsVal_rename :
  (forall v p p',
    usedPIDsVal (renamePIDVal p p' v) = if decide (p ∈ usedPIDsVal v)
                                        then {[p']} ∪ usedPIDsVal v ∖ {[p]}
                                        else usedPIDsVal v ∖ {[p]}).
Proof.
  intros. apply usedPIDs_rename_ind.
Qed.

(** Renaming the PID `p` to `p'` in an expression removes `p` from its used PIDs, and
    adds `p'` if `p` was used. *)
Corollary usedPIDsExp_rename :
  (forall e p p',
    usedPIDsExp (renamePID p p' e) = if decide (p ∈ usedPIDsExp e)
                                        then {[p']} ∪ usedPIDsExp e ∖ {[p]}
                                        else usedPIDsExp e ∖ {[p]}).
Proof.
  intros. apply usedPIDs_rename_ind.
Qed.

(** Renaming the PID `p` to `p'` in a non-value expression removes `p` from its used
    PIDs, and adds `p'` if `p` was used. *)
Corollary usedPIDsNVal_rename :
  (forall n p p',
    usedPIDsNVal (renamePIDNVal p p' n) = if decide (p ∈ usedPIDsNVal n)
                                        then {[p']} ∪ usedPIDsNVal n ∖ {[p]}
                                        else usedPIDsNVal n ∖ {[p]}).
Proof.
  intros. apply usedPIDs_rename_ind.
Qed.

(** Renaming the PID `p` to `p'` in a pattern removes `p` from its used PIDs, and
    adds `p'` if `p` was used. *)
Corollary usedPIDsPat_rename :
  (forall pt p p',
    usedPIDsPat (renamePIDPat p p' pt) = if decide (p ∈ usedPIDsPat pt)
                                        then {[p']} ∪ usedPIDsPat pt ∖ {[p]}
                                        else usedPIDsPat pt ∖ {[p]}).
Proof.
  intros. apply usedPIDs_rename_ind.
Qed.

(** Renaming the PID `p` to `p'` in a list of patterns removes `p` from its used
    PIDs, and adds `p'` if `p` was used. *)
Lemma usedPIDsPats_rename :
  forall l p p',
  flat_union usedPIDsPat (map (renamePIDPat p p') l) =
  if (decide (p ∈ flat_union usedPIDsPat l))
  then {[p']} ∪ flat_union usedPIDsPat l ∖ {[p]}
  else flat_union usedPIDsPat l ∖ {[p]}.
Proof.
  intros. apply (flat_union_renamePIDSet _ _ _ _ _ _ (Forall_true (fun _ => True) l (fun _ => I))).
  intros x _. apply usedPIDsPat_rename.
Qed.

(** Renaming the PID `p` to `p'` in a list of values removes `p` from its used PIDs,
    and adds `p'` if `p` was used. *)
Lemma usedPIDsVals_rename :
  forall l p p',
  flat_union usedPIDsVal (map (renamePIDVal p p') l) =
  if (decide (p ∈ flat_union usedPIDsVal l))
  then {[p']} ∪ flat_union usedPIDsVal l ∖ {[p]}
  else flat_union usedPIDsVal l ∖ {[p]}.
Proof.
  intros. apply (flat_union_renamePIDSet _ _ _ _ _ _ (Forall_true (fun _ => True) l (fun _ => I))).
  intros x _. apply usedPIDsVal_rename.
Qed.

(** Renaming the PID `p` to `p'` in a list of expressions removes `p` from their used
    PIDs, and adds `p'` if `p` was used. *)
Lemma usedPIDsExps_rename :
  forall l p p',
  flat_union usedPIDsExp (map (renamePID p p') l) =
  if (decide (p ∈ flat_union usedPIDsExp l))
  then {[p']} ∪ flat_union usedPIDsExp l ∖ {[p]}
  else flat_union usedPIDsExp l ∖ {[p]}.
Proof.
  intros. apply (flat_union_renamePIDSet _ _ _ _ _ _ (Forall_true (fun _ => True) l (fun _ => I))).
  intros x _. apply usedPIDsExp_rename.
Qed.

(** Renaming the PID `p` to `p'` in a redex removes `p` from its used PIDs, and adds
    `p'` if `p` was used. *)
Corollary usedPIDsRed_rename :
  (forall r p p',
    usedPIDsRed (renamePIDRed p p' r) = if decide (p ∈ usedPIDsRed r)
                                        then {[p']} ∪ usedPIDsRed r ∖ {[p]}
                                        else usedPIDsRed r ∖ {[p]}).
Proof.
  destruct r; simpl; intros.
  * by rewrite usedPIDsExp_rename.
  * by rewrite usedPIDsVals_rename.
  * destruct e, p0.
    cbn. do 2 rewrite usedPIDsVal_rename. repeat destruct decide; set_solver.
  * set_solver.
Qed.

(** Renaming the PID `p` to `p'` in a frame identifier removes `p` from its used
    PIDs, and adds `p'` if `p` was used. *)
Corollary usedPIDsFrameId_rename :
  (forall i p p',
    usedPIDsFrameId (renamePIDFrameId p p' i) = if decide (p ∈ usedPIDsFrameId i)
                                        then {[p']} ∪ usedPIDsFrameId i ∖ {[p]}
                                        else usedPIDsFrameId i ∖ {[p]}).
Proof.
  destruct i; intros; simpl.
  all: try now set_solver.
  * do 2 rewrite usedPIDsVal_rename; repeat destruct decide; set_solver.
  * rewrite usedPIDsVal_rename; repeat destruct decide; set_solver.
Qed.

(** Renaming the PID `p` to `p'` in the clauses of a `case` expression removes `p`
    from their used PIDs, and adds `p'` if `p` was used. *)
Lemma usedPIDsClauses_rename :
  forall l p p',
  let used := fun x : list Pat * Exp * Exp =>
    flat_union usedPIDsPat x.1.1 ∪ usedPIDsExp x.1.2 ∪ usedPIDsExp x.2 in
  flat_union used (map (fun '(ps, g, e) =>
    (map (renamePIDPat p p') ps, renamePID p p' g, renamePID p p' e)) l) =
  if (decide (p ∈ flat_union used l))
  then {[p']} ∪ flat_union used l ∖ {[p]}
  else flat_union used l ∖ {[p]}.
Proof.
  intros. apply (flat_union_renamePIDSet _ _ _ _ _ _ (Forall_true (fun _ => True) l (fun _ => I))).
  intros [[ps g] e] _. unfold used. cbn.
  rewrite !renamePIDSet_union. f_equal; [f_equal|].
  * apply usedPIDsPats_rename.
  * apply usedPIDsExp_rename.
  * apply usedPIDsExp_rename.
Qed.

(** Renaming the PID `p` to `p'` in a frame removes `p` from its used PIDs, and adds
    `p'` if `p` was used. *)
Corollary usedPIDsFrame_rename :
  (forall f p p',
    usedPIDsFrame (renamePIDFrame p p' f) = if decide (p ∈ usedPIDsFrame f)
                                        then {[p']} ∪ usedPIDsFrame f ∖ {[p]}
                                        else usedPIDsFrame f ∖ {[p]}).
Proof.
  intros f p p'. fold (renamePIDSet p p' (usedPIDsFrame f)).
  destruct f; simpl; rewrite ?renamePIDSet_union;
    rewrite ?usedPIDsFrameId_rename, ?usedPIDsExps_rename, ?usedPIDsVals_rename,
            ?usedPIDsClauses_rename, ?usedPIDsExp_rename, ?usedPIDsVal_rename;
    reflexivity.
Qed.

(** Renaming the PID `p` to `p'` in a list of frames removes `p` from its used PIDs,
    and adds `p'` if `p` was used. *)
Lemma usedPIDsFrames_rename :
  forall l p p',
  flat_union usedPIDsFrame (map (renamePIDFrame p p') l) =
  if (decide (p ∈ flat_union usedPIDsFrame l))
  then {[p']} ∪ flat_union usedPIDsFrame l ∖ {[p]}
  else flat_union usedPIDsFrame l ∖ {[p]}.
Proof.
  intros. apply (flat_union_renamePIDSet _ _ _ _ _ _ (Forall_true (fun _ => True) l (fun _ => I))).
  intros x _. apply usedPIDsFrame_rename.
Qed.

(** Renaming the PID `p` to `p'` in a frame stack removes `p` from its used PIDs,
    and adds `p'` if `p` was used. *)
Corollary usedPIDsStack_rename :
  (forall fs p p',
    usedPIDsStack (renamePIDStack p p' fs) = if decide (p ∈ usedPIDsStack fs)
                                        then {[p']} ∪ usedPIDsStack fs ∖ {[p]}
                                        else usedPIDsStack fs ∖ {[p]}).
Proof.
  intros. unfold renamePIDStack. by rewrite usedPIDsFrames_rename.
Qed.

(** * Commuting PID renamings *)

(** The two orders of independent renamings agree. *)
Lemma renamings_agree_swap : forall from1 from2 to1 to2,
  from1 ≠ from2 -> from1 ≠ to2 -> from2 ≠ to1 ->
  forall ι, renamings_agree from1 to1 from2 to2 from2 to2 from1 to1 ι.
Proof.
  intros. unfold renamings_agree. cbn.
  repeat (case_match; cbn); eqb_to_eq; congruence.
Qed.

(** Two independent PID renamings (`from1 ≠ from2`, `from1 ≠ to2`,
    `from2 ≠ to1`) can be applied to an expression in either order. *)
Corollary renamePID_swap_exp :
  forall e from1 from2 to1 to2, from1 ≠ from2 -> from1 ≠ to2 -> from2 ≠ to1 ->
               renamePID from1 to1 (renamePID from2 to2 e) =
               renamePID from2 to2 (renamePID from1 to1 e).
Proof.
  intros. apply renamePID_agree.
  intros ι _. by apply renamings_agree_swap.
Qed.

(** Two independent PID renamings (`from1 ≠ from2`, `from1 ≠ to2`,
    `from2 ≠ to1`) can be applied to a value in either order. *)
Corollary renamePID_swap_val :
  forall v from1 from2 to1 to2, from1 ≠ from2 -> from1 ≠ to2 -> from2 ≠ to1 ->
               renamePIDVal from1 to1 (renamePIDVal from2 to2 v) =
               renamePIDVal from2 to2 (renamePIDVal from1 to1 v).
Proof.
  intros. apply renamePID_agree.
  intros ι _. by apply renamings_agree_swap.
Qed.

(** Two independent PID renamings (`from1 ≠ from2`, `from1 ≠ to2`,
    `from2 ≠ to1`) can be applied to a pattern in either order. *)
Corollary renamePID_swap_pat :
  forall pt from1 from2 to1 to2, from1 ≠ from2 -> from1 ≠ to2 -> from2 ≠ to1 ->
               renamePIDPat from1 to1 (renamePIDPat from2 to2 pt) =
               renamePIDPat from2 to2 (renamePIDPat from1 to1 pt).
Proof.
  intros. apply renamePID_agree.
  intros ι _. by apply renamings_agree_swap.
Qed.

(** Two independent PID renamings (`from1 ≠ from2`, `from1 ≠ to2`,
    `from2 ≠ to1`) can be applied to a list of patterns in either order. *)
Corollary renamePID_swap_pats :
  forall l from1 from2 to1 to2, from1 ≠ from2 -> from1 ≠ to2 -> from2 ≠ to1 ->
               map (renamePIDPat from1 to1) (map (renamePIDPat from2 to2) l) =
               map (renamePIDPat from2 to2) (map (renamePIDPat from1 to1) l).
Proof.
  intros. apply renamePID_agree_pats.
  intros ι _. by apply renamings_agree_swap.
Qed.

(** Two independent PID renamings (`from1 ≠ from2`, `from1 ≠ to2`,
    `from2 ≠ to1`) can be applied to a redex in either order. *)
Corollary renamePID_swap_red :
  forall r from1 from2 to1 to2, from1 ≠ from2 -> from1 ≠ to2 -> from2 ≠ to1 ->
               renamePIDRed from1 to1 (renamePIDRed from2 to2 r) =
               renamePIDRed from2 to2 (renamePIDRed from1 to1 r).
Proof.
  intros. apply renamePID_agree_red.
  intros ι _. by apply renamings_agree_swap.
Qed.

(** Two independent PID renamings (`from1 ≠ from2`, `from1 ≠ to2`,
    `from2 ≠ to1`) can be applied to a frame identifier in either order. *)
Corollary renamePID_swap_frameId :
  forall i from1 from2 to1 to2, from1 ≠ from2 -> from1 ≠ to2 -> from2 ≠ to1 ->
               renamePIDFrameId from1 to1 (renamePIDFrameId from2 to2 i) =
               renamePIDFrameId from2 to2 (renamePIDFrameId from1 to1 i).
Proof.
  intros. apply renamePID_agree_frameId.
  intros ι _. by apply renamings_agree_swap.
Qed.

(** Two independent PID renamings (`from1 ≠ from2`, `from1 ≠ to2`,
    `from2 ≠ to1`) can be applied to a frame in either order. *)
Corollary renamePID_swap_frame :
  forall f from1 from2 to1 to2, from1 ≠ from2 -> from1 ≠ to2 -> from2 ≠ to1 ->
               renamePIDFrame from1 to1 (renamePIDFrame from2 to2 f) =
               renamePIDFrame from2 to2 (renamePIDFrame from1 to1 f).
Proof.
  intros. apply renamePID_agree_frame.
  intros ι _. by apply renamings_agree_swap.
Qed.

(** Two independent PID renamings (`from1 ≠ from2`, `from1 ≠ to2`,
    `from2 ≠ to1`) can be applied to a frame stack in either order. *)
Corollary renamePID_swap_stack :
  forall fs from1 from2 to1 to2, from1 ≠ from2 -> from1 ≠ to2 -> from2 ≠ to1 ->
               renamePIDStack from1 to1 (renamePIDStack from2 to2 fs) =
               renamePIDStack from2 to2 (renamePIDStack from1 to1 fs).
Proof.
  intros. apply renamePID_agree_stack.
  intros ι _. by apply renamings_agree_swap.
Qed.

(** * Used PIDs under substitution, pattern matching and BIF evaluation

    The lemmas `*_usedPIDs` state that these operations do not introduce
    new PIDs: the PIDs of their results occur in their arguments. *)

(** Variable renaming does not change the used PIDs. *)
Lemma rename_usedPIDs :
  (forall e ρ, usedPIDsExp (rename ρ e) = usedPIDsExp e) /\
  (forall e ρ, usedPIDsNVal (renameNonVal ρ e) = usedPIDsNVal e) /\
  (forall e ρ, usedPIDsVal (renameVal ρ e) = usedPIDsVal e) /\
  (forall p ρ, usedPIDsPat (renamePat ρ p) = usedPIDsPat p).
Proof.
  apply Exp_ind with
    (PQ := Forall (fun p => forall ρ, usedPIDsPat (renamePat ρ p) = usedPIDsPat p))
    (PR := Forall (PBoth (fun p => forall ρ, usedPIDsPat (renamePat ρ p) = usedPIDsPat p)))
    (PT := Forall (fun seg =>
       (forall ρ, usedPIDsPat (renamePat ρ (seg_val seg)) = usedPIDsPat (seg_val seg)) /\
       (forall ρ, usedPIDsVal (renameVal ρ (seg_size seg)) = usedPIDsVal (seg_size seg))))
    (QV := Forall (fun e => forall ρ, usedPIDsVal (renameVal ρ e) = usedPIDsVal e))
    (Q := Forall (fun e => forall ρ, usedPIDsExp (rename ρ e) = usedPIDsExp e))
    (RV := Forall (PBoth (fun e => forall ρ, usedPIDsVal (renameVal ρ e) = usedPIDsVal e)))
    (R := Forall (PBoth (fun e => forall ρ, usedPIDsExp (rename ρ e) = usedPIDsExp e)))
    (W := Forall (fun '(pl, g, e) =>
       Forall (fun p => forall ρ, usedPIDsPat (renamePat ρ p) = usedPIDsPat p) pl /\
       (forall ρ, usedPIDsExp (rename ρ g) = usedPIDsExp g) /\
       (forall ρ, usedPIDsExp (rename ρ e) = usedPIDsExp e)))
    (Z := Forall (fun '(_, e) => forall ρ, usedPIDsExp (rename ρ e) = usedPIDsExp e))
    (VV := Forall (fun '(_, _, e) => forall ρ, usedPIDsExp (rename ρ e) = usedPIDsExp e)).
  all: try now (constructor; auto).
  all: intros; simpl; try rewrite H; try rewrite H0; try rewrite H1; try reflexivity.
  * (* VTuple *)
    apply (flat_union_map_Forall _ _ _ _ _ H); auto.
  * (* VMap *)
    apply (flat_union_map_Forall _ _ _ _ _ H).
    intros [x y] [Hx Hy]. cbn in *. by rewrite Hx, Hy.
  * by destruct n.
  * (* VClos *)
    f_equal. apply (flat_union_map_Forall _ _ _ _ _ H).
    intros [[? ?] b] Hb. apply Hb.
  * (* EValues *)
    apply (flat_union_map_Forall _ _ _ _ _ H); auto.
  * (* ETuple *)
    apply (flat_union_map_Forall _ _ _ _ _ H); auto.
  * (* EMap *)
    apply (flat_union_map_Forall _ _ _ _ _ H).
    intros [x y] [Hx Hy]. cbn in *. by rewrite Hx, Hy.
  * (* ECall *)
    f_equal. apply (flat_union_map_Forall _ _ _ _ _ H1); auto.
  * (* EPrimOp *)
    apply (flat_union_map_Forall _ _ _ _ _ H); auto.
  * (* EApp *)
    f_equal. apply (flat_union_map_Forall _ _ _ _ _ H0); auto.
  * (* ECase *)
    f_equal. apply (flat_union_map_Forall _ _ _ _ _ H0).
    intros [[ps g] b] (Hps & Hg & Hb). cbn. rewrite Hg, Hb. do 2 f_equal.
    apply (flat_union_map_Forall _ _ _ _ _ Hps); auto.
  * (* ELetRec *)
    f_equal. apply (flat_union_map_Forall _ _ _ _ _ H0).
    intros [? b] Hb. apply Hb.
  * (* EBin *)
    apply (flat_union_map_Forall _ _ _ _ _ H); auto.
  * (* ESeg *)
    destruct seg as [v s u t sg en]. simpl in *. by rewrite H, H0.
  * (* PTuple *)
    apply (flat_union_map_Forall _ _ _ _ _ H); auto.
  * (* PMap *)
    apply (flat_union_map_Forall _ _ _ _ _ H).
    intros [x y] [Hx Hy]. cbn in *. by rewrite Hx, Hy.
  * (* PBin *)
    apply (flat_union_map_Forall _ _ _ _ _ H).
    intros [v s u t sg en] [Hv Hs]. cbn in *. by rewrite Hv, Hs.
Qed.

(** The PID `ι` is used in one of the values of the substitution `ξ`. *)
Local Definition usedInSubst (ι : PID) (ξ : Substitution) : Prop :=
  exists n v, ξ n = inl v /\ ι ∈ (usedPIDsVal v).

(** The values of `upn n ξ` use only PIDs of the values of `ξ`. *)
Local Lemma usedInSubst_upn : forall n ι ξ,
  usedInSubst ι (upn n ξ) -> usedInSubst ι ξ.
Proof.
  intros n ι ξ (x & v & Hx & Hι). apply upn_inl_eq_1 in Hx.
  do 2 eexists. split; [exact Hx|].
  by rewrite (proj1 (proj2 (proj2 rename_usedPIDs))).
Qed.

(** The PIDs used in a substituted term are used either in the term, or in
    a value of the substitution. *)
Lemma subst_usedPIDs :
  (forall e ι ξ, ι ∈ (usedPIDsExp e.[ξ]) -> ι ∈ (usedPIDsExp e) \/ exists n v, ξ n = inl v /\ ι ∈ (usedPIDsVal v))
  /\
  (forall e ι ξ, ι ∈ (usedPIDsNVal e.[ξ]ₑ ) -> ι ∈ (usedPIDsNVal e) \/ exists n v, ξ n = inl v /\ ι ∈ (usedPIDsVal v))
  /\
  (forall e ι ξ, ι ∈ (usedPIDsVal e.[ξ]ᵥ ) -> ι ∈ (usedPIDsVal e) \/ exists n v, ξ n = inl v /\ ι ∈ (usedPIDsVal v))
  /\
  (forall p ι ξ, ι ∈ (usedPIDsPat p.[ξ]ₚ ) -> ι ∈ (usedPIDsPat p) \/ exists n v, ξ n = inl v /\ ι ∈ (usedPIDsVal v)).
Proof.
  apply Exp_ind with
    (PQ := Forall (fun p => forall ι, forall ξ, ι ∈ (usedPIDsPat p.[ξ]ₚ) -> ι ∈ (usedPIDsPat p) \/ usedInSubst ι ξ))
    (PR := Forall (PBoth (fun p => forall ι, forall ξ, ι ∈ (usedPIDsPat p.[ξ]ₚ) -> ι ∈ (usedPIDsPat p) \/ usedInSubst ι ξ)))
    (PT := Forall (fun seg =>
       (forall ι, forall ξ, ι ∈ (usedPIDsPat (seg_val seg).[ξ]ₚ) -> ι ∈ (usedPIDsPat (seg_val seg)) \/ usedInSubst ι ξ) /\
       (forall ι, forall ξ, ι ∈ (usedPIDsVal (seg_size seg).[ξ]ᵥ) -> ι ∈ (usedPIDsVal (seg_size seg)) \/ usedInSubst ι ξ)))
    (QV := Forall (fun v => forall ι, forall ξ, ι ∈ (usedPIDsVal v.[ξ]ᵥ) -> ι ∈ (usedPIDsVal v) \/ usedInSubst ι ξ))
    (Q := Forall (fun e => forall ι, forall ξ, ι ∈ (usedPIDsExp e.[ξ]) -> ι ∈ (usedPIDsExp e) \/ usedInSubst ι ξ))
    (RV := Forall (PBoth (fun v => forall ι, forall ξ, ι ∈ (usedPIDsVal v.[ξ]ᵥ) -> ι ∈ (usedPIDsVal v) \/ usedInSubst ι ξ)))
    (R := Forall (PBoth (fun e => forall ι, forall ξ, ι ∈ (usedPIDsExp e.[ξ]) -> ι ∈ (usedPIDsExp e) \/ usedInSubst ι ξ)))
    (W := Forall (fun '(pl, g, e) =>
       Forall (fun p => forall ι, forall ξ, ι ∈ (usedPIDsPat p.[ξ]ₚ) -> ι ∈ (usedPIDsPat p) \/ usedInSubst ι ξ) pl /\
       (forall ι, forall ξ, ι ∈ (usedPIDsExp g.[ξ]) -> ι ∈ (usedPIDsExp g) \/ usedInSubst ι ξ) /\
       (forall ι, forall ξ, ι ∈ (usedPIDsExp e.[ξ]) -> ι ∈ (usedPIDsExp e) \/ usedInSubst ι ξ)))
    (Z := Forall (fun '(_, e) => forall ι, forall ξ, ι ∈ (usedPIDsExp e.[ξ]) -> ι ∈ (usedPIDsExp e) \/ usedInSubst ι ξ))
    (VV := Forall (fun '(_, _, e) => forall ι, forall ξ, ι ∈ (usedPIDsExp e.[ξ]) -> ι ∈ (usedPIDsExp e) \/ usedInSubst ι ξ)).
  all: try now (constructor; auto).
  all: intros; simpl in *; auto.
  * (* VCons *)
    apply elem_of_union in H1 as [Hι|Hι].
    - apply H in Hι. set_solver.
    - apply H0 in Hι. set_solver.
  * (* VTuple *)
    revert H0. apply (flat_union_map_or _ _ _ _ _ _ _ H).
    intros x Hx. apply Hx.
  * (* VMap *)
    revert H0. apply (flat_union_map_or _ _ _ _ _ _ _ H).
    intros [x y] [Hx Hy] Hιxy. cbn in *. apply elem_of_union in Hιxy as [Hι|Hι].
    - apply Hx in Hι. set_solver.
    - apply Hy in Hι. set_solver.
  * (* VVar *)
    right. case_match; [|set_solver]. do 2 eexists. split; eassumption.
  * (* VFunId *)
    destruct n. right. case_match; [|set_solver]. do 2 eexists. split; eassumption.
  * (* VClos *)
    apply elem_of_union in H1 as [Hι|Hι].
    - apply H0 in Hι as [Hι|Hι]; [set_solver|]. right. by eapply usedInSubst_upn.
    - apply (flat_union_map_or _ (fun x => usedPIDsExp x.2) _ _ (usedInSubst ι ξ) _ _ H) in Hι.
      + set_solver.
      + intros [[? ?] b] Hb Hιb. apply Hb in Hιb as [Hιb|Hιb]; [by left|].
        right. by eapply usedInSubst_upn.
  * (* EFun *)
    apply H in H0 as [Hι|Hι]; [by left|]. right. by eapply usedInSubst_upn.
  * (* EValues *)
    revert H0. apply (flat_union_map_or _ _ _ _ _ _ _ H).
    intros x Hx. apply Hx.
  * (* ECons *)
    apply elem_of_union in H1 as [Hι|Hι].
    - apply H in Hι. set_solver.
    - apply H0 in Hι. set_solver.
  * (* ETuple *)
    revert H0. apply (flat_union_map_or _ _ _ _ _ _ _ H).
    intros x Hx. apply Hx.
  * (* EMap *)
    revert H0. apply (flat_union_map_or _ _ _ _ _ _ _ H).
    intros [x y] [Hx Hy] Hιxy. cbn in *. apply elem_of_union in Hιxy as [Hι|Hι].
    - apply Hx in Hι. set_solver.
    - apply Hy in Hι. set_solver.
  * (* ECall *)
    apply elem_of_union in H2 as [Hι|Hι]; [apply elem_of_union in Hι as [Hι|Hι]|].
    - apply H in Hι. set_solver.
    - apply H0 in Hι. set_solver.
    - apply (flat_union_map_or _ usedPIDsExp _ _ (usedInSubst ι ξ) _ _ H1) in Hι; [set_solver|auto].
  * (* EPrimOp *)
    revert H0. apply (flat_union_map_or _ _ _ _ _ _ _ H).
    intros x Hx. apply Hx.
  * (* EApp *)
    apply elem_of_union in H1 as [Hι|Hι].
    - apply H in Hι. set_solver.
    - apply (flat_union_map_or _ usedPIDsExp _ _ (usedInSubst ι ξ) _ _ H0) in Hι; [set_solver|auto].
  * (* ECase *)
    apply elem_of_union in H1 as [Hι|Hι].
    - apply H in Hι. set_solver.
    - apply (flat_union_map_or _ (fun x =>
        flat_union usedPIDsPat x.1.1 ∪ usedPIDsExp x.1.2 ∪ usedPIDsExp x.2) _ _ (usedInSubst ι ξ) _ _ H0) in Hι.
      1: set_solver.
      intros [[ps g] b] (Hps & Hg & Hb) Hιx. cbn in *.
      apply elem_of_union in Hιx as [Hιx|Hιx]; [apply elem_of_union in Hιx as [Hιx|Hιx]|].
      + apply (flat_union_map_or _ usedPIDsPat _ _ (usedInSubst ι ξ) _ _ Hps) in Hιx; [set_solver|auto].
      + apply Hg in Hιx as [Hιx|Hιx]; [set_solver|]. right. by eapply usedInSubst_upn.
      + apply Hb in Hιx as [Hιx|Hιx]; [set_solver|]. right. by eapply usedInSubst_upn.
  * (* ELet *)
    apply elem_of_union in H1 as [Hι|Hι].
    - apply H in Hι. set_solver.
    - apply H0 in Hι as [Hι|Hι]; [set_solver|]. right. by eapply usedInSubst_upn.
  * (* ESeq *)
    apply elem_of_union in H1 as [Hι|Hι].
    - apply H in Hι. set_solver.
    - apply H0 in Hι. set_solver.
  * (* ELetRec *)
    apply elem_of_union in H1 as [Hι|Hι].
    - apply H in Hι as [Hι|Hι]; [set_solver|]. right. by eapply usedInSubst_upn.
    - apply (flat_union_map_or _ (fun x => usedPIDsExp x.2) _ _ (usedInSubst ι ξ) _ _ H0) in Hι.
      + set_solver.
      + intros [? b] Hb Hιb. apply Hb in Hιb as [Hιb|Hιb]; [by left|].
        right. by eapply usedInSubst_upn.
  * (* ETry *)
    apply elem_of_union in H2 as [Hι|Hι]; [apply elem_of_union in Hι as [Hι|Hι]|].
    - apply H in Hι. set_solver.
    - apply H0 in Hι as [Hι|Hι]; [set_solver|]. right. by eapply usedInSubst_upn.
    - apply H1 in Hι as [Hι|Hι]; [set_solver|]. right. by eapply usedInSubst_upn.
  * (* EBin *)
    revert H0. apply (flat_union_map_or _ _ _ _ _ _ _ H).
    intros x Hx. apply Hx.
  * (* ESeg *)
    destruct seg as [v s u t sg en]. simpl in *. apply elem_of_union in H1 as [Hι|Hι].
    - apply H in Hι. set_solver.
    - apply H0 in Hι. set_solver.
  * (* PCons *)
    apply elem_of_union in H1 as [Hι|Hι].
    - apply H in Hι. set_solver.
    - apply H0 in Hι. set_solver.
  * (* PTuple *)
    revert H0. apply (flat_union_map_or _ _ _ _ _ _ _ H).
    intros x Hx. apply Hx.
  * (* PMap *)
    revert H0. apply (flat_union_map_or _ _ _ _ _ _ _ H).
    intros [x y] [Hx Hy] Hιxy. cbn in *. apply elem_of_union in Hιxy as [Hι|Hι].
    - apply Hx in Hι. set_solver.
    - apply Hy in Hι. set_solver.
  * (* PBin *)
    revert H0. apply (flat_union_map_or _ _ _ _ _ _ _ H).
    intros [v s u t sg en] [Hv Hs] Hιx. cbn in *. apply elem_of_union in Hιx as [Hι|Hι].
    - apply Hv in Hι. set_solver.
    - apply Hs in Hι. set_solver.
Qed.

(** The values of `list_subst vs idsubst` are elements of `vs`. *)
Corollary list_subst_idsubst_inl :
  forall vs v x,
    list_subst vs idsubst x = inl v ->
    v ∈ vs.
Proof.
  intros. pose proof (list_subst_get_possibilities x vs idsubst).
  firstorder.
  * rewrite H in H0. inv H0. by apply nth_elem_of.
  * rewrite H in H0. inv H0.
Qed.

(** The PIDs of the bindings of a successful match occur in the matched
    value. *)
Lemma match_pattern_usedPIDs :
  forall p v vs' ι,
    match_pattern p v = Matches vs' ->
    ι ∈ (flat_union usedPIDsVal vs') ->
    ι ∈ (usedPIDsVal v).
Proof.
  induction p using Pat_ind_weakened with
    (Q := fun l => Forall (fun p => forall v vs' ι, match_pattern p v = Matches vs' ->
    ι ∈ (flat_union usedPIDsVal vs') ->
    ι ∈ (usedPIDsVal v)) l)
    (R := fun l => Forall (fun '(p1, p2) => (forall v vs' ι, match_pattern p1 v = Matches vs' ->
    ι ∈ (flat_union usedPIDsVal vs') ->
    ι ∈ (usedPIDsVal v)) /\
    (forall v vs' ι, match_pattern p2 v = Matches vs' ->
    ι ∈ (flat_union usedPIDsVal vs') ->
    ι ∈ (usedPIDsVal v)) ) l)
    (T := fun l => Forall (fun seg => forall v vs' ι, match_pattern (seg_val seg) v = Matches vs' ->
    ι ∈ (flat_union usedPIDsVal vs') ->
    ι ∈ (usedPIDsVal v)) l).
  all: intros; try now (constructor; auto).
  1-3: try destruct v; inv H.
  all: simpl in *; try by set_solver.
  * case_match. 2: congruence. inv H2. set_solver.
  * case_match; try congruence.
    subst. unfold match_and in H.
    do 2 (case_match; try congruence). inv H.
    rewrite flat_union_app in H0.
    apply elem_of_union in H0 as [H0|H0].
    - eapply IHp1 in H0. 2: eassumption. simpl. set_solver.
    - eapply IHp2 in H0. 2: eassumption. simpl. set_solver.
  * destruct v; try now inv H. simpl in *. generalize dependent l0.
    generalize dependent vs'.
    induction l; intros; destruct l0; inv H. 1: inv H0.
    inv IHp. unfold match_and in H2.
    do 2 (case_match; try congruence). inv H2.
    rewrite flat_union_app in H0.
    apply elem_of_union in H0 as [H0|H0].
    - eapply H3 in H; [|exact H0]. simpl. set_solver.
    - simpl. apply elem_of_union. right. exact (IHl H4 _ H0 _ H1).
  * destruct v; try now inv H. simpl in *. generalize dependent l0.
    generalize dependent vs'.
    induction l; intros; destruct l0; inv H.
    1: inv H0.
    1: destruct a; inv H2.
    inv IHp. destruct a as [p1 p2], p as [v1 v2], H3 as [Hp1 Hp2]. simpl in H2.
    unfold match_and in H2 at 1 2.
    repeat case_match; try congruence.
    inv H2.
    do 2 rewrite flat_union_app in H0.
    apply elem_of_union in H0 as [H0|H0]; [apply elem_of_union in H0 as [H0|H0]|].
    - eapply Hp1 in H3; [|exact H0]. simpl. set_solver.
    - eapply Hp2 in H5; [|exact H0]. simpl. set_solver.
    - simpl. apply elem_of_union. right. exact (IHl H4 _ H0 _ H1).
  * destruct v; try now inv H. simpl in *.
    generalize dependent vs'. generalize dependent bits.
    induction l; intros bits vs' H H0.
    - case_match; try congruence. inv H. inv H0.
    - destruct a as [va sz un ty sg en]. inv IHp. specialize (IHl H4). clear H4.
      assert (Hdec : ∀ b vs, bind_match (decode_bits b ty (N.of_nat un) sg en) (match_pattern va) = Matches vs ->
                ι ∈ flat_union usedPIDsVal vs -> ι ∈ (∅ : gset PID)).
      { intros b vs0 Hd Hi. unfold bind_match, decode_bits in Hd.
        destruct ty; simpl in Hd; try congruence.
        all: try exact (H3 _ _ _ Hd Hi).
        destruct (bvn_n b `mod` N.of_nat un =? 0)%N; simpl in Hd; try congruence.
        exact (H3 _ _ _ Hd Hi). }
      clear H3.
      repeat (case_match; subst; try congruence).
      + exact (Hdec _ _ H H0).
      + unfold match_and in H. repeat case_match; try congruence.
        inv H. rewrite flat_union_app in H0.
        apply elem_of_union in H0 as [H0|H0].
        -- exact (Hdec _ _ H3 H0).
        -- exact (IHl _ _ H4 H0).
Qed.

(** The PIDs of the bindings of a successful list match occur in the matched
    values. *)
Lemma match_pattern_list_usedPIDs :
  forall lp vs vs' ι,
    match_pattern_list lp vs = Matches vs' ->
    ι ∈ (flat_union usedPIDsVal vs') ->
    ι ∈ (flat_union usedPIDsVal vs).
Proof.
  induction lp; destruct vs; intros; inv H. inv H0.
  unfold match_and in H2.
  repeat (case_match; try congruence). inv H2.
  rewrite flat_union_app in H0. apply elem_of_union in H0 as [|].
  - eapply match_pattern_usedPIDs in H. 2: eassumption.
    apply elem_of_union. by left.
  - eapply IHlp in H1; eauto. simpl.
    apply elem_of_union. by right.
Qed.

(** These lemmas are only used to speed up the compilation of the following
    lemmas (`set_solver` is slow on such goals). *)
Lemma empty_2_subseteq {A} {Eqdec : EqDecision A} {count : Countable A} : forall S : gset A,
  (∅ ∪ ∅) ⊆ S.
Proof.
  intros. set_solver.
Qed.

Lemma empty_3_subseteq {A} {Eqdec : EqDecision A} {count : Countable A} : forall S : gset A,
  ∅ ∪ (∅ ∪ ∅) ⊆ S.
Proof.
  intros. set_solver.
Qed.

Lemma empty_4_subseteq {A} {Eqdec : EqDecision A} {count : Countable A} : forall S : gset A,
  ∅ ∪ (∅ ∪ (∅ ∪ ∅)) ⊆ S.
Proof.
  intros. set_solver.
Qed.

Lemma empty_5_subseteq {A} {Eqdec : EqDecision A} {count : Countable A} : forall S : gset A,
  ∅ ∪ (∅ ∪ (∅ ∪ (∅ ∪ ∅))) ⊆ S.
Proof.
  intros. set_solver.
Qed.

(** Solves goals stating that a union of empty sets is a subset of a set. *)
Ltac empty_subseteq_tac :=
  match goal with
  | |- ∅ ∪ ∅ ⊆ _ => apply empty_2_subseteq
  | |- ∅ ∪ (∅ ∪ ∅) ⊆ _ => apply empty_3_subseteq
  | |- ∅ ∪ (∅ ∪ (∅ ∪ ∅)) ⊆ _ => apply empty_4_subseteq 
  | |- ∅ ∪ (∅ ∪ (∅ ∪ (∅ ∪ ∅))) ⊆ _ => apply empty_5_subseteq
  end.

(** IO BIFs do not introduce new PIDs. *)
Lemma eval_io_usedPIDs :
  forall vl m f r eff',
    eval_io m f vl = (r, eff') ->
    usedPIDsRed r ⊆ flat_union usedPIDsVal vl.
Proof.
  intros. unfold eval_io in H. case_match; try invSome; simpl; try empty_subseteq_tac.
  all: clear H0.
  all: destruct vl; try invSome; try set_solver.
  all: simpl in *; destruct vl; try invSome; try set_solver.
  simpl in *; destruct vl; try invSome; try set_solver.
Qed.

(** Logical BIFs do not introduce new PIDs. *)
Lemma eval_logical_usedPIDs :
  forall vl m f,
    usedPIDsRed (eval_logical m f vl) ⊆ flat_union usedPIDsVal vl.
Proof.
  intros. unfold eval_logical.
  case_match; try invSome; simpl; try empty_subseteq_tac.
  all: repeat case_match; try invSome; simpl; try empty_subseteq_tac.
  all: subst; clear; set_solver.
Qed.

(** Equality BIFs do not introduce new PIDs. *)
Lemma eval_equality_usedPIDs :
  forall vl m f,
    usedPIDsRed (eval_equality m f vl) ⊆ flat_union usedPIDsVal vl.
Proof.
  intros. unfold eval_equality.
  case_match; try invSome; simpl; try empty_subseteq_tac.
  all: repeat case_match; try invSome; simpl; try empty_subseteq_tac.
  all: subst; simpl; set_solver.
Qed.

(** List transformation BIFs (`++`, `--`, `split`) do not introduce new
    PIDs. *)
Lemma eval_transform_list_usedPIDs :
  forall vl m f,
    usedPIDsRed (eval_transform_list m f vl) ⊆ flat_union usedPIDsVal vl.
Proof.
  intros. unfold eval_transform_list.
  case_match; try invSome; simpl; try empty_subseteq_tac.
  all: repeat case_match; try invSome; simpl; try empty_subseteq_tac.
  all: subst.
  {
    induction v; simpl.
    1-3,5-10: set_solver.
    repeat case_match; try set_solver.
  }
  {
    revert v.
    induction v0; simpl; destruct v; try clear IHv1; simpl; try empty_subseteq_tac.
    (* remember + clear significantly speeds up set_solver *)
    all: try by (try remember (flat_union _ _) as X; clear; set_solver).
    all: case_match; simpl; try rewrite eval_subtract_nil; simpl; try assumption;
        try by (try remember (flat_union _ _) as X; clear; set_solver).
    case_match. clear H. simpl in *; try set_solver.
    assert (forall v v', usedPIDsVal (subtract_elem v v') ⊆ usedPIDsVal v). {
      clear. induction v; intros; simpl; try set_solver.
      case_match; try set_solver.
    }
    specialize (IHv0_2 (VCons v1 (subtract_elem v2 v0_1))). clear IHv0_1 H0 H.
    specialize (H2 (VCons v1 v2) v0_1). simpl in *. rewrite H1 in H2.
    set_solver.
  }
  {
    (* eval_split *)
    assert (Hsplit : forall n w l1 l2, split_cons n w = Some (l1, l2) ->
              usedPIDsVal l1 ∪ usedPIDsVal l2 ⊆ usedPIDsVal w).
    { clear. induction n; intros w l1 l2 Hs; simpl in Hs.
      - inv Hs. simpl. set_solver.
      - destruct w; try discriminate. case_match; try discriminate.
        destruct p. inv Hs. apply IHn in H. simpl. set_solver. }
    unfold eval_split.
    destruct v; simpl; try (clear; set_solver).
    destruct l; simpl; try (clear; set_solver).
    destruct v0; simpl; try (clear; set_solver).
    all: case_match; simpl; try (clear; set_solver).
    all: case_match; simpl; try (clear; set_solver).
    all: destruct p; apply Hsplit in H1; simpl in *; set_solver.
  }
Qed.

(** List-tuple conversion BIFs do not introduce new PIDs. *)
Lemma eval_list_tuple_usedPIDs :
  forall vl m f,
    usedPIDsRed (eval_list_tuple m f vl) ⊆ flat_union usedPIDsVal vl.
Proof.
  unfold eval_list_tuple. intros.
  case_match; try invSome; simpl; try empty_subseteq_tac.
  all: repeat case_match; try invSome; simpl; try empty_subseteq_tac.
  3: clear; set_solver.
  {
    subst. clear. destruct v; simpl; try set_solver.
    induction l; try set_solver.
  }
  {
    subst. generalize dependent l0. clear. induction v; intros; simpl in *; try invSome; try set_solver.
    case_match; try set_solver.
  }
Qed.

(** Strings converted to lists contain no PIDs. *)
Lemma string_to_vcons_usedPIDs :
  forall s, usedPIDsVal (string_to_vcons s) = ∅.
Proof.
  induction s; simpl; set_solver.
Qed.

(** The conversion BIFs of `eval_convert` (e.g., `list_to_atom`) do not
    introduce new PIDs. *)
Lemma eval_convert_usedPIDs :
  forall vl m f r eff,
    eval_convert m f vl = (r, eff) ->
    usedPIDsRed r ⊆ flat_union usedPIDsVal vl.
Proof.
  unfold eval_convert. intros.
  case_match; inv H; simpl.
  all: try empty_subseteq_tac.
  * case_match.
    1:inv H2; simpl; try set_solver.
    subst. case_match.
    2:inv H2; simpl; try set_solver.
    case_match.
    2:inv H2; simpl; try set_solver.
    inv H2. simpl; try set_solver.
  * destruct vl as [|v1 [|v2 [|v3 vl]]]; simpl in H2; try invSome.
    - clear. simpl. empty_subseteq_tac.
    - destruct v1; try (destruct l); try simpl in H2; try invSome; simpl.
      all: try empty_subseteq_tac.
      all: try by (clear; set_solver).
      rewrite string_to_vcons_usedPIDs. empty_subseteq_tac.
    - destruct v1; try (destruct l); try simpl in H2; try invSome; simpl.
      all: try by (clear; set_solver).
      destruct v2; try (destruct l); try simpl in H2; try invSome; simpl.
      all: try empty_subseteq_tac.
      all: try by (clear; set_solver).
      case_match; invSome; simpl.
      1: empty_subseteq_tac.
      rewrite string_to_vcons_usedPIDs. empty_subseteq_tac.
    - destruct v1; try (destruct l); try simpl in H2; try invSome; simpl.
      all: try empty_subseteq_tac.
      destruct v2; try (destruct l); try simpl in H2; try invSome; simpl.
      all: try empty_subseteq_tac.
Qed.

(** Comparison BIFs do not introduce new PIDs. *)
Lemma eval_cmp_usedPIDs :
  forall vl m f,
    usedPIDsRed (eval_cmp m f vl) ⊆ flat_union usedPIDsVal vl.
Proof.
  intros. unfold eval_cmp.
  case_match; try empty_subseteq_tac.
  all: repeat case_match; simpl; try empty_subseteq_tac.
  all: subst; clear; set_solver.
Qed.

(** `length` does not introduce new PIDs. *)
Lemma eval_length_usedPIDs :
  forall vl, usedPIDsRed (eval_length vl) ⊆ flat_union usedPIDsVal vl.
Proof.
  intros. unfold eval_length.
  case_match. set_solver.
  case_match. 2: set_solver.
  subst. case_match. 2: set_solver.
  induction v; try set_solver.
Qed.

(** `tuple_size` does not introduce new PIDs. *)
Lemma eval_tuple_size_usedPIDs :
  forall vl, usedPIDsRed (eval_tuple_size vl) ⊆ flat_union usedPIDsVal vl.
Proof.
  intros. unfold eval_tuple_size.
  case_match; try empty_subseteq_tac.
  all: repeat case_match; simpl; try empty_subseteq_tac.
  all: subst; clear; set_solver.
Qed.

(** `hd` and `tl` do not introduce new PIDs. *)
Lemma eval_hd_tl_usedPIDs :
  forall vl m f,
    usedPIDsRed (eval_hd_tl m f vl) ⊆ flat_union usedPIDsVal vl.
Proof.
  intros. unfold eval_hd_tl.
  case_match; try empty_subseteq_tac.
  all: repeat case_match; simpl; try empty_subseteq_tac.
  all: subst; clear; set_solver.
Qed.

(** `element` and `setelement` do not introduce new PIDs. *)
Lemma eval_elem_tuple_usedPIDs :
  forall vl m f,
    usedPIDsRed (eval_elem_tuple m f vl) ⊆ flat_union usedPIDsVal vl.
Proof.
  intros. unfold eval_elem_tuple.
  case_match; try invSome; simpl; try empty_subseteq_tac.
  all: repeat case_match; try invSome; simpl; try empty_subseteq_tac.
  all: subst; try by (clear; set_solver).
  * remember (_ (Pos.to_nat p)) as n. clear Heqn. cbn.
    generalize dependent n.
    induction l2; destruct n; simpl; set_solver.
  * remember (_ (Pos.to_nat p)) as n. clear Heqn H.
    generalize dependent l4. revert n. induction l2; destruct n; intros; simpl in *; try invSome.
    - set_solver.
    - case_match. apply IHl2 in H; invSome; try set_solver. congruence.
Qed.

(** Type checking BIFs do not introduce new PIDs. *)
Lemma eval_check_usedPIDs :
  forall vl m f,
    usedPIDsRed (eval_check m f vl) ⊆ flat_union usedPIDsVal vl.
Proof.
  intros. unfold eval_check.
  case_match; try invSome; simpl; try empty_subseteq_tac.
  all: repeat case_match; try invSome; simpl; try empty_subseteq_tac.
  all: subst; try by (clear; set_solver).
Qed.

(** The exceptions of concurrent BIFs in the sequential semantics do not
    introduce new PIDs. *)
Lemma eval_concurrent_usedPIDs :
  forall vl m f r,
    eval_concurrent m f vl = Some r ->
    usedPIDsRed r ⊆ flat_union usedPIDsVal vl.
Proof.
  intros. unfold eval_concurrent in H.
  case_match; simpl; try invSome; simpl; try empty_subseteq_tac.
  all: repeat case_match; try invSome; simpl; try empty_subseteq_tac.
Qed.

(** Arithmetic BIFs do not introduce new PIDs. *)
Lemma eval_arith_usedPIDs :
  forall vl m f,
    usedPIDsRed (eval_arith m f vl) ⊆ flat_union usedPIDsVal vl.
Proof.
  intros. unfold eval_arith.
  case_match; try invSome; simpl; try empty_subseteq_tac.
  all: repeat case_match; try invSome; simpl; try empty_subseteq_tac.
  all: subst; clear; set_solver.
Qed.

(** Exception raising BIFs do not introduce new PIDs. *)
Lemma eval_error_usedPIDs :
  forall vl m f r,
    eval_error m f vl = Some r ->
    usedPIDsRed (r) ⊆ flat_union usedPIDsVal vl.
Proof.
  intros. unfold eval_error in H.
  case_match; try invSome; simpl; try empty_subseteq_tac.
  all: repeat case_match; try invSome; simpl; try empty_subseteq_tac.
  all: subst; try by (clear; set_solver).
Qed.

(** `fun_info` does not introduce new PIDs. *)
Lemma eval_funinfo_usedPIDs :
  forall vl,
    usedPIDsRed (eval_funinfo vl) ⊆ flat_union usedPIDsVal vl.
Proof.
  intros. unfold eval_funinfo.
  case_match; try invSome; simpl; try empty_subseteq_tac.
  all: repeat case_match; try invSome; simpl; try empty_subseteq_tac.
  all: subst; try by (clear; set_solver).
Qed.

(** The PIDs of a value found in a map occur in the map. *)
Lemma map_get_usedPIDs : forall l k v,
  map_get k l = Some v -> usedPIDsVal v ⊆ usedPIDsVal (VMap l).
Proof.
  induction l as [|[k' v'] l IH]; intros; simpl in *. 1: discriminate.
  destruct (Val_ltb k' k).
  - apply IH in H. set_solver.
  - destruct (Val_eqb k k'); inv H; set_solver.
Qed.

(** Inserting into a map does not introduce new PIDs. *)
Lemma map_put_usedPIDs : forall l k v,
  usedPIDsVal (VMap (map_put k v l)) ⊆ usedPIDsVal k ∪ usedPIDsVal v ∪ usedPIDsVal (VMap l).
Proof.
  induction l as [|[k' v'] l IH]; intros; simpl in *. 1: set_solver.
  destruct (Val_ltb k k'); simpl; [set_solver|].
  destruct (Val_eqb k k'); simpl; [set_solver|].
  specialize (IH k v). simpl in IH. set_solver.
Qed.

(** Converting a Core Erlang list to a meta-level list does not introduce new
    PIDs. *)
Lemma mk_list_flat_union_usedPIDs : forall v l,
  mk_list v = Some l -> flat_union usedPIDsVal l ⊆ usedPIDsVal v.
Proof.
  induction v; intros; simpl in *; try discriminate.
  - inv H. set_solver.
  - destruct (mk_list v2) eqn:E; inv H. specialize (IHv2 l0 eq_refl). simpl. set_solver.
Qed.

(** Inserting a list of keys into a map does not introduce new PIDs. *)
Lemma fold_map_put_usedPIDs : forall items value m,
  usedPIDsVal (VMap (fold_left (λ m0 k, map_put k value m0) items m)) ⊆
  flat_union usedPIDsVal items ∪ usedPIDsVal value ∪ usedPIDsVal (VMap m).
Proof.
  induction items; intros; simpl. 1: set_solver.
  etrans. apply IHitems.
  pose proof (map_put_usedPIDs m a value). set_solver.
Qed.

(** Map BIFs do not introduce new PIDs. *)
Lemma eval_map_bifs_usedPIDs :
  forall vl m f,
    usedPIDsRed (eval_map_bifs m f vl) ⊆ flat_union usedPIDsVal vl.
Proof.
  intros. unfold eval_map_bifs.
  case_match; try invSome; simpl; try empty_subseteq_tac.
  all: repeat case_match; try invSome; simpl; try empty_subseteq_tac.
  all: subst; try by (clear; set_solver).
  * apply map_get_usedPIDs in H4. simpl in H4; set_solver.
  * apply map_get_usedPIDs in H5. simpl in H5; set_solver.
  * clear.
    pose proof map_put_usedPIDs l2 v v0. simpl in H. set_solver.
  * apply mk_list_flat_union_usedPIDs in H3.
    pose proof (fold_map_put_usedPIDs l1 v0 []). simpl in H0.
    clear H. remember (flat_union _ l1) as x. clear Heqx.
    remember (flat_union _ _) as y. clear Heqy. set_solver.
Qed.

(** Bitstring size BIFs do not introduce new PIDs. *)
Lemma eval_bin_size_usedPIDs :
  forall vl m f,
    usedPIDsRed (eval_bin_size m f vl) ⊆ flat_union usedPIDsVal vl.
Proof.
  intros. unfold eval_bin_size.
  case_match; try invSome; simpl; try empty_subseteq_tac.
  all: repeat case_match; try invSome; simpl; try empty_subseteq_tac.
  all: subst; try by (clear; set_solver).
Qed.

(** A Core Erlang list built from PID-free values is PID-free. *)
Lemma meta_to_cons_usedPIDs_empty :
  forall l, Forall (fun v => usedPIDsVal v = ∅) l ->
    usedPIDsVal (meta_to_cons l) = ∅.
Proof.
  induction l; intros H; simpl; try set_solver.
  inv H. rewrite H2, IHl; auto.
Qed.

(** Bitstring-to-list conversion BIFs do not introduce new PIDs. *)
Lemma eval_bin_to_list_usedPIDs :
  forall vl m f,
    usedPIDsRed (eval_bin_to_list m f vl) ⊆ flat_union usedPIDsVal vl.
Proof.
  intros. unfold eval_bin_to_list.
  case_match; try invSome; simpl; try empty_subseteq_tac.
  all: repeat case_match; try invSome; simpl; try empty_subseteq_tac.
  all: subst; try by (clear; set_solver).
  - rewrite meta_to_cons_usedPIDs_empty; [set_solver|].
    apply Forall_map. apply Forall_true. intros. reflexivity.
  - rewrite meta_to_cons_usedPIDs_empty; [set_solver|].
    apply Forall_app. split.
    + apply Forall_map. apply Forall_true. intros. reflexivity.
    + constructor.
  - rewrite meta_to_cons_usedPIDs_empty; [set_solver|].
    apply Forall_app. split.
    + apply Forall_map. apply Forall_true. intros. reflexivity.
    + by constructor.
Qed.

(** The PIDs of a Core Erlang list built from a meta-level list are the PIDs
    of its elements. *)
Lemma meta_to_cons_usedPIDs : forall l,
  usedPIDsVal (meta_to_cons l) = flat_union usedPIDsVal l.
Proof.
  induction l; simpl; auto. now rewrite IHl.
Qed.

(** Reversing a list of values does not change its PIDs. *)
Lemma flat_union_rev : forall l : list Val,
  flat_union usedPIDsVal (List.rev l) = flat_union usedPIDsVal l.
Proof.
  induction l; simpl. 1: reflexivity.
  rewrite flat_union_app, IHl. simpl. set_solver.
Qed.

(** The PIDs of a list of values are the PIDs of its prefix and suffix. *)
Lemma flat_union_take_drop : forall n (l : list Val),
  flat_union usedPIDsVal (take n l) ∪ flat_union usedPIDsVal (drop n l) =
  flat_union usedPIDsVal l.
Proof.
  intros. rewrite <- flat_union_app, take_drop. reflexivity.
Qed.

(** Repeating a value does not introduce new PIDs. *)
Lemma flat_union_repeat : forall n (v : Val),
  flat_union usedPIDsVal (repeat v n) ⊆ usedPIDsVal v.
Proof.
  induction n; intros; simpl. 1: set_solver.
  specialize (IHn v). set_solver.
Qed.

(** Prepending a list of values to a Core Erlang list in reverse order does
    not introduce new PIDs. *)
Lemma flat_union_fold_cons : forall (items : list Val) tail,
  usedPIDsVal (fold_left (λ acc x, VCons x acc) items tail) ⊆
  flat_union usedPIDsVal items ∪ usedPIDsVal tail.
Proof.
  induction items; intros; simpl. 1: set_solver.
  specialize (IHitems (VCons a tail)). simpl in IHitems. set_solver.
Qed.

(** The PIDs of an element found by `find_key` occur in the list. *)
Lemma find_key_usedPIDs : forall items key n e,
  find_key key n items = Some e -> usedPIDsVal e ⊆ flat_union usedPIDsVal items.
Proof.
  induction items; intros; unfold find_key in *; simpl in *. 1: discriminate.
  destruct (match a with VTuple t => _ | _ => false end) eqn:E.
  - inv H. set_solver.
  - apply IHitems in H. set_solver.
Qed.

(** The simulated functions of the `lists` module do not introduce new
    PIDs. *)
Lemma eval_lists_bifs_usedPIDs :
  forall vl m f,
    usedPIDsRed (eval_lists_bifs m f vl) ⊆ flat_union usedPIDsVal vl.
Proof.
  intros. unfold eval_lists_bifs.
  case_match; try invSome; simpl; try empty_subseteq_tac.
  all: repeat case_match; try invSome; simpl; try empty_subseteq_tac.
  all: subst; try by (clear; set_solver).
  * apply mk_list_flat_union_usedPIDs in H6.
    destruct (1 <=? x)%Z; simpl; try set_solver.
    apply find_key_usedPIDs in H8. set_solver.
  * apply mk_list_flat_union_usedPIDs in H2.
    rewrite meta_to_cons_usedPIDs, flat_union_rev. set_solver.
  * apply mk_list_flat_union_usedPIDs in H3.
    pose proof flat_union_fold_cons l1 v0.
    set_solver.
Qed.

(** Dropping more elements of a list of values does not introduce new
    PIDs. *)
Lemma flat_union_drop_le : forall n m (l : list Val), n <= m ->
  flat_union usedPIDsVal (drop m l) ⊆ flat_union usedPIDsVal (drop n l).
Proof.
  intros. replace m with (n + (m - n)) by lia.
  rewrite <- (drop_drop l (m - n) n).
  pose proof (flat_union_take_drop (m - n) (drop n l)). set_solver.
Qed.

(** The tuple BIFs of `eval_tuple_bifs` do not introduce new PIDs. *)
Lemma eval_tuple_bifs_usedPIDs :
  forall vl m f,
    usedPIDsRed (eval_tuple_bifs m f vl) ⊆ flat_union usedPIDsVal vl.
Proof.
  intros. unfold eval_tuple_bifs.
  case_match; try invSome; simpl; try empty_subseteq_tac.
  all: repeat case_match; try invSome; simpl; try empty_subseteq_tac.
  all: subst; try by (clear; set_solver).
  { pose proof (flat_union_take_drop (Z.to_nat x - 1) l2).
    pose proof (flat_union_drop_le (Z.to_nat x - 1) (Z.to_nat x) l2 ltac:(lia)).
    clear H H6. rewrite flat_union_app. set_solver. }
  { pose proof (flat_union_take_drop (Z.to_nat x - 1) l2).
    rewrite flat_union_app. set_solver. }
  { pose proof flat_union_repeat (Z.to_nat x) v0. set_solver. }
Qed.

(** `split_binary` does not introduce new PIDs. *)
Lemma eval_split_binary_usedPIDs :
  forall vl m f,
    usedPIDsRed (eval_split_binary m f vl) ⊆ flat_union usedPIDsVal vl.
Proof.
  intros. unfold eval_split_binary.
  case_match; try invSome; simpl; try empty_subseteq_tac.
  all: repeat case_match; try invSome; simpl; try empty_subseteq_tac.
  all: subst; try by (clear; set_solver).
Qed.

(** The conversion BIFs of `eval_conversion` (e.g., `list_to_integer`) do
    not introduce new PIDs. *)
Lemma eval_conversion_usedPIDs :
  forall vl m f r eff,
    eval_conversion m f vl = (r, eff) ->
    usedPIDsRed r ⊆ flat_union usedPIDsVal vl.
Proof.
  unfold eval_conversion. intros.
  case_match; try invSome; simpl; try empty_subseteq_tac.
  all: repeat case_match; try invSome; simpl; try empty_subseteq_tac.
  all: subst; try by (clear; set_solver).
  rewrite string_to_vcons_usedPIDs; set_solver.
Qed.

(** The simulated BIFs do not introduce new PIDs. *)
Lemma eval_usedPIDs :
  forall vl m f r eff',
    eval m f vl = Some (r, eff') ->
    usedPIDsRed r ⊆ flat_union usedPIDsVal vl.
Proof.
  intros. unfold eval in H.
  pose proof eval_io_usedPIDs vl m f.
  pose proof eval_logical_usedPIDs vl m f.
  pose proof eval_equality_usedPIDs vl m f.
  pose proof eval_transform_list_usedPIDs vl m f.
  pose proof eval_list_tuple_usedPIDs vl m f.
  pose proof eval_convert_usedPIDs vl m f.
  pose proof eval_cmp_usedPIDs vl m f.
  pose proof eval_length_usedPIDs vl.
  pose proof eval_tuple_size_usedPIDs vl.
  pose proof eval_hd_tl_usedPIDs vl m f.
  pose proof eval_elem_tuple_usedPIDs vl m f.
  pose proof eval_check_usedPIDs vl m f.
  pose proof eval_concurrent_usedPIDs vl m f.
  pose proof eval_error_usedPIDs vl m f.
  pose proof eval_arith_usedPIDs vl m f.
  pose proof eval_funinfo_usedPIDs vl.
  pose proof eval_map_bifs_usedPIDs vl m f.
  pose proof eval_bin_size_usedPIDs vl m f.
  pose proof eval_bin_to_list_usedPIDs vl m f.
  pose proof eval_lists_bifs_usedPIDs vl m f.
  pose proof eval_tuple_bifs_usedPIDs vl m f.
  pose proof eval_split_binary_usedPIDs vl m f.
  pose proof eval_conversion_usedPIDs vl m f.
  case_match; try invSome; try assumption; try by auto.
  all: try case_match; try invSome; try assumption; try by auto.
  * by eapply H0; eassumption.
  * by eapply H0; eassumption.
  * by eapply H5; eassumption.
  * by eapply H5; eassumption.
  * by eapply H22; eassumption.
  * by eapply H22; eassumption.
  * by eapply H22; eassumption.
  * by eapply H22; eassumption.
  * by eapply H22; eassumption.
  * by eapply H22; eassumption.
  * by eapply H22; eassumption.
Qed.

(** The simulated primitive operations do not introduce new PIDs. *)
Lemma primop_eval_usedPIDs :
  forall vl f r eff',
    primop_eval f vl = Some (r, eff') ->
    usedPIDsRed r ⊆ flat_union usedPIDsVal vl.
Proof.
  intros. unfold primop_eval, eval_primop_error in H.
  repeat case_match; try invSome; cbn in *; try congruence; set_solver.
Qed.

(** `create_result` does not introduce new PIDs: the PIDs of the result
    occur in the arguments or in the frame identifier. *)
Lemma create_result_usedPIDs :
  forall ident vl r eff',
    create_result ident vl = Some (r, eff') ->
    usedPIDsRed r ⊆ flat_union usedPIDsVal vl ∪ usedPIDsFrameId ident.
Proof.
  intros. destruct ident; simpl in *; try invSome; simpl; try set_solver.
  * induction vl using list_length_ind; destruct vl; simpl; try set_solver.
    destruct vl; try set_solver.
    simpl. specialize (H vl ltac:(slia)).
    assert (forall l, flat_union (fun x => usedPIDsVal x.1 ∪ usedPIDsVal x.2) (Maps.map_insert v v0 l) ⊆ usedPIDsVal v ∪ usedPIDsVal v0 ∪ flat_union (fun x => usedPIDsVal x.1 ∪ usedPIDsVal x.2) l); try set_solver. {
      clear. induction l; simpl; try set_solver.
      destruct a. repeat break_match_goal; try set_solver.
    }
  * repeat break_match_hyp; try invSome; set_solver.
  * repeat break_match_hyp; try invSome; try set_solver.
    (* calls with non-atom module or function names: badarg *)
    all: try (cbn; rewrite meta_to_cons_usedPIDs; set_solver).
    etransitivity. 2: apply union_subseteq_l.
    eapply eval_usedPIDs; eassumption.
  * apply primop_eval_usedPIDs in H; try set_solver.
  * break_match_hyp; try invSome; try set_solver.
    break_match_hyp; try invSome; try set_solver.
    (* arity mismatch: badarity carries the arguments *)
    2: cbn; rewrite meta_to_cons_usedPIDs; set_solver.
    simpl. apply elem_of_subseteq. intros.
    apply (proj1 subst_usedPIDs e x) in H as [|]; try set_solver.
    destruct_hyps. apply list_subst_idsubst_inl in H.
    apply elem_of_app in H as [|].
    - apply elem_of_union_r, elem_of_union_r, elem_of_flat_union.
      apply list_elem_of_fmap in H. destruct_hyps. destruct x2, p.
      subst. simpl in *. apply elem_of_union in H0 as [|]; try set_solver.
      by apply elem_of_flat_union in H.
    - apply elem_of_union_l, elem_of_flat_union. eexists; by split.
Qed.
