(**
  This file contains decidable and boolean equality definitions for the syntax
  of Core Erlang, together with the boolean less-than ordering of values (which
  simulates Erlang's term order). It also proves several theorems about these
  and their connection to definitional equality.
*)

From CoreErlang Require Export Induction Bitstrings.

From Stdlib Require Import Structures.OrderedTypeEx.
Import Structures.OrderedTypeEx.String_as_OT.

Import ListNotations.

(** Boolean equality for BinType, BinSign, BinEnd, and their basic properties. *)
Scheme Equality for BinType.
Scheme Equality for BinSign.
Scheme Equality for BinEnd.

Lemma BinType_eqb_refl :
  forall l, BinType_beq l l = true.
Proof.
  destruct l; now simpl.
Qed.

Lemma BinSign_eqb_refl :
  forall l, BinSign_beq l l = true.
Proof.
  destruct l; now simpl.
Qed.

Lemma BinEnd_eqb_refl :
  forall l, BinEnd_beq l l = true.
Proof.
  destruct l; now simpl.
Qed.

Lemma BinType_eqb_eq :
  forall l1 l2, BinType_beq l1 l2 = true <-> l1 = l2.
Proof.
  destruct l1, l2; split; intros Heq; inv Heq; reflexivity.
Qed.

Lemma BinSign_eqb_eq :
  forall l1 l2, BinSign_beq l1 l2 = true <-> l1 = l2.
Proof.
  destruct l1, l2; split; intros Heq; inv Heq; reflexivity.
Qed.

Lemma BinEnd_eqb_eq :
  forall l1 l2, BinEnd_beq l1 l2 = true <-> l1 = l2.
Proof.
  destruct l1, l2; split; intros Heq; inv Heq; reflexivity.
Qed.

Lemma BinType_eqb_sym :
  forall l1 l2, BinType_beq l1 l2 = BinType_beq l2 l1.
Proof.
  destruct l1, l2; simpl; auto.
Qed.

Lemma BinSign_eqb_sym :
  forall l1 l2, BinSign_beq l1 l2 = BinSign_beq l2 l1.
Proof.
  destruct l1, l2; simpl; auto.
Qed.

Lemma BinEnd_eqb_sym :
  forall l1 l2, BinEnd_beq l1 l2 = BinEnd_beq l2 l1.
Proof.
  destruct l1, l2; simpl; auto.
Qed.


(** Decidable and boolean equality for products and Segments, and
    corresponding theorems. For the decidable equality of products, stdpp's
    `prod_eq_dec` is used. *)
Section Basic_Eq_Dec.
  Context {A B : Type}.

  Hypothesis A_eq_dec : forall a1 a2 : A, {a1 = a2} + {a1 <> a2}.
  Hypothesis B_eq_dec : forall b1 b2 : B, {b1 = b2} + {b1 <> b2}.

  (** Boolean equality of pairs, based on the boolean equalities of the
      components. *)
  Definition prod_eqb (eqx : A -> A -> bool) (eqy : B -> B -> bool) (p1 p2 : A * B) :=
  match p1, p2 with
  | (x, y), (x', y') => andb (eqx x x') (eqy y y')
  end.

  Theorem prod_eqb_refl eqx eqy p :
    (forall p1, eqx p1 p1 = true) ->
    (forall p2, eqy p2 p2 = true) ->
    prod_eqb eqx eqy p p = true.
  Proof.
    intros Hx Hy. destruct p as [x y]. simpl.
    by rewrite Hx, Hy.
  Qed.

  Theorem prod_eqb_eq :
    forall p1 p2 eqx eqy,
    (forall e1 e2, eqx e1 e2 = true <-> e1 = e2) ->
    (forall e1 e2, eqy e1 e2 = true <-> e1 = e2) ->
    prod_eqb eqx eqy p1 p2 = true
  <->
    p1 = p2.
  Proof.
    intros p1 p2 eqx eqy Heqx Heqy. split.
    * destruct p1 as [x y], p2 as [x' y']. intros Heq.
      simpl in Heq. apply andb_prop in Heq as [Hx Hy].
      apply Heqx in Hx. apply Heqy in Hy. by subst.
    * intros ->. apply prod_eqb_refl.
      - intros x. by apply Heqx.
      - intros y. by apply Heqy.
  Qed.

  (** Boolean equality of segments, based on the boolean equalities of the
      value and size components. *)
  Definition Segment_eqb (eqA : A -> A -> bool) (eqB : B -> B -> bool)
    (segs1 segs2 : Segment A B) : bool :=
  match segs1, segs2 with
  | Build_Segment val1 size1 unit1 type1 sign1 endian1,
    Build_Segment val2 size2 unit2 type2 sign2 endian2 =>
    eqA val1 val2 && eqB size1 size2 && Nat.eqb unit1 unit2 &&
    BinType_beq type1 type2 && BinSign_beq sign1 sign2 && BinEnd_beq endian1 endian2
  end.

  Proposition Segment_eq_dec : forall s1 s2 : Segment A B, {s1 = s2} + {s1 <> s2}.
  Proof.
    repeat decide equality.
  Defined.

  Theorem Segment_eqb_refl s eqx eqy:
    (forall p1, eqx p1 p1 = true) ->
    (forall p2, eqy p2 p2 = true) ->
    Segment_eqb eqx eqy s s = true.
  Proof.
    intros Hx Hy. destruct s; simpl; rewrite Hx, Hy.
    rewrite Nat.eqb_refl, BinSign_eqb_refl, BinType_eqb_refl, BinEnd_eqb_refl.
    reflexivity.
  Qed.

  Theorem Segment_eqb_eq :
    forall (s1 s2 : Segment A B) eqx eqy,
    (forall e1 e2, eqx e1 e2 = true <-> e1 = e2) ->
    (forall e1 e2, eqy e1 e2 = true <-> e1 = e2) ->
    Segment_eqb eqx eqy s1 s2 = true
  <->
    s1 = s2.
  Proof.
    intros s1 s2 eqx eqy Heqx Heqy. split.
    * destruct s1 as [v1 sz1 u1 t1 sg1 en1], s2 as [v2 sz2 u2 t2 sg2 en2]. intros Heq.
      simpl in Heq. destruct_bools. eqb_to_eq.
      rewrite Heqx, Heqy, BinType_eqb_eq, BinSign_eqb_eq, BinEnd_eqb_eq in *.
      by subst.
    * intros ->. apply Segment_eqb_refl.
      - intros x. by apply Heqx.
      - intros y. by apply Heqy.
  Qed.

End Basic_Eq_Dec.

(** Boolean equality for lists, and corresponding theorems *)
Section list_eqb.

  Context {A : Type}.
  Fixpoint list_eqb (eq : A -> A -> bool) (l1 l2 : list A) : bool :=
  match l1, l2 with
  | [], [] => true
  | x::xs, y::ys => eq x y && list_eqb eq xs ys
  | _, _ => false
  end.

  (** Reflexivity of `list_eqb`, if `f` is reflexive on the elements of the
      list (used in mutual inductions, where only a `Forall` hypothesis is
      available). *)
  Proposition list_eqb_refl_Forall {f : A -> A -> bool} (l : list A) :
    Forall (fun a => f a a = true) l -> list_eqb f l l = true.
  Proof.
    induction 1 as [|x l Hx HF IH]; simpl; auto.
    by rewrite Hx, IH.
  Qed.

  Proposition list_eqb_refl {f : A -> A -> bool} (l : list A) :
    (forall a, f a a = true)
  ->
    list_eqb f l l = true.
  Proof.
    intros Hrefl. now apply list_eqb_refl_Forall, Forall_true.
  Qed.

  (** `list_eqb` implies equality, if `f` implies equality for the elements
      of the first list. *)
  Lemma list_eqb_eq_Forall (f : A -> A -> bool) (l1 l2 : list A) :
    Forall (fun a => forall b, f a b = true -> a = b) l1 ->
    list_eqb f l1 l2 = true -> l1 = l2.
  Proof.
    intros HF. revert l2.
    induction HF as [|x l Hx HF IH]; intros [|y l'] Heq; simpl in *; try congruence.
    apply andb_prop in Heq as [Hxy Hl]. f_equal; auto.
  Qed.

  Theorem list_eqb_eq :
    forall (l1 l2 : list A) eqf,
    (forall e1 e2, eqf e1 e2 = true <-> e1 = e2) ->
    list_eqb eqf l1 l2 = true
  <->
    l1 = l2.
  Proof.
    intros l1 l2 eqf Heqf. split.
    * apply list_eqb_eq_Forall, Forall_true. intros a b. apply Heqf.
    * intros ->. apply list_eqb_refl. intros a. by apply Heqf.
  Qed.

End list_eqb.

(** Decidable and boolean equality for the syntax of Core Erlang. *)
Section Equalities.

  (* NOTE: do not use this (too hard to use in proofs): *)
  (* Scheme Equality for Lit. *)

  (** Boolean equality for literals, and its basic properties. *)
  Definition Lit_beq (l1 l2 : Lit) : bool :=
    match l1, l2 with
    | Integer i1, Integer i2 => Z.eqb i1 i2
    | Atom a1, Atom a2 =>
      match string_dec a1 a2 with
      | left _ => true
      | right _ => false
      end
    | _, _ => false
    end.

  Lemma Lit_eqb_refl :
    forall l, Lit_beq l l = true.
  Proof.
    destruct l; simpl.
    * destruct string_dec; auto.
    * lia.
  Qed.

  Lemma Lit_eqb_eq :
    forall l1 l2, Lit_beq l1 l2 = true <-> l1 = l2.
  Proof.
    intros l1 l2. split.
    * destruct l1, l2; simpl; intros Heq; try congruence.
      - destruct string_dec; congruence.
      - apply Z.eqb_eq in Heq. now subst.
    * intros ->. apply Lit_eqb_refl.
  Qed.

  Lemma Lit_eqb_sym :
    forall l1 l2, Lit_beq l1 l2 = Lit_beq l2 l1.
  Proof.
    destruct l1, l2; simpl; auto.
    * do 2 destruct string_dec; auto. subst. congruence.
    * now rewrite Z.eqb_sym.
  Qed.

  (** Decidable literal equality *)
  Theorem Lit_eq_dec (l1 l2 : Lit) : {l1 = l2} + {l1 <> l2}.
  Proof.
    set string_dec.
    set Z.eq_dec.
    decide equality.
    apply r.
  Defined.


  (** The equality of function signatures *)
  Definition funid_eqb (v1 v2 : FunId) : bool :=
  match v1, v2 with
  | (fid1, num1), (fid2, num2) => Nat.eqb fid1 fid2 && Nat.eqb num1 num2
  end.

  (** Extended equality between functions or variables *)
  Definition var_funid_eqb (v1 v2 : Var + FunId) : bool :=
  match v1, v2 with
  | inl s1, inl s2 => Nat.eqb s1 s2
  | inr f1, inr f2 => funid_eqb f1 f2
  | _, _ => false
  end.


  (** Decidability of the expression/value/non-value/pattern equality *)
  Proposition Exp_eq_dec (e1 e2 : Exp) :
    {e1 = e2} + {e1 <> e2}
  with Val_eq_dec (e1 e2 : Val):
    {e1 = e2} + {e1 <> e2}
  with NVal_eq_dec (e1 e2 : NonVal):
    {e1 = e2} + {e1 <> e2}
  with Pat_eq_dec (p1 p2 : Pat) :
    {p1 = p2} + {p1 <> p2}.
  Proof.
    {
      decide equality.
    }
    {
      set (list_eq_dec Val_eq_dec).
      set (Nat.eq_dec).
      set (Lit_eq_dec).
      set (list_eq_dec (@prod_eq_dec _ Val_eq_dec _ Val_eq_dec)).
      decide equality.
      * decide equality.
      * apply (list_eq_dec (@prod_eq_dec _ (@prod_eq_dec _ Nat.eq_dec _ Nat.eq_dec) _ Exp_eq_dec)).
      * apply bvn_eq_dec.
    }
    {
      set (list_eq_dec Exp_eq_dec).
      set (string_dec).
      set (Nat.eq_dec).
      set (Lit_eq_dec).
      set (list_eq_dec (@prod_eq_dec _ Exp_eq_dec _ Exp_eq_dec)).
      decide equality.
      * apply (list_eq_dec (@prod_eq_dec _ (@prod_eq_dec _ (list_eq_dec Pat_eq_dec) _ Exp_eq_dec) _ Exp_eq_dec)).
      * apply (list_eq_dec (@prod_eq_dec _ Nat.eq_dec _ Exp_eq_dec)).
      * repeat decide equality.
    }
    {
      set (Lit_eq_dec).
      set (list_eq_dec Pat_eq_dec).
      set (list_eq_dec (@prod_eq_dec _ Pat_eq_dec _ Pat_eq_dec)).
      decide equality.
      apply (list_eq_dec (Segment_eq_dec Pat_eq_dec Val_eq_dec)).
    }
  Defined.

  (** Boolean equality for values. Note that this equality is weakened!
      All PIDs are considered equal, and closures are compared based on
      their reference number. *)
  Fixpoint Val_eqb (e1 e2 : Val) : bool :=
  match e1, e2 with
  | VNil, VNil => true
  | VLit l, VLit l' => Lit_beq l l'
  (* NOTE: This is deliberate: value equality (and the ordering `Val_ltb`)
     does not depend on the concrete PIDs, so it is invariant under PID
     renaming (see `Concurrent/PIDRenaming.v`). As a consequence, unlike in
     Erlang, `=:=` and `==` hold for any two PIDs, and map keys that differ
     only in PIDs are merged. *)
  | VPid p, VPid p' => true
  | VCons hd tl, VCons hd' tl' => Val_eqb hd hd' && Val_eqb tl tl'
  | VTuple l, VTuple l' => (fix blist l l' := match l, l' with
                                             | [], [] => true
                                             | x::xs, x'::xs' => andb (Val_eqb x x') (blist xs xs')
                                             | _, _ => false
                                             end) l l'
  | VMap l, VMap l' => (fix blist l l' := match l, l' with
                                                   | [], [] => true
                                                   | (x,y)::xs, (x',y')::xs' => andb (Val_eqb x x') (andb (Val_eqb y y') (blist xs xs'))
                                                   | _, _ => false
                                                   end) l l'
  | VVar v, VVar v' => Nat.eqb v v'
  | VFunId v, VFunId v' => funid_eqb v v'
  (* Note this line: closures are considered as equal, if their id is equal *)
  | VClos ext id vc e, VClos ext' id' vc' e' => Nat.eqb id id'
  (* | VClos ext id vc e, VClos ext' id' vc' e' => false  (*<- NOTE: not safe!*) *)
  | VBitstring b1, VBitstring b2 => bvn_eqb b1 b2
  | _, _ => false
  end.

  (** Less-than for strings (lexicographic, based on `String_as_OT.cmp`). *)
  Definition string_ltb (s1 s2 : string) : bool :=
  match cmp s1 s2 with
  | Lt => true
  | _ => false
  end.

  (** Less-than for literals: integers are ordered numerically, atoms
      lexicographically, and every integer is less than every atom. *)
  Definition Lit_ltb (l1 l2 : Lit) : bool :=
  match l1, l2 with
  | Integer x, Integer x' => Z.ltb x x'
  | Atom s, Atom s' => string_ltb s s'
  | Integer x, Atom s => true
  | _, _ => false
  end.

  (** Lexicographic less-than of lists, based on a less-than (`less`) and an
      equality (`eq`) function on the elements. *)
  Section bool_list_ltb.
    Variable A : Type.
    Hypothesis less : A -> A -> bool.
    Hypothesis eq : A -> A -> bool.

    (** Lexicographic less-than: a proper prefix is less than the list. *)
    Fixpoint list_less (a b : list A) : bool :=
    match a, b with
    | [], [] => false
    | x::xs, [] => false
    | [], y::ys => true
    | x::xs, y::ys => if eq x y then list_less xs ys else less x y
    end.

  End bool_list_ltb.

    (** Less-than for values. In Erlang, all values can be compared; this
        function simulates Erlang's term order:
        number < atom < fun < pid < tuple < map < nil < list < bitstring
        (references and ports are not modelled). Similarly to `Val_eqb`,
        closures are compared based on their reference number, and PIDs are
        not ordered. *)
    Fixpoint Val_ltb (k v : Val) : bool :=
    match k, v with
    | VLit l, VLit l' => Lit_ltb l l'
    | VLit _, _ => true
    (* Note: comparison of closures should be based on something, otherwise
             the equivalence definitions would not work as intended for maps:
      if `clos1 = clos2` (while their `id`-s are not equal), then
      `map_insert clos1 (map_insert clos2 []) <> map_insert clos2 (map_insert clos1 [])`
      However, this has to hold for the compatibility property of maps *)
    | VClos _ id _ _, VClos _ id' _ _=> Nat.ltb id id'
    (*| VClos _ id _ _, VClos _ id' _ _=> false (* NOT: not safe comparison! *)*)
    | VClos _ _ _ _, VTuple _ => true
    | VClos _ _ _ _, VPid _ => true
    | VClos _ _ _ _, VMap _ => true
    | VClos _ _ _ _, VNil => true
    | VClos _ _ _ _, VCons _ _ => true
    | VClos _ _ _ _, VBitstring _ => true
    (* NOTE: PIDs are not ordered, see the note in `Val_eqb`. *)
    | VPid p, VPid p' => false
    | VPid _, VTuple _ => true
    | VPid _, VMap _ => true
    | VPid _, VNil => true
    | VPid _, VCons _ _ => true
    | VPid _, VBitstring _ => true
    | VTuple l, VTuple l' => orb (Nat.ltb (length l) (length l')) 
                                (andb (Nat.eqb (length l) (length l')) (list_less Val Val_ltb Val_eqb l l'))
    | VTuple _, VNil => true
    | VTuple _, VMap _ => true
    | VTuple l, VCons _ _ => true
    | VTuple _, VBitstring _ => true
    (** For maps, the comparison is a bit complicated. First, the keys are
        compared, only then the values (if all keys were equal). *)
    | VMap l, VMap l' => orb (Nat.ltb (length l) (length l')) (andb (Nat.eqb (length l) (length l'))
                        (orb ((fix list_less (l l' : list (Val * Val)) :=
                            match l, l' with
                            | [], [] => false
                            | (x,y)::xs, [] => false
                            | [], (x',y')::ys => true
                            | (x,y)::xs, (x',y')::ys => 
                                    if Val_eqb x x' then list_less xs ys else Val_ltb x x'
                            end) l l')
                            (andb 
                            (list_eqb Val_eqb (map fst l) (map fst l'))

                            ((fix list_less (l l' : list (Val * Val)) :=
                            match l, l' with
                            | [], [] => false
                            | (x,y)::xs, [] => false
                            | [], (x',y')::ys => true
                            | (x,y)::xs, (x',y')::ys => 
                                    if Val_eqb y y' then list_less xs ys else Val_ltb y y'
                            end) l l'))))
    | VMap _, VNil => true
    | VMap _, VCons _ _ => true
    | VMap _, VBitstring _ => true
    | VNil, VCons _ _ => true
    | VNil, VBitstring _ => true
    | VCons hd tl, VCons hd' tl' => if Val_eqb hd hd' then Val_ltb tl tl' else Val_ltb hd hd'
    | VCons _ _, VBitstring _ => true
    (** Lexicographic comparison, see [bvn_ltb] - using MSB first *)
    | VBitstring b1, VBitstring b2 => bvn_ltb b1 b2
    | _, _ => false
    end.

End Equalities.

(** Notations for the boolean equality and less-than of values. *)
Notation "v1 =ᵥ v2" := (Val_eqb v1 v2) (at level 69, no associativity).
Notation "v1 <ᵥ v2" := (Val_ltb v1 v2) (at level 69, no associativity).

#[global]
Hint Unfold PBoth : core.


(** The following theorems are about the basic properties of value
    equality and ordering. Since these relations do not correspond to
    their syntactical counterparts, the proofs are complex: all of the
    steps that Rocq could handle in Prop need to be done for bool. *)
(** Reflexivity of value equality. *)
Lemma Val_eqb_refl :
  forall v, v =ᵥ v = true.
Proof.
  induction v using Val_ind_weakened with
    (Q := Forall (fun v => v =ᵥ v = true))
    (R := Forall (PBoth (fun v => v =ᵥ v = true))); simpl; auto.
  * now rewrite Lit_eqb_refl.
  * now rewrite IHv1, IHv2.
  * induction IHv as [|v l Hv HF IH]; auto. now rewrite Hv, IH.
  * induction IHv as [|[v1 v2] l [Hv1 Hv2] HF IH]; auto. simpl in *.
    now rewrite Hv1, Hv2, IH.
  * now rewrite Nat.eqb_refl.
  * destruct n as [n a]; simpl; now do 2 rewrite Nat.eqb_refl.
  * now rewrite Nat.eqb_refl.
  * apply bvn_eqb_refl.
Qed.

(** Symmetry of value equality. *)
Lemma Val_eqb_sym :
  forall v1 v2, v1 =ᵥ v2 = v2 =ᵥ v1.
Proof.
  valinduction; try destruct v2; simpl; auto.
  * now rewrite Lit_eqb_sym.
  * now rewrite IHv1_1, IHv1_2.
  * revert l0. induction IHv1 as [|v l Hv HF IH]; intros [|v' l']; simpl in *; try congruence.
  * revert l0. induction IHv1 as [|[v1 v2] l [Hv1 Hv2] HF IH]; intros [|[v1' v2'] l'];
      simpl in *; auto.
    by rewrite Hv1, Hv2, IH.
  * now rewrite Nat.eqb_sym.
  * destruct n as [n a], n0 as [n' a']; simpl.
    now rewrite (Nat.eqb_sym n), (Nat.eqb_sym a).
  * now rewrite Nat.eqb_sym.
  * apply bvn_eqb_sym.
Qed.

(** Transitivity of value equality. *)
Lemma Val_eqb_trans :
  forall v1 v2 v3,
  v1 =ᵥ v2 = true -> v2 =ᵥ v3 = true ->
  v1 =ᵥ v3 = true.
Proof.
  valinduction; try intros v2 v3 H12 H23; simpl; auto.
  all: try destruct v3, v2; simpl in *; try congruence; auto.
  * apply Lit_eqb_eq. apply Lit_eqb_eq in H12, H23. now subst.
  * apply Bool.andb_true_iff in H12 as [H12_1 H12_2], H23 as [H23_1 H23_2].
    now rewrite (IHv1_1 _ _ H12_1 H23_1), (IHv1_2 _ _ H12_2 H23_2).
  * revert l1 l0 H12 H23.
    induction IHv1 as [|v l Hv HF IH]; intros [|v' l'] [|v'' l''] H12 H23; simpl in *;
      try congruence.
    apply andb_prop in H12 as [Hvv' Hll'], H23 as [Hv'v'' Hl'l''].
    now rewrite (Hv _ _ Hvv' Hv'v''), (IH _ _ Hll' Hl'l'').
  * revert l1 l0 H12 H23.
    induction IHv1 as [|[v1 v2] l [Hv1 Hv2] HF IH];
      intros [|[v1' v2'] l'] [|[v1'' v2''] l''] H12 H23; simpl in *; try congruence.
    apply andb_prop in H12 as [Hv1v1' H12], H23 as [Hv1'v1'' H23].
    apply andb_prop in H12 as [Hv2v2' Hll'], H23 as [Hv2'v2'' Hl'l''].
    now rewrite (Hv1 _ _ Hv1v1' Hv1'v1''), (Hv2 _ _ Hv2v2' Hv2'v2''), (IH _ _ Hll' Hl'l'').
  * eqb_to_eq. subst. apply Nat.eqb_refl.
  * destruct n as [n a], n1 as [n1 a1], n0 as [n0 a0]; simpl in *.
    destruct_bools. eqb_to_eq. subst. now rewrite !Nat.eqb_refl.
  * eqb_to_eq. subst. apply Nat.eqb_refl.
  * apply bvn_eqb_eq in H12, H23. subst. apply bvn_eqb_refl.
Qed.

(** Non-equality and equality combined results in non-equality. *)
Lemma Val_eqb_neqb :
  forall v1 v2 v3,
    v1 =ᵥ v2 = false -> v2 =ᵥ v3 = true ->
    v1 =ᵥ v3 = false.
Proof.
  valinduction; try intros v2 v3 H12 H23; try destruct v2, v3; simpl in *; try congruence; auto.
  * apply Lit_eqb_eq in H23. now subst.
  * apply Bool.andb_true_iff in H23 as [H23_1 H23_2].
    apply Bool.andb_false_iff in H12 as [H12 | H12].
    - now rewrite (IHv1_1 _ _ H12 H23_1).
    - rewrite (IHv1_2 _ _ H12 H23_2). apply Bool.andb_false_r.
  * revert l0 l1 H12 H23.
    induction IHv1 as [|v l Hv HF IH]; intros [|v' l'] [|v'' l''] H12 H23; simpl in *;
      try congruence.
    apply andb_prop in H23 as [Hv'v'' Hl'l''].
    apply Bool.andb_false_iff in H12 as [Hvv' | Hll'].
    - now rewrite (Hv _ _ Hvv' Hv'v'').
    - rewrite (IH _ _ Hll' Hl'l''). apply Bool.andb_false_r.
  * revert l0 l1 H12 H23.
    induction IHv1 as [|[v1 v2] l [Hv1 Hv2] HF IH];
      intros [|[v1' v2'] l'] [|[v1'' v2''] l''] H12 H23; simpl in *; try congruence.
    apply andb_prop in H23 as [Hv1'v1'' H23]. apply andb_prop in H23 as [Hv2'v2'' Hl'l''].
    apply Bool.andb_false_iff in H12 as [Hv1v1' | H12].
    2: apply Bool.andb_false_iff in H12 as [Hv2v2' | Hll'].
    - now rewrite (Hv1 _ _ Hv1v1' Hv1'v1'').
    - rewrite (Hv2 _ _ Hv2v2' Hv2'v2''). apply Bool.andb_false_r.
    - rewrite (IH _ _ Hll' Hl'l''). apply Bool.andb_false_intro2, Bool.andb_false_r.
  * apply Nat.eqb_eq in H23. now subst.
  * destruct n as [n a], n0 as [n0 a0], n1 as [n1 a1]. simpl in *.
    apply andb_prop in H23 as [Hn Ha]. apply Nat.eqb_eq in Hn, Ha. now subst.
  * apply Nat.eqb_eq in H23. now subst.
  * apply bvn_eqb_eq in H23. now subst.
Qed.

(** Equality and non-equality combined results in non-equality. *)
Corollary Val_eqb_neqb_l :
  forall v1 v2 v3,
    v1 =ᵥ v2 = true -> v2 =ᵥ v3 = false ->
    v1 =ᵥ v3 = false.
Proof.
  intros v1 v2 v3 H12 H23.
  rewrite Val_eqb_sym in H12. rewrite Val_eqb_sym in H23. rewrite Val_eqb_sym.
  exact (Val_eqb_neqb _ _ _ H23 H12).
Qed.

(** The following lemmas describe value equality and less-than of tuples and
    maps through `list_eqb` and `list_less` on their elements (and on the
    keys and values of maps), instead of the anonymous fixpoints of
    `Val_eqb` and `Val_ltb`. They are used to prove the properties of
    less-than below. *)
Local Lemma Val_eqb_tuple l l' : VTuple l =ᵥ VTuple l' = list_eqb Val_eqb l l'.
Proof.
  revert l'. induction l as [|x l IH]; intros [|x' l']; simpl; try reflexivity.
  f_equal. apply IH.
Qed.

Local Lemma Val_eqb_map l l' :
  VMap l =ᵥ VMap l' =
  (list_eqb Val_eqb (map fst l) (map fst l') && list_eqb Val_eqb (map snd l) (map snd l'))%bool.
Proof.
  revert l'. induction l as [|[x y] l IH]; intros [|[x' y'] l']; simpl; try reflexivity.
  specialize (IH l'). simpl in IH. rewrite IH.
  destruct (x =ᵥ x'), (y =ᵥ y'); simpl; try reflexivity.
  now rewrite Bool.andb_false_r.
Qed.

Local Lemma Val_ltb_map l l' :
  VMap l <ᵥ VMap l' =
  ((length l <? length l') || ((length l =? length l') &&
    (list_less Val Val_ltb Val_eqb (map fst l) (map fst l') ||
     (list_eqb Val_eqb (map fst l) (map fst l') &&
      list_less Val Val_ltb Val_eqb (map snd l) (map snd l')))))%bool.
Proof.
  simpl. do 4 f_equal.
  * revert l'. induction l as [|[x y] l IH]; intros [|[x' y'] l']; simpl; try reflexivity.
    now rewrite IH.
  * f_equal. revert l'. induction l as [|[x y] l IH]; intros [|[x' y'] l']; simpl; try reflexivity.
    now rewrite IH.
Qed.

(** Lists that are equal elementwise have the same length. *)
Lemma list_eqb_length {A} (f : A -> A -> bool) l l' :
  list_eqb f l l' = true -> length l = length l'.
Proof.
  revert l'. induction l as [|x l IH]; intros [|x' l'] Heq; simpl in *; try congruence.
  apply andb_prop in Heq as [_ Heq]. f_equal. now apply IH.
Qed.

(** Transitivity of elementwise value equality of lists. *)
Lemma list_eqb_Val_trans l l' l'' :
  list_eqb Val_eqb l l' = true -> list_eqb Val_eqb l' l'' = true ->
  list_eqb Val_eqb l l'' = true.
Proof.
  revert l' l''.
  induction l as [|x l IH]; intros [|x' l'] [|x'' l''] H1 H2; simpl in *; try congruence.
  apply andb_prop in H1 as [Hx1 Hl1]. apply andb_prop in H2 as [Hx2 Hl2].
  rewrite (Val_eqb_trans _ _ _ Hx1 Hx2). simpl. now apply IH with l'.
Qed.

(** The lexicographic less-than of lists respects elementwise equality, if
    the elements of the first list do. *)
Lemma list_less_eqb_ltb_trans l l' l'' :
  Forall (fun v1 => forall v2 v3, v1 =ᵥ v2 = true -> v2 <ᵥ v3 = true -> v1 <ᵥ v3 = true) l ->
  list_eqb Val_eqb l l' = true -> list_less Val Val_ltb Val_eqb l' l'' = true ->
  list_less Val Val_ltb Val_eqb l l'' = true.
Proof.
  intros HF. revert l' l''.
  induction HF as [|x l Hx HF IH]; intros [|x' l'] [|x'' l''] Heq Hless; simpl in *; try congruence.
  apply andb_prop in Heq as [Hxx' Hll'].
  destruct (x' =ᵥ x'') eqn:Hx'x''.
  * rewrite (Val_eqb_trans _ _ _ Hxx' Hx'x''). now apply IH with l'.
  * rewrite (Val_eqb_neqb_l _ _ _ Hxx' Hx'x''). now apply Hx with x'.
Qed.

Lemma list_less_ltb_eqb_trans l l' l'' :
  Forall (fun v1 => forall v2 v3, v1 <ᵥ v2 = true -> v2 =ᵥ v3 = true -> v1 <ᵥ v3 = true) l ->
  list_less Val Val_ltb Val_eqb l l' = true -> list_eqb Val_eqb l' l'' = true ->
  list_less Val Val_ltb Val_eqb l l'' = true.
Proof.
  intros HF. revert l' l''.
  induction HF as [|x l Hx HF IH]; intros [|x' l'] [|x'' l''] Hless Heq; simpl in *; try congruence.
  apply andb_prop in Heq as [Hx'x'' Hl'l''].
  destruct (x =ᵥ x') eqn:Hxx'.
  * rewrite (Val_eqb_trans _ _ _ Hxx' Hx'x''). now apply IH with l'.
  * rewrite (Val_eqb_neqb _ _ _ Hxx' Hx'x''). now apply Hx with x'.
Qed.

(** A list is not less than an elementwise equal list. *)
Lemma list_less_eqb_false l l' :
  list_eqb Val_eqb l l' = true -> list_less Val Val_ltb Val_eqb l' l = true -> False.
Proof.
  revert l'. induction l as [|x l IH]; intros [|x' l'] Heq Hless; simpl in *; try congruence.
  apply andb_prop in Heq as [Hxx' Hll']. rewrite Val_eqb_sym, Hxx' in Hless.
  now apply IH with l'.
Qed.

(** Transitivity and asymmetry of the comparison of tuples and maps: first
    the lengths are compared, then (for equal lengths) the contents. *)
Local Lemma lex_length_trans (n1 n2 n3 : nat) (b12 b23 b13 : bool) :
  ((n1 <? n2) || (n1 =? n2) && b12)%bool = true ->
  ((n2 <? n3) || (n2 =? n3) && b23)%bool = true ->
  (b12 = true -> b23 = true -> b13 = true) ->
  ((n1 <? n3) || (n1 =? n3) && b13)%bool = true.
Proof.
  intros H12 H23 Hb.
  destruct (Nat.ltb_spec n1 n2), (Nat.eqb_spec n1 n2), (Nat.ltb_spec n2 n3),
           (Nat.eqb_spec n2 n3), (Nat.ltb_spec n1 n3), (Nat.eqb_spec n1 n3);
    simpl in *; try lia; auto.
Qed.

Local Lemma lex_length_asym (n1 n2 : nat) (b12 b21 : bool) :
  ((n1 <? n2) || (n1 =? n2) && b12)%bool = true ->
  ((n2 <? n1) || (n2 =? n1) && b21)%bool = true ->
  (b12 = true -> b21 = true -> False) -> False.
Proof.
  intros H12 H21 Hb.
  destruct (Nat.ltb_spec n1 n2), (Nat.eqb_spec n1 n2), (Nat.ltb_spec n2 n1),
           (Nat.eqb_spec n2 n1);
    simpl in *; try lia; auto.
Qed.

(** Less-than is irreflexive for literals *)
Lemma Lit_ltb_irrefl :
  forall l, Lit_ltb l l = false.
Proof.
  destruct l; simpl.
  * unfold string_ltb.
    destruct (cmp s s) eqn:Hcmp; auto.
    apply String_as_OT.cmp_lt in Hcmp.
    apply String_as_OT.lt_not_eq in Hcmp.
    unfold String_as_OT.eq in Hcmp. congruence.
  * lia.
Qed.

(** Less-than is irreflexive for values *)
Lemma Val_ltb_irrefl :
  forall v, v <ᵥ v = false.
Proof.
  valinduction; auto; simpl.
  * now apply Lit_ltb_irrefl.
  * now rewrite Val_eqb_refl.
  * rewrite Nat.eqb_refl, Nat.ltb_irrefl. simpl.
    induction l as [|v l IHl]; simpl; auto.
    rewrite Val_eqb_refl. apply IHl. now inv IHv.
  * rewrite Nat.eqb_refl, Nat.ltb_irrefl. simpl.
    apply Bool.orb_false_iff. split.
    {
      induction IHv as [|[v1 v2] l Hv HF IH]; auto.
      now rewrite Val_eqb_refl, IH.
    }
    {
      apply Bool.andb_false_iff. right.
      induction IHv as [|[v1 v2] l Hv HF IH]; auto.
      now rewrite Val_eqb_refl, IH.
    }
  * now rewrite Nat.ltb_irrefl.
  * apply bvn_ltb_irrefl.
Qed.

(** Transitivity of equality and less-than for values *)
Lemma Val_eqb_ltb_trans :
  forall v1 v2 v3,
    v1 =ᵥ v2 = true -> v2 <ᵥ v3 = true -> v1 <ᵥ v3 = true.
Proof.
  valinduction; try intros v2 v3 H12 H23; try destruct v2, v3; simpl in *; try congruence; auto.
  * apply Lit_eqb_eq in H12. now subst.
  * apply andb_prop in H12 as [H12_1 H12_2].
    destruct (v2_1 =ᵥ v3_1) eqn:Heq23.
    - rewrite (Val_eqb_trans _ _ _ H12_1 Heq23). now apply IHv1_2 with v2_2.
    - rewrite (Val_eqb_neqb_l _ _ _ H12_1 Heq23). now apply IHv1_1 with v2_1.
  * change (VTuple l =ᵥ VTuple l0 = true) in H12. rewrite Val_eqb_tuple in H12.
    pose proof (list_eqb_length _ _ _ H12) as Hlen. rewrite Hlen.
    apply orb_true_iff in H23 as [Hlt | Hle].
    - apply orb_true_iff. now left.
    - apply orb_true_iff. right.
      apply andb_prop in Hle as [Hlen01 Hless]. rewrite Hlen01. simpl.
      now apply list_less_eqb_ltb_trans with l0.
  * change (VMap l =ᵥ VMap l0 = true) in H12. change (VMap l0 <ᵥ VMap l1 = true) in H23.
    change (VMap l <ᵥ VMap l1 = true).
    rewrite Val_eqb_map in H12. rewrite Val_ltb_map in H23 |- *.
    apply andb_prop in H12 as [Hfst Hsnd].
    pose proof (list_eqb_length _ _ _ Hfst) as Hlen. rewrite !length_map in Hlen. rewrite Hlen.
    apply orb_true_iff in H23 as [Hlt | Hle].
    - apply orb_true_iff. now left.
    - apply orb_true_iff. right.
      apply andb_prop in Hle as [Hlen01 Hless]. rewrite Hlen01. simpl.
      apply orb_true_iff in Hless as [Hkeys | Hvals].
      + apply orb_true_iff. left.
        apply list_less_eqb_ltb_trans with (map fst l0); [|assumption..].
        now apply PBoth_left.
      + apply andb_prop in Hvals as [Hkeq Hvless].
        apply orb_true_iff. right. apply andb_true_intro. split.
        ** now apply list_eqb_Val_trans with (map fst l0).
        ** apply list_less_eqb_ltb_trans with (map snd l0); [|assumption..].
           now apply PBoth_right.
  * apply Nat.eqb_eq in H12. now subst.
  * apply bvn_eqb_eq in H12. now subst.
Qed.


(** Transitivity of less-than and equality for values *)
Lemma Val_ltb_eqb_trans :
  forall v1 v2 v3,
    v1 <ᵥ v2 = true -> v2 =ᵥ v3 = true -> v1 <ᵥ v3 = true.
Proof.
  valinduction; try intros v2 v3 H12 H23; try destruct v2, v3; simpl in *; try congruence; auto.
  * apply Lit_eqb_eq in H23. now subst.
  * apply andb_prop in H23 as [H23_1 H23_2].
    destruct (v1_1 =ᵥ v2_1) eqn:Heq12.
    - rewrite (Val_eqb_trans _ _ _ Heq12 H23_1). now apply IHv1_2 with v2_2.
    - rewrite (Val_eqb_neqb _ _ _ Heq12 H23_1). now apply IHv1_1 with v2_1.
  * change (VTuple l0 =ᵥ VTuple l1 = true) in H23. rewrite Val_eqb_tuple in H23.
    pose proof (list_eqb_length _ _ _ H23) as Hlen. rewrite <- Hlen.
    apply orb_true_iff in H12 as [Hlt | Hle].
    - apply orb_true_iff. now left.
    - apply orb_true_iff. right.
      apply andb_prop in Hle as [Hlen01 Hless]. rewrite Hlen01. simpl.
      now apply list_less_ltb_eqb_trans with l0.
  * change (VMap l <ᵥ VMap l0 = true) in H12. change (VMap l0 =ᵥ VMap l1 = true) in H23.
    change (VMap l <ᵥ VMap l1 = true).
    rewrite Val_ltb_map in H12 |- *. rewrite Val_eqb_map in H23.
    apply andb_prop in H23 as [Hfst Hsnd].
    pose proof (list_eqb_length _ _ _ Hfst) as Hlen. rewrite !length_map in Hlen. rewrite <- Hlen.
    apply orb_true_iff in H12 as [Hlt | Hle].
    - apply orb_true_iff. now left.
    - apply orb_true_iff. right.
      apply andb_prop in Hle as [Hlen01 Hless]. rewrite Hlen01. simpl.
      apply orb_true_iff in Hless as [Hkeys | Hvals].
      + apply orb_true_iff. left.
        apply list_less_ltb_eqb_trans with (map fst l0); [|assumption..].
        now apply PBoth_left.
      + apply andb_prop in Hvals as [Hkeq Hvless].
        apply orb_true_iff. right. apply andb_true_intro. split.
        ** now apply list_eqb_Val_trans with (map fst l0).
        ** apply list_less_ltb_eqb_trans with (map snd l0); [|assumption..].
           now apply PBoth_right.
  * apply Nat.eqb_eq in H23. now subst.
  * apply bvn_eqb_eq in H23. now subst.
Qed.

(** The lexicographic less-than of lists is asymmetric, if it is
    asymmetric for the elements of the first list. *)
Lemma list_less_asym l l' :
  Forall (fun v1 => forall v2, v1 <ᵥ v2 = true -> v2 <ᵥ v1 = true -> False) l ->
  list_less Val Val_ltb Val_eqb l l' = true -> list_less Val Val_ltb Val_eqb l' l = true ->
  False.
Proof.
  intros HF. revert l'.
  induction HF as [|x l Hx HF IH]; intros [|x' l'] H12 H21; simpl in *; try congruence.
  rewrite Val_eqb_sym in H21.
  destruct (x =ᵥ x') eqn:Hxx'.
  * now apply IH with l'.
  * now apply Hx with x'.
Qed.

(** Less-than is asymmetric. *)
Lemma Val_ltb_asym :
  forall v1 v2, v1 <ᵥ v2 = true -> v2 <ᵥ v1 = true -> False.
Proof.
  valinduction; try intros v2 H12 H21; try destruct v2; simpl in *; try congruence; auto.
  * destruct l as [s|z], l0 as [s'|z']; simpl in *.
    - unfold string_ltb in H12, H21.
      rewrite String_as_OT.cmp_antisym in H12.
      destruct String_as_OT.cmp; simpl in *; congruence.
    - congruence.
    - congruence.
    - lia.
  * destruct (v1_1 =ᵥ v2_1) eqn:Heq.
    - rewrite Val_eqb_sym, Heq in H21. now apply IHv1_2 with v2_2.
    - rewrite Val_eqb_sym, Heq in H21. now apply IHv1_1 with v2_1.
  * apply (lex_length_asym _ _ _ _ H12 H21). intros Hl12 Hl21.
    now apply (list_less_asym l l0).
  * change (VMap l <ᵥ VMap l0 = true) in H12. change (VMap l0 <ᵥ VMap l = true) in H21.
    rewrite Val_ltb_map in H12, H21.
    apply (lex_length_asym _ _ _ _ H12 H21). intros Hm12 Hm21.
    apply orb_true_iff in Hm12 as [Hk12 | Hv12], Hm21 as [Hk21 | Hv21].
    - apply (list_less_asym (map fst l) (map fst l0)); [|assumption..].
      now apply PBoth_left.
    - apply andb_prop in Hv21 as [Hkeq21 _].
      now apply (list_less_eqb_false (map fst l0) (map fst l)).
    - apply andb_prop in Hv12 as [Hkeq12 _].
      now apply (list_less_eqb_false (map fst l) (map fst l0)).
    - apply andb_prop in Hv12 as [_ Hvl12], Hv21 as [_ Hvl21].
      apply (list_less_asym (map snd l) (map snd l0)); [|assumption..].
      now apply PBoth_right.
  * apply Nat.ltb_lt in H12, H21. lia.
  * apply bvn_ltb_asym in H12. congruence.
Qed.

(** Value equality means that less-than cannot be satisfied. *)
Corollary Val_eqb_ltb :
  forall v1 v2, v1 =ᵥ v2 = true -> v1 <ᵥ v2 = false.
Proof.
  intros v1 v2 Heq. apply Bool.not_true_is_false. intros Hlt.
  rewrite Val_eqb_sym in Heq.
  pose proof (Val_eqb_ltb_trans _ _ _ Heq Hlt) as Hirrefl.
  rewrite Val_ltb_irrefl in Hirrefl. congruence.
Qed.

(** If one value is less than another, they are not equal. *)
Corollary Val_ltb_eqb :
  forall v1 v2, v1 <ᵥ v2 = true -> v1 =ᵥ v2 = false.
Proof.
  intros v1 v2 Hlt. apply Bool.not_true_is_false. intros Heq.
  rewrite (Val_eqb_ltb _ _ Heq) in Hlt. congruence.
Qed.

(** The lexicographic less-than of lists is transitive, if less-than is
    transitive for the elements of the first list. *)
Lemma list_less_trans l l' l'' :
  Forall (fun v1 => forall v2 v3, v1 <ᵥ v2 = true -> v2 <ᵥ v3 = true -> v1 <ᵥ v3 = true) l ->
  list_less Val Val_ltb Val_eqb l l' = true -> list_less Val Val_ltb Val_eqb l' l'' = true ->
  list_less Val Val_ltb Val_eqb l l'' = true.
Proof.
  intros HF. revert l' l''.
  induction HF as [|x l Hx HF IH]; intros [|x' l'] [|x'' l''] H12 H23; simpl in *; try congruence.
  destruct (x =ᵥ x') eqn:Hxx', (x' =ᵥ x'') eqn:Hx'x''.
  * rewrite (Val_eqb_trans _ _ _ Hxx' Hx'x''). now apply IH with l'.
  * rewrite (Val_eqb_neqb_l _ _ _ Hxx' Hx'x''). now apply Val_eqb_ltb_trans with x'.
  * rewrite (Val_eqb_neqb _ _ _ Hxx' Hx'x''). now apply Val_ltb_eqb_trans with x'.
  * destruct (x =ᵥ x'') eqn:Hxx''.
    - exfalso. rewrite Val_eqb_sym in Hxx''.
      apply (Val_ltb_asym x' x''); [assumption|].
      now apply Val_eqb_ltb_trans with x.
    - now apply Hx with x'.
Qed.

(** Transitivity for less-than for values. *)
Lemma Val_ltb_trans :
  forall v1 v2 v3,
  v1 <ᵥ v2 = true -> v2 <ᵥ v3 = true ->
  v1 <ᵥ v3 = true.
Proof.
  valinduction; try intros v2 v3 H12 H23; try destruct v2, v3; simpl in *; try congruence; auto.
  * destruct l as [s1|z1], l0 as [s2|z2], l1 as [s3|z3]; simpl in *; try congruence.
    - unfold string_ltb in *.
      destruct (cmp s1 s2) eqn:Hc12, (cmp s2 s3) eqn:Hc23; try congruence.
      apply OrderedTypeEx.String_as_OT.compare_helper_lt in Hc12, Hc23.
      pose proof (OrderedTypeEx.String_as_OT.lt_trans _ _ _ Hc12 Hc23) as Hlt13.
      apply OrderedTypeEx.String_as_OT.cmp_lt in Hlt13. now rewrite Hlt13.
    - lia.
  * destruct (v1_1 =ᵥ v2_1) eqn:Heq12, (v2_1 =ᵥ v3_1) eqn:Heq23.
    - rewrite (Val_eqb_trans _ _ _ Heq12 Heq23). now apply IHv1_2 with v2_2.
    - rewrite (Val_eqb_neqb_l _ _ _ Heq12 Heq23). now apply Val_eqb_ltb_trans with v2_1.
    - rewrite (Val_eqb_neqb _ _ _ Heq12 Heq23). now apply Val_ltb_eqb_trans with v2_1.
    - destruct (v1_1 =ᵥ v3_1) eqn:Heq13.
      + exfalso. rewrite Val_eqb_sym in Heq13.
        apply (Val_ltb_asym v2_1 v3_1); [assumption|].
        now apply Val_eqb_ltb_trans with v1_1.
      + now apply IHv1_1 with v2_1.
  * eapply lex_length_trans; [exact H12 | exact H23 |]. intros Hl12 Hl23.
    now apply (list_less_trans l l0).
  * change (VMap l <ᵥ VMap l0 = true) in H12. change (VMap l0 <ᵥ VMap l1 = true) in H23.
    change (VMap l <ᵥ VMap l1 = true).
    rewrite Val_ltb_map in H12, H23 |- *.
    eapply lex_length_trans; [exact H12 | exact H23 |]. intros Hm12 Hm23.
    apply orb_true_iff in Hm12 as [Hk12 | Hv12], Hm23 as [Hk23 | Hv23]; apply orb_true_iff.
    - left. apply (list_less_trans (map fst l) (map fst l0)); [|assumption..].
      now apply PBoth_left.
    - left. apply andb_prop in Hv23 as [Hkeq23 _].
      apply (list_less_ltb_eqb_trans (map fst l) (map fst l0)); [|assumption..].
      apply Forall_forall. intros x _. exact (Val_ltb_eqb_trans x).
    - left. apply andb_prop in Hv12 as [Hkeq12 _].
      apply (list_less_eqb_ltb_trans (map fst l) (map fst l0)); [|assumption..].
      apply Forall_forall. intros x _. exact (Val_eqb_ltb_trans x).
    - right. apply andb_prop in Hv12 as [Hkeq12 Hvl12], Hv23 as [Hkeq23 Hvl23].
      apply andb_true_intro. split.
      + now apply list_eqb_Val_trans with (map fst l0).
      + apply (list_less_trans (map snd l) (map snd l0)); [|assumption..].
        now apply PBoth_right.
  * apply Nat.ltb_lt in H12, H23. apply Nat.ltb_lt. lia.
  * eapply bvn_ltb_trans; eassumption.
Qed.

(** If two values are equal, and the second is greater than or equal to a
    third, then the first is also greater than or equal to the third. *)
Lemma Val_eqb_geb_trans :
  forall v1 v2 v3,
    v1 =ᵥ v2 = true -> v2 <ᵥ v3 = false ->
    v1 <ᵥ v3 = false.
Proof.
  intros v1 v2 v3 H12 H23.
  destruct (v1 <ᵥ v3) eqn:H13.
  * rewrite Val_eqb_sym in H12.
    pose proof (Val_eqb_ltb_trans _ _ _ H12 H13) as H23'. congruence.
  * reflexivity.
Qed.

(** If a value is greater than or equal to a second one, which is equal to a
    third, then the first is also greater than or equal to the third. *)
Lemma Val_geb_eqb_trans :
  forall v1 v2 v3,
    v1 <ᵥ v2 = false -> v2 =ᵥ v3 = true ->
    v1 <ᵥ v3 = false.
Proof.
  intros v1 v2 v3 H12 H23.
  destruct (v1 <ᵥ v3) eqn:H13.
  * rewrite Val_eqb_sym in H23.
    pose proof (Val_ltb_eqb_trans _ _ _ H13 H23) as H12'. congruence.
  * reflexivity.
Qed.

(** For literals, value equality coincides with syntactic equality. *)
Lemma VLit_val_eq: forall v l, v =ᵥ VLit l = true -> v = VLit l.
Proof.
  intros v l Heq. destruct v; simpl in Heq; try congruence.
  apply Lit_eqb_eq in Heq. now rewrite Heq.
Qed.

(** If a value is not equal to a literal, it is syntactically different. *)
Lemma VLit_val_neq: forall v l, v =ᵥ VLit l = false -> v <> VLit l.
Proof.
  intros v l Hneq Heq.
  rewrite Heq, Val_eqb_refl in Hneq. discriminate.
Qed.

(** Value equality is compatible with itself: replacing both arguments with
    equal values does not change the result. *)
Lemma Val_eqb_congr x x' y y' :
  x =ᵥ x' = true -> y =ᵥ y' = true ->
  x =ᵥ y = (x' =ᵥ y').
Proof.
  intros Hxx' Hyy'. rewrite Val_eqb_sym in Hxx'. symmetry.
  destruct (x =ᵥ y) eqn:Hxy.
  * exact (Val_eqb_trans _ _ _ (Val_eqb_trans _ _ _ Hxx' Hxy) Hyy').
  * exact (Val_eqb_neqb _ _ _ (Val_eqb_neqb_l _ _ _ Hxx' Hxy) Hyy').
Qed.

(** Value ordering is compatible with value equality: replacing both
    arguments with equal values does not change the result. *)
Lemma Val_ltb_congr x x' y y' :
  x =ᵥ x' = true -> y =ᵥ y' = true ->
  x <ᵥ y = (x' <ᵥ y').
Proof.
  intros Hxx' Hyy'. rewrite Val_eqb_sym in Hxx'. symmetry.
  destruct (x <ᵥ y) eqn:Hxy.
  * exact (Val_ltb_eqb_trans _ _ _ (Val_eqb_ltb_trans _ _ _ Hxx' Hxy) Hyy').
  * exact (Val_geb_eqb_trans _ _ _ (Val_eqb_geb_trans _ _ _ Hxx' Hxy) Hyy').
Qed.
