(**
  This file contains general definitions and lemmas used by the concurrent
  semantics and its equivalence theory:
  - `flat_union`, the union of sets assigned to the elements of a list, and
    its properties;
  - properties of `map`, lifted from the elements to the whole list;
  - `remove_subset`, removing an element from a list results in a sublist;
  - `union_set`, the union of a set of sets;
  - `symClos`, the symmetric interior of a relation;
  - `LabelStar`, the reflexive, transitive closure of a labelled relation,
    collecting the labels.
*)

From CoreErlang Require Export Basics Induction.
From stdpp Require Export gmap sets.
From stdpp Require Import fin_maps.

Import ListNotations.

(** * Unions of sets *)

(** `flat_union f l` is the union of the sets `f x` for the elements `x` of
    `l`. *)
Definition flat_union {A B} {H : EqDecision B} {H0 : Countable B}
  (f : A -> gset B) (l : list A) : gset B :=
    foldr (fun x acc => f x ∪ acc) ∅ l.

(** `flat_union` expressed with stdpp's `union_list`. *)
Lemma flat_union_map :
  forall {A B} {H : EqDecision B} {H0 : Countable B} (f : A -> gset B) l,
    flat_union f l = union_list (map f l).
Proof.
  induction l; simpl. reflexivity.
  * by rewrite IHl.
Qed.

(** Characterisation of the elements of `flat_union`. *)
Lemma elem_of_flat_union :
  forall {A B} {H : EqDecision B} {H0 : Countable B} (f : A -> gset B) l,
   forall x, x ∈ flat_union f l <->
     exists y, y ∈ l /\ x ∈ f y.
Proof.
  induction l; intros; simpl in *.
  * split; set_solver.
  * split; set_solver.
Qed.

(** Characterisation of the non-elements of `flat_union`. *)
Corollary not_elem_of_flat_union :
  forall {A B} {H : EqDecision B} {H0 : Countable B} (f : A -> gset B) l,
   forall x, x ∉ flat_union f l <->
     forall y, y ∈ l -> x ∉ f y.
Proof.
  intros. split; intros; intro.
  * apply H1. apply elem_of_flat_union. set_solver.
  * apply elem_of_flat_union in H2. destruct_hyps. set_solver.
Qed.

(** `flat_union` distributes over list concatenation. *)
Corollary flat_union_app :
  forall {A B} {H : EqDecision B} {H0 : Countable B}
         (f : A -> gset B) (l1 l2 : list A),
    flat_union f (l1 ++ l2) = flat_union f l1 ∪ flat_union f l2.
Proof.
  intros. rewrite flat_union_map, map_app.
  do 2 rewrite flat_union_map.
  by rewrite union_list_app_L.
Qed.

(** Removing an element from a list results in a sublist (as a set). *)
Theorem remove_subset :
  forall {A} eq_dec (l : list A) a,
    remove eq_dec a l ⊆ l.
Proof.
  intros.
  apply elem_of_subseteq. intros.
  apply list_elem_of_In in H.
  apply in_remove in H as [H _].
  by apply list_elem_of_In.
Qed.

(** `union_set s` is the union of the elements of the set of sets `s`. *)
Definition union_set {A C : Type} {H : Union C} {H0 : Elements C A} {H1 : Empty C} (s : A) : C :=
  union_list (elements s).

(** The elements of a set of PID sets, used to instantiate `union_set`. *)
#[global] Instance gsetPID_elem_of : Elements (gset PID) (gset (gset PID)).
Proof.
  unfold Elements.
  exact elements.
Defined.

(** * Mapping over lists

    The following lemmas lift a property of `map`ped elements to the whole
    list, given that some predicate `P` (typically, an induction hypothesis)
    holds for the elements. *)

(** Mapping a function which is the identity on the elements of the list. *)
Lemma map_id_Forall {A} (P : A -> Prop) (f : A -> A) l :
  Forall P l -> (forall x, P x -> f x = x) -> map f l = l.
Proof.
  intros Hl Hf. induction Hl as [|x l Hx _ IH]; simpl; [reflexivity|].
  by rewrite IH, Hf.
Qed.

(** Mapping a function which is the identity. *)
Corollary map_id_ext {A} (f : A -> A) l :
  (forall x, f x = x) -> map f l = l.
Proof.
  intros Hf. rewrite <- (map_id l) at 2. by apply map_ext.
Qed.

(** Two compositions which are equal on the elements of the list. *)
Lemma map_map_Forall {A B C D} (P : A -> Prop)
  (f1 : B -> D) (f2 : A -> B) (g1 : C -> D) (g2 : A -> C) l :
  Forall P l -> (forall x, P x -> f1 (f2 x) = g1 (g2 x)) ->
  map f1 (map f2 l) = map g1 (map g2 l).
Proof.
  intros Hl Hf. induction Hl as [|x l Hx _ IH]; simpl; [reflexivity|].
  by rewrite IH, Hf.
Qed.

(** An indexed property of two projections (`h` and `g`) of the elements is
    preserved and reflected by mapping `f`, if it is so for each element. *)
Lemma nth_map2_iff {A B C} (P : A -> Prop) (Q : B -> C -> Prop)
  (h : A -> B) (g : A -> C) (f : A -> A) d d' l :
  Forall P l -> (forall x, P x -> Q (h (f x)) (g (f x)) <-> Q (h x) (g x)) ->
  (forall i, i < length (map f l) ->
     Q (nth i (map h (map f l)) d) (nth i (map g (map f l)) d')) <->
  (forall i, i < length l -> Q (nth i (map h l) d) (nth i (map g l) d')).
Proof.
  intros Hl Hf. induction Hl as [|x l Hx _ IH]; simpl.
  * split; intros _ i Hi; lia.
  * apply Hf in Hx. split; intros Hs [|i] Hi.
    1,3: apply Hx, (Hs 0); lia.
    all: apply IH; [|lia]; intros j Hj; apply (Hs (S j)); lia.
Qed.

(** An indexed property of a projection (`g`) of the elements is preserved and
    reflected by mapping `f`, if it is so for each element. *)
Corollary nth_map_iff {A B} (P : A -> Prop) (Q : B -> Prop) (g : A -> B) (f : A -> A) d l :
  Forall P l -> (forall x, P x -> Q (g (f x)) <-> Q (g x)) ->
  (forall i, i < length (map f l) -> Q (nth i (map g (map f l)) d)) <->
  (forall i, i < length l -> Q (nth i (map g l) d)).
Proof.
  exact (nth_map2_iff P (fun _ => Q) g g f d d l).
Qed.

(** An indexed property of the elements is preserved and reflected by mapping
    `f`, if it is so for each element. *)
Corollary nth_iff {A} (P : A -> Prop) (Q : A -> Prop) (f : A -> A) d l :
  Forall P l -> (forall x, P x -> Q (f x) <-> Q x) ->
  (forall i, i < length (map f l) -> Q (nth i (map f l) d)) <->
  (forall i, i < length l -> Q (nth i l d)).
Proof.
  intros Hl Hf. pose proof (nth_map_iff P Q (fun x => x) f d l Hl Hf) as H.
  by rewrite !map_id in H.
Qed.

(** If two functions are equal on the elements whose set (`used`) satisfies
    `Q`, then they are equal on the lists whose `flat_union` satisfies `Q`. *)
Lemma map_ext_flat_union {A B C} {H : EqDecision C} {H0 : Countable C}
  (P : A -> Prop) (used : A -> gset C) (Q : C -> Prop) (f g : A -> B) l :
  Forall P l -> (forall p, p ∈ flat_union used l -> Q p) ->
  (forall x, P x -> (forall p, p ∈ used x -> Q p) -> f x = g x) ->
  map f l = map g l.
Proof.
  intros Hl HQ Hf. induction Hl as [|x l Hx _ IH]; simpl in *; [reflexivity|].
  rewrite IH, (Hf x Hx); set_solver.
Qed.

(** If mapping only adds elements to the sets (`used`) of the elements of a list
    when `Q` holds, then the same is true for their `flat_union`. *)
Lemma flat_union_map_or {A B C} {H : EqDecision C} {H0 : Countable C}
  (P : A -> Prop) (used : A -> gset C) (used' : B -> gset C) (f : A -> B) (Q : Prop) ι l :
  Forall P l -> (forall x, P x -> ι ∈ used' (f x) -> ι ∈ used x \/ Q) ->
  ι ∈ flat_union used' (map f l) -> ι ∈ flat_union used l \/ Q.
Proof.
  intros Hl Hf. induction Hl as [|x l Hx _ IH]; simpl; set_solver.
Qed.

(** If mapping does not change the sets (`used`) of the elements of a list, then
    it does not change their `flat_union`. *)
Lemma flat_union_map_Forall {A B C} {H : EqDecision C} {H0 : Countable C}
  (P : A -> Prop) (used : A -> gset C) (used' : B -> gset C) (f : A -> B) l :
  Forall P l -> (forall x, P x -> used' (f x) = used x) ->
  flat_union used' (map f l) = flat_union used l.
Proof.
  intros Hl Hf. induction Hl as [|x l Hx _ IH]; simpl; [reflexivity|].
  by rewrite IH, Hf.
Qed.

(** * Relations *)

(** The symmetric interior of a relation: `symClos R t1 t2` holds if both
    `R t1 t2` and `R t2 t1` hold. *)
Definition symClos {T : Type} (R : T -> T -> Prop) : T -> T -> Prop :=
  fun t1 t2 => R t1 t2 /\ R t2 t1.

(** `symClos R` is symmetric. *)
Theorem symClos_sym : forall {T} (R : T -> T -> Prop) A B,
  symClos R A B -> symClos R B A.
Proof.
  intros. unfold symClos in *.
  destruct H; now split.
Qed.

(** * Labelled transitive closure *)

(** `LabelStar r x ls y`: `y` is reachable from `x` by a sequence of `r`
    steps labelled with the elements of `ls`. *)
Inductive LabelStar {A B : Type} (r : A -> B -> A -> Prop) : A -> list B -> A -> Prop :=
| lsrefl x : LabelStar r x [] x
| lsstep x l ls y z : r x l y -> LabelStar r y ls z -> LabelStar r x (l::ls) z.
