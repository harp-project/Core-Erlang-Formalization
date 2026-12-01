(**
  This file contains general definitions and lemmas used by the concurrent
  semantics and its equivalence theory:
  - `flat_union`, the union of sets assigned to the elements of a list, and
    its properties;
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

(** Characterisation of the elements of a mapped list. This is stdpp's
    `list_elem_of_fmap` for `map` instead of `fmap`, with the equation
    flipped. *)
Corollary elem_of_map_iff :
  ∀ (A B : Type) (f : A → B) (l : list A) (y : B),
    y ∈ (map f l) ↔ (∃ x : A, f x = y ∧ x ∈ l).
Proof.
  intros. rewrite list_elem_of_In. split; intros.
  * apply in_map_iff in H. destruct_hyps. do 2 eexists. eassumption.
    by apply list_elem_of_In.
  * destruct_hyps. apply list_elem_of_In in H0.
    apply in_map_iff. set_solver.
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
