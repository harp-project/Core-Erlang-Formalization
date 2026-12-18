(**
  This file includes auxiliary definitions to formalise Core Erlang's maps.

  http://erlang.org/pipermail/erlang-questions/2017-October/093981.html
  NOTE:
  Maps are not ordered in Erlang. However, when comparing two maps, first
  keys are compared in ascending order, then the values in key order.

  For simplicity, our representation is ordered, and currently there is no
  standard function (beside comparison) whose formalisation exploits this
  assumption.
*)

(**
  TODO: use stdpp's maps instead for representation!

*)

From CoreErlang Require Export Equalities.
From CoreErlang Require Import Scoping.
Import ListNotations.



(** Building Val maps based on the Val ordering Val_ltb
    This function inserts a key-value pair into the map. This operation
    does not overwrite existing keys.
*)
Fixpoint map_insert (k v : Val) (m : list (Val * Val))
  : (list (Val * Val)) :=
match m with
| [] => [(k,v)]
| (k',v')::ms => if Val_ltb k k' 
                 then ((k, v)::(k',v')::ms) 
                 else
                    if Val_eqb k k' 
                    then m
                    else (k', v')::(map_insert k v ms)
end.

Fixpoint map_put (k v : Val) (m : list (Val * Val))
  : (list (Val * Val)) :=
match m with
| [] => [(k,v)]
| (k',v')::ms => if Val_ltb k k' 
                 then ((k, v)::(k',v')::ms) 
                 else
                    if Val_eqb k k' 
                    then (k, v)::ms
                    else (k', v')::(map_put k v ms)
end.

Fixpoint map_get (k : Val) (m : list (Val * Val)) : option Val :=
match m with
| [] => None
| (k', v') :: ms =>
  if Val_ltb k' k
  then map_get k ms
  else
     if Val_eqb k k'
     then Some v'
     else None
end.

Goal map_get (VLit 1%Z) (map_insert (VLit 1%Z) VNil []) = Some VNil. Proof. reflexivity. Qed.
Goal map_get (VLit 2%Z) (map_insert (VLit 1%Z) VNil []) = None. Proof. reflexivity. Qed.
Goal map_get (VLit 2%Z) (map_insert (VLit 1%Z) VNil (map_insert (VLit 2%Z) (VLit 3%Z) [])) = Some (VLit 3%Z). Proof. reflexivity. Qed.

(** This function collapses a list of value pairs into a map *)
Fixpoint make_val_map (l: list (Val * Val)) : list (Val * Val) :=
match l with
| [] => []
| (k,v)::vs => map_insert k v (make_val_map vs)
end.

Goal make_val_map [(VLit 1%Z, VLit 1%Z);(VLit 1%Z, VLit 2%Z)] =
    [(VLit 1%Z, VLit 2%Z)].
Proof. simpl. reflexivity. Qed.

(**
  In this section, we define map flattening and deflattening (the inverse of
  flattening). For example:
                               flatten
  ~{1 => 2, 2 => 3, 3 => 4}~  =========> [1,2,2,3,3,4]
                              <=========
                              deflatten
*)
Section flattening.
  Context {A : Type}.

  (** This function flattens the map into a list by appending the elements in
      `key₁::value₁::key₂::value₂:: ...` order. *)
  Fixpoint flatten_list (l : list (A * A)) : list A :=
  match l with
  | [] => []
  | (x, y)::xs => x::y::(flatten_list xs)
  end.

  (** The flattened list has twice the length of the map *)
  Lemma length_flatten_list (l : list (A * A)) :
    length (flatten_list l) = length l * 2.
  Proof.
    induction l as [|[x y] l IHl].
    * simpl. auto.
    * simpl. lia.
  Qed.

  (** The inverse of flattening - works correctly only for lists of even length *)
  Fixpoint deflatten_list (l : list A) : list (A * A) :=
  match l with
  | [] => []
  | x::y::xs => (x, y)::deflatten_list xs
  | _ => []
  end.

  (** The length of the map created from a list is half the list's length. *)
  Lemma deflatten_length :
    forall (l : list A),
      length (deflatten_list l) = Nat.div2 (length l).
  Proof.
    induction l as [l IH] using list_length_ind; simpl; auto; destruct l; auto.
    destruct l; auto. simpl in *. rewrite IH. 2: lia. lia.
  Qed.

  (** Inverse properties of `flatten` and `deflatten`. *)
  Theorem flatten_deflatten : forall (l : list (A * A)),
    deflatten_list (flatten_list l) = l.
  Proof.
    induction l as [|[x y] l IHl]; simpl; auto.
    * now rewrite IHl.
  Qed.

  Theorem deflatten_flatten : forall n (l : list A),
    length l = 2 * n ->
    flatten_list (deflatten_list l) = l.
  Proof.
    induction n as [|n IHn]; simpl; intros l Hlen.
    * apply length_zero_iff_nil in Hlen. now subst.
    * replace (S (n + S (n + 0))) with (S (S (2 * n))) in Hlen by nia.
      destruct l. inversion Hlen. destruct l. inversion Hlen.
      simpl length in Hlen. simpl. rewrite IHn; [reflexivity|nia].
  Qed.

  (** List elements will respect the same properties after deflattening *)
  Lemma deflatten_keeps_prop (P : A -> Prop) :
    forall (l : list A),
      Forall P l ->
      Forall (fun x => P (fst x) /\ P (snd x)) (deflatten_list l).
  Proof.
    induction l as [l IH] using list_length_ind.
    intro HF.
    destruct l as [|x l]. 2: destruct l as [|y l].
    * constructor.
    * cbn. constructor.
    * cbn. apply Forall_cons_iff in HF as [Hx HF]. apply Forall_cons_iff in HF as [Hy HF].
      constructor; auto.
      apply IH; simpl; auto.
  Qed.

  (** The previous property expressed with pattern matching *)
  Corollary deflatten_keeps_prop_match (P : A -> Prop) :
    forall (l : list A),
      Forall P l ->
      Forall (fun '(x, y) => P x /\ P y) (deflatten_list l).
  Proof.
    intros l Hl.
    apply deflatten_keeps_prop in Hl.
    eapply Forall_impl. 2: eassumption.
    now intros [x y] Hxy.
  Qed.

  (** The previous property expressed with `PBoth` *)
  Lemma deflatten_PBoth :
    forall P (l : list A), Forall P l ->
      Forall (PBoth P) (deflatten_list l).
  Proof.
    induction l as [l IH] using list_length_ind; intros Hl.
    destruct l as [|x l]; auto. apply Forall_cons_iff in Hl as [Hx Hl].
    destruct l as [|y l]; auto. apply Forall_cons_iff in Hl as [Hy Hl].
    simpl. constructor. 2: apply IH; auto; slia.
    now constructor.
  Qed.

  (** Flattening lists also do not affect propositions that were satisfied by
      the list elements *)
  Lemma flatten_keeps_prop (P : A -> Prop) :
    forall (l : list (A * A)),
      Forall (fun '(x, y) => P x /\ P y) l ->
      Forall P (flatten_list l).
  Proof.
    induction l as [|[x y] l IHl]; intros Hl; simpl in *; auto.
    apply Forall_cons_iff in Hl as [[Hx Hy] Hl]. constructor; auto.
  Qed.

  (** Propositions with list pairs are also kept by deflattening *)
  Lemma deflatten_keeps_biprop_match :
    forall P (l1 : list A) (l2 : list A),
      list_biforall P l1 l2 ->
      list_biforall (fun '(x1, y1) '(x2, y2) => P x1 x2 /\ P y1 y2)  (deflatten_list l1) (deflatten_list l2).
  Proof.
    induction l1 as [l1 IH] using list_length_ind. intros l2 Hl.
    inv Hl. constructor.
    rename select (list_biforall _ _ _) into Hl.
    inv Hl. constructor. simpl.
    constructor.
    * now split.
    * apply IH. slia. assumption.
  Qed.

  (** Pairwise related maps have pairwise related flattenings *)
  Lemma biforall_flatten (P : A -> A -> Prop) (l l' : list (A * A)) :
    list_biforall (fun '(x, y) '(x', y') => P x x' /\ P y y') l l' ->
    list_biforall P (flatten_list l) (flatten_list l').
  Proof.
    intros Hl. induction Hl as [|[] [] ? ? [] ? IH]; simpl; by repeat constructor.
  Qed.
End flattening.

(** Mapping and deflattening can be swapped *)
Theorem deflatten_map :
  forall T1 T2 (f : T1 -> T2) l,
    map (fun '(x, y) => (f x, f y)) (deflatten_list l) =
    deflatten_list (map f l).
Proof.
  induction l as [l IH] using list_length_ind; simpl; auto.
  destruct l; simpl; auto.
  destruct l; simpl; auto.
  rewrite IH. reflexivity. slia.
Qed.

(** Mapping and deflattening can be swapped *)
Theorem deflatten_map_prod_map :
  forall T1 T2 (f : T1 -> T2) l,
    map (prod_map f f) (deflatten_list l) =
    deflatten_list (map f l).
Proof.
  induction l as [l IH] using list_length_ind; simpl; auto.
  destruct l; simpl; auto.
  destruct l; simpl; auto.
  rewrite IH. reflexivity. slia.
Qed.

(** Inserting a key-value pair into a map, all three respecting some proposition
    results in a map that still respects the proposition. *)
Lemma map_insert_prop :
  forall (P : Val * Val -> Prop) l k v,
    P (k, v) ->
    Forall P l ->
    Forall P (map_insert k v l).
Proof.
  induction l as [|[k' v'] l IHl]; intros k v HP HF.
  * constructor; auto.
  * simpl.
    destruct_foralls.
    break_match_goal. 2: break_match_goal.
    - constructor. 2: constructor. all: auto.
    - constructor; auto.
    - constructor; auto.
Qed.

(**
  Creating a value map from a list of key-value pairs that all respect a
  proposition results in a map that still respects the proposition.
*)
Lemma make_val_map_keeps_prop (P : Val * Val -> Prop) :
  forall l,
    Forall P l ->
    Forall P (make_val_map l).
Proof.
  induction l as [|[k v] l IHl]; intro Hl.
  * constructor.
  * cbn. apply Forall_cons_iff in Hl as [Hkv Hl].
    apply IHl in Hl. clear IHl.
    now apply map_insert_prop.
Qed.

(**
  Mapping and repeating are interchangeable.
*)
Theorem map_repeat {T Q : Type} :
  forall n (f : T -> Q) (x : T), map f (repeat x n) = repeat (f x) n.
Proof.
  induction n as [|n IHn]; intros; cbn; auto; now rewrite IHn.
Qed.

Lemma flatten_list_concat_map :
  forall {A B} (l : list (A * A)) (f : A -> list B),
    flat_map f (flatten_list l) =
    concat (flatten_list (map (prod_map f f) l)).
Proof.
  induction l as [|[x y] l IHl]; auto; intros f; simpl.
  do 2 f_equal.
  apply IHl.
Qed.

Lemma in_flatten_list :
  forall {A} (l : list (A * A)) x, In x (flatten_list l) ->
    exists y, In (x, y) l \/ In (y, x) l.
Proof.
  induction l as [|[k v] l IHl]; intros x Hin; simpl in Hin. destruct Hin.
  destruct Hin as [<- | [<- | Hin]].
  * exists v. left. by left.
  * exists k. right. by left.
  * apply IHl in Hin. firstorder.
Qed.

(** Putting a closed key-value pair into a closed map results in a closed
    map. *)
Lemma map_put_is_closed (v v0 : Val)
(l2 : list (Val * Val)) :
  VALCLOSED v -> VALCLOSED v0 ->
  (forall i : nat,
  i < Datatypes.length l2 -> VALCLOSED (nth i (map fst l2) VNil)) ->
  (forall i : nat,
  i < Datatypes.length l2 -> VALCLOSED (nth i (map snd l2) VNil))
  ->
VALCLOSED (VMap (map_put v v0 l2)).
Proof.
  intros Hv Hv0 Hfst Hsnd. induction l2 as [|[k' v'] l2 IHl2]; simpl.
  * constructor; simpl; destruct i; try lia; now intros.
  * simpl in *.
    break_match_goal. 2: break_match_goal.
    - constructor; intros i Hi.
      all: destruct i; [|destruct i]; simpl; try assumption.
      1: apply (Hfst 0); lia.
      1: apply (Hfst (S i)); simpl in Hi; lia.
      1: apply (Hsnd 0); lia.
      1: apply (Hsnd (S i)); simpl in Hi; lia.
    - constructor; intros i Hi.
      all: destruct i; simpl; try assumption.
      1: apply (Hfst (S i)); simpl in Hi; lia.
      1: apply (Hsnd (S i)); simpl in Hi; lia.
    - unshelve (epose proof (IHl2 _ _) as Hput).
      1: intros i Hi. apply (Hfst (S i)); simpl in Hi; lia.
      1: intros i Hi. apply (Hsnd (S i)); simpl in Hi; lia.
      inv Hput.
      rename select (forall i, _ -> VALCLOSED (nth i (map fst (map_put _ _ _)) _)) into Hputfst.
      rename select (forall i, _ -> VALCLOSED (nth i (map snd (map_put _ _ _)) _)) into Hputsnd.
      constructor; intros i Hi.
      all: destruct i; simpl; try assumption.
      1: apply (Hfst 0); lia.
      2: apply (Hsnd 0); lia.
      1: apply Hputfst; simpl in Hi; lia.
      1: apply Hputsnd; simpl in Hi; lia.
Qed.
