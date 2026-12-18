(**
  This file contains the formal definition of pattern matching in Core Erlang.
*)

From CoreErlang Require Import ScopingLemmas Equalities Maps.
Import ListNotations.

(**
  Segment matching is based on:
  https://www.erlang.org/doc/system/expressions.html#bit-syntax-expressions

  In the segment: Value:Size/TypeSpecifierList
  
  - ``When used in a bit string matching, Value must be a variable, or an integer, float, or string.'' -> we suppose that strings are desugared by the compiler
  - ``When used in a bit string matching, Size must be a guard expression that evaluates to an integer. All variables in the guard expression must be already bound.''
*)

(** Decodes the bits of an integer segment according to its signedness and
    endianness (`NativeEndian` is treated as big-endian). It depends on
    the segment specifiers of the syntax, thus it is not in `Bitstrings.v`. *)
Definition decode_int (w : N) (sign : BinSign) (endi : BinEnd) (bits : bv w) : Z :=
  let raw :=
    match endi with
    | LittleEndian => Z_to_bv w (little_bv_to_Z w bits)
    | BigEndian | NativeEndian => bits
    end
  in
  match sign with
  | Signed   => bv_signed raw
  | Unsigned => bv_unsigned raw
  end.

(** The result of pattern matching: either a successful match (with the
    bindings), a failed match, or `NotSupported`, when matching would need a
    feature that is not formalised (e.g., floats or UTF segments of binaries).
    The latter is different from a failed match: the semantics gets stuck
    instead of trying the next clause. *)
Inductive Match A :=
| Matches (v : A)
| NotMatches
| NotSupported.

Arguments Matches {A} v.
Arguments NotMatches {A}.
Arguments NotSupported {A}.

(** Inverts an equality between two `Match` results built from constructors:
    it either solves the goal (different constructors), or substitutes the
    results (`Matches`). *)
Ltac invMatch :=
match goal with
| [ H : Matches _ = Matches _ |- _] => inv H
| [ H : Matches _ = NotMatches |- _] => inv H
| [ H : Matches _ = NotSupported |- _] => inv H
| [ H : NotMatches = Matches _ |- _] => inv H
| [ H : NotMatches = NotMatches |- _] => inv H
| [ H : NotMatches = NotSupported |- _] => inv H
| [ H : NotSupported = Matches _ |- _] => inv H
| [ H : NotSupported = NotMatches |- _] => inv H
| [ H : NotSupported = NotSupported |- _] => inv H
end.

(** Sequences a [Match] result into a function producing another [Match],
    short-circuiting on [NotMatches]/[NotSupported]. *)
Definition bind_match {A B} (r : Match A) (f : A -> Match B) : Match B :=
  match r with
  | Matches a    => f a
  | NotMatches   => NotMatches
  | NotSupported => NotSupported
  end.

(** Combines two independent [Match] results: [NotSupported] dominates
    (if either side is unsupported, the combination is too), then
    [NotMatches] dominates over [Matches]. *)
Definition match_and {A B C} (f : A -> B -> C) (r1 : Match A) (r2 : Match B) : Match C :=
  match r1, r2 with
  | Matches a, Matches b => Matches (f a b)
  | NotSupported, _ | _, NotSupported => NotSupported
  | _, _ => NotMatches
  end.

(** `Match` is a functor: `fmap` transforms the bindings of a successful
    match. *)
#[global] Instance FMap_Match : FMap Match :=
{  fmap {A B} (f : A -> B) m :=
     match m with
     | Matches x => Matches (f x)
     | NotMatches => NotMatches
     | NotSupported => NotSupported
     end;
}.

(** Mapping a function over the bindings commutes with combining binding
    lists with `match_and`. *)
Lemma map_match_and_app : forall {A B} (f : A -> B) r1 r2,
  fmap (map f) (match_and (fun l1 l2 => l1 ++ l2) r1 r2) =
  match_and (fun l1 l2 => l1 ++ l2) (fmap (map f) r1) (fmap (map f) r2).
Proof.
  intros. destruct r1, r2; simpl; try reflexivity. now rewrite map_app.
Qed.

(** `fmap` distributes into the continuation of `bind_match`. *)
Lemma map_match_bind_id : forall {A B C} (m : Match A) (g : A -> Match B) (f : B -> C),
  fmap f (bind_match m g) = bind_match m (fun x => fmap f (g x)).
Proof.
  intros. destruct m; reflexivity.
Qed.

(** Decodes the bits of a segment into a value based on its type: integer
    segments are decoded as integers, binary and bitstring segments as
    bitstrings (for binaries, the size has to be a multiple of the unit).
    Float and UTF segments are not supported. *)
Definition decode_bits (bits : bvn) (type : BinType) (unit : N)
                                    (sign : BinSign) (endi : BinEnd) : Match Val :=
match type with
| IntType => Matches (VLit (decode_int (bvn_n bits) sign endi (bvn_val bits)))
| FloatType => NotSupported (* TODO - when floats are implemented *)
| BitstringType => Matches (VBitstring bits)
| BinaryType => if (N.modulo (bvn_n bits) unit =? 0)%N
                then Matches (VBitstring bits)
                else NotMatches
| Utf8Type => NotSupported (* TODO *)
| Utf16Type => NotSupported (* TODO *)
| Utf32Type => NotSupported (* TODO *)
end.

(** This function decides whether a value matches a pattern, and gives back
    the result bindings.
    NOTE: PIDs are not patterns.
 *)
Fixpoint match_pattern (p : Pat) (e : Val) {struct p} : Match (list Val) :=
match p with
| PVar => Matches [e]
| PNil => match e with
          | VNil => Matches []
          | _    => NotMatches
          end
| PLit l0 => match e with
              | VLit l => if Lit_beq l l0 then Matches [] else NotMatches
              | _      => NotMatches
              end
| PCons p1 p2 =>
  match e with
  | VCons v1 v2 =>
    match_and (fun l1 l2 => l1 ++ l2) (match_pattern p1 v1) (match_pattern p2 v2)
  | _           => NotMatches
  end
| PTuple pl => match e with
              | VTuple vl =>
                 (fix match_and_bind_elements pl vl :=
                        match pl with
                        | [] => 
                            match vl with
                            | [] => Matches []
                            | _  => NotMatches
                            end
                        | p::ps =>
                            match vl with
                            | v::vs =>
                                match_and (fun vl1 vl2 => vl1 ++ vl2)
                                          (match_pattern p v)
                                          (match_and_bind_elements ps vs)
                            | _ => NotMatches
                            end
                        end) pl vl
              | _ => NotMatches
              end
| PMap pl => match e with
              | VMap vl =>
                 (fix match_and_bind_elements pl vl :=
                          match pl with
                          | [] =>
                              match vl with
                              | []  => Matches []
                              | _   => NotMatches
                              end
                          | (p1,p2)::ps =>
                              match vl with
                              | (v1,v2)::vs =>
                                  match_and (fun vl12 vl2 => vl12 ++ vl2)
                                            (match_and (fun vl1 vl1' => vl1 ++ vl1')
                                                       (match_pattern p1 v1) (match_pattern p2 v2))
                                            (match_and_bind_elements ps vs)
                              | _ => NotMatches
                              end
                          end) pl vl
              | _  => NotMatches
              end
| PBin segs =>
  match e with
  | VBitstring bits => 
     (fix match_segs (l : list (Segment Pat Val)) (bits : bvn) {struct l} : Match (list Val) :=
      match l with
      | [] => if N.eqb (bvn_n bits) 0
              then Matches []
              else NotMatches
      | Build_Segment pv (VLit sz) u ty sg endi :: segs =>
        if null segs && Lit_beq sz (Atom "all"%string)
        then bind_match (decode_bits bits ty (N.of_nat u) sg endi) (match_pattern pv)
        else match sz with
        | Integer n =>
          let total := (Z.to_N n * N.of_nat u)%N in
          if (n <? 0)%Z || (bvn_n bits <? total)%N then NotMatches
          else
            let '(front, rest) := bvn_split total bits in
            match_and (fun pats restpats => pats ++ restpats)
                      (bind_match (decode_bits front ty (N.of_nat u) sg endi) (match_pattern pv))
                      (match_segs segs rest)
         | _ => NotMatches
         end
      | _ => NotMatches
      end) segs bits
  | _ => NotMatches
  end
end.

(** The following two goals show that the inline loops of tuple and map
    patterns in `match_pattern` are equivalent to formulations based on
    `foldr` and `zip_with` (with an additional length check). *)
Goal
  forall pl vl,
  (fix match_and_bind_elements pl vl :=
                        match pl with
                        | [] => 
                            match vl with
                            | [] => Matches []
                            | _  => NotMatches
                            end
                        | p::ps =>
                            match vl with
                            | v::vs =>
                                match_and (fun vl1 vl2 => vl1 ++ vl2)
                                          (match_pattern p v)
                                          (match_and_bind_elements ps vs)
                            | _ => NotMatches
                            end
                        end) pl vl = let res := foldr (match_and app) (Matches []) (zip_with match_pattern pl vl)
                in match res with
                   | Matches _ => if length pl =? length vl then res else NotMatches
                   | r => r
                   end.
Proof.
  induction pl as [|p pl IHpl]; destruct vl as [|v vl]; simpl; try reflexivity.
  rewrite IHpl.
  simpl. unfold match_and. simpl.
  repeat case_match; simpl; try reflexivity; try congruence.
Qed.

Goal forall pl vl,
     let res := foldr (match_and app) (Matches []) (zip_with (fun '(p1, p2) '(v1, v2) =>
                                                                 match_and app (match_pattern p1 v1)
                                                                   (match_pattern p2 v2)) pl vl)
                in match res with
                   | Matches _ => if length pl =? length vl then res else NotMatches
                   | r => r
                   end = (fix match_and_bind_elements pl vl :=
                          match pl with
                          | [] =>
                              match vl with
                              | []  => Matches []
                              | _   => NotMatches
                              end
                          | (p1,p2)::ps =>
                              match vl with
                              | (v1,v2)::vs =>
                                  match_and (fun vl12 vl2 => vl12 ++ vl2)
                                            (match_and (fun vl1 vl1' => vl1 ++ vl1')
                                                       (match_pattern p1 v1) (match_pattern p2 v2))
                                            (match_and_bind_elements ps vs)
                              | _ => NotMatches
                              end
                          end) pl vl.
Proof.
  induction pl as [|[p1 p2] pl IHpl]; destruct vl as [|[v1 v2] vl]; simpl; try reflexivity.
  rewrite <- IHpl.
  simpl. unfold match_and. simpl.
  repeat case_match; simpl; try reflexivity; try congruence.
Qed.

(** Pattern matching for pattern lists to value sequences. The results of the
    individual patterns are combined with `match_and` (similarly to the
    elements of tuple patterns), thus `NotSupported` dominates over
    `NotMatches`. *)
Fixpoint match_pattern_list (pl : list Pat) (vl : ValSeq) : Match (list Val) :=
match pl,vl with
  | (p::ps), (v::vs) => match_and (fun vs' vs'' => vs' ++ vs'')
                                  (match_pattern p v) (match_pattern_list ps vs)
  | [], [] => Matches []
  | _, _ => NotMatches
end.

(** Decoded bits (literals or bitstrings) are scoped in any context. *)
Local Lemma decode_bits_scope :
  forall bits ty u sg endi v Γ,
    decode_bits bits ty u sg endi = Matches v -> VAL Γ ⊢ v.
Proof.
  intros bits ty u sg endi v Γ Hdec. unfold decode_bits in Hdec.
  repeat case_match; invMatch; constructor.
Qed.

(** The scope of pattern matching *)
Theorem match_pattern_scope : forall p v l Γ,
  VAL Γ ⊢ v -> match_pattern p v = Matches l
->
  Forall (fun v => VAL Γ ⊢ v) l.
Proof.
  induction p using Pat_ind_weakened with
  (Q := Forall (fun p => forall v l Γ, 
                  VAL Γ ⊢ v -> match_pattern p v = Matches l
                  -> Forall (fun v => VAL Γ ⊢ v) l))
  (R := Forall (fun '(p1, p2) => (forall v l Γ, 
  VAL Γ ⊢ v -> match_pattern p1 v = Matches l
  -> Forall (fun v => VAL Γ ⊢ v) l) /\
  (forall v l Γ, 
  VAL Γ ⊢ v -> match_pattern p2 v = Matches l
  -> Forall (fun v => VAL Γ ⊢ v) l)))
  (T := Forall (fun seg => forall v l Γ, VAL Γ ⊢ v -> match_pattern (seg_val seg) v = Matches l -> Forall (ValScoped Γ) l));
  try intros v l' Γ HΓ Hmatch; simpl in *; unfold match_and, bind_match in *; try now constructor.
  * destruct v; try congruence. now inversion Hmatch.
  * destruct v; try congruence.
    destruct Lit_beq in Hmatch; inversion Hmatch. auto.
  * inversion Hmatch. now constructor.
  * destruct v as [| | | v1 v2 | | | | | |]; try congruence.
    destruct (match_pattern p1 v1) as [l1| |] eqn:Hp1, (match_pattern p2 v2) as [l2| |] eqn:Hp2;
      try congruence.
    inv Hmatch. inv HΓ. apply Forall_app. split.
    - now apply (IHp1 v1).
    - now apply (IHp2 v2).
  * destruct v as [| | | | vl | | | | |]; try congruence. inv HΓ.
    rename select (forall i, _ -> VAL _ ⊢ _) into Hvl. apply indexed_to_forall in Hvl.
    revert vl Hvl l' Hmatch.
    induction IHp as [|p pl Hp HF IH]; intros [|v vl] Hvl l' Hmatch; try congruence.
    - inv Hmatch. constructor.
    - apply Forall_cons_iff in Hvl as [Hv Hvl].
      do 2 (break_match_hyp; try congruence). inv Hmatch.
      apply Forall_app; split.
      + now apply (Hp v).
      + eapply IH; eassumption.
  * destruct v as [| | | | | vl | | | |]; try congruence. inv HΓ.
    rename select (forall i, _ -> VAL _ ⊢ nth i (map fst _) _) into Hfst.
    rename select (forall i, _ -> VAL _ ⊢ nth i (map snd _) _) into Hsnd.
    revert vl Hfst Hsnd l' Hmatch.
    induction IHp as [|[p1 p2] pl [Hp1 Hp2] HF IH];
      intros [|[v1 v2] vl] Hfst Hsnd l' Hmatch; try congruence.
    - inv Hmatch. constructor.
    - repeat (break_match_hyp; try congruence). inv Hmatch.
      apply Forall_app; split; [apply Forall_app; split|].
      + apply (Hp1 v1); [apply (Hfst 0); slia | assumption].
      + apply (Hp2 v2); [apply (Hsnd 0); slia | assumption].
      + eapply IH.
        ** intros i Hi. apply (Hfst (S i)). slia.
        ** intros i Hi. apply (Hsnd (S i)). slia.
        ** eassumption.
  * destruct v as [| | | | | | | | | bits]; try congruence. clear HΓ.
    revert bits l' Hmatch.
    induction IHp as [|[pv sz u ty sg endi] segs Hseg HF IH]; intros bits l' Hmatch.
    - case_match; invMatch. constructor.
    - simpl in Hseg. repeat (case_match; subst; try congruence).
      + eapply Hseg; [eapply decode_bits_scope; eassumption | eassumption].
      + inv Hmatch. apply Forall_app; split.
        ** eapply Hseg; [eapply decode_bits_scope; eassumption | eassumption].
        ** eapply IH; eassumption.
Qed.

(** The scope of pattern list matching: the bindings are scoped in the same
    context as the matched values. *)
Lemma match_pattern_list_scope Γ vs :
  forall lp vs', match_pattern_list lp vs = Matches vs' ->
    Forall (fun v => VAL Γ ⊢ v) vs ->
    Forall (fun v => VAL Γ ⊢ v) vs'.
Proof.
  induction vs as [|v vs IHvs]; destruct lp as [|p lp]; intros vs' Hmatch Hall; simpl in Hmatch;
    try invMatch; auto.
  unfold match_and in Hmatch. repeat break_match_hyp; invMatch.
  inversion Hall; subst.
  apply Forall_app; split.
  - eapply match_pattern_scope; eassumption.
  - eauto.
Qed.

Lemma match_pattern_list_sublist vs :
  forall lp vs', match_pattern_list lp vs = Matches vs' ->
    incl vs' vs.
Proof.
  (* Does not hold! One pattern can contain any number of 
     variables. *)
Abort.

(** The result of pattern matching is as long as many variables are present in
    the pattern.
*)
Lemma match_pattern_length :
  forall p v l, match_pattern p v = Matches l ->
    PatVars p = length l.
Proof.
  induction p using Pat_ind_weakened with
    (Q := Forall (fun p => forall v l, match_pattern p v = Matches l ->
    PatVars p = length l))
    (R := Forall (fun '(p1, p2) => (forall v l, match_pattern p1 v = Matches l ->
    PatVars p1 = length l) /\
    (forall v l, match_pattern p2 v = Matches l ->
    PatVars p2 = length l)))
    (T := Forall (fun seg => forall v l, match_pattern (seg_val seg) v = Matches l ->
    PatVars (seg_val seg) = length l)); simpl; auto; try intros v l' Hmatch;
    unfold match_and, bind_match in *.
  * destruct v; now inv Hmatch.
  * destruct v; try congruence. destruct Lit_beq; now inv Hmatch.
  * now inv Hmatch.
  * destruct v as [| | | v1 v2 | | | | | |]; try congruence.
    destruct (match_pattern p1 v1) as [l1| |] eqn:Hp1, (match_pattern p2 v2) as [l2| |] eqn:Hp2;
      try congruence.
    inv Hmatch. rewrite length_app.
    apply IHp1 in Hp1. apply IHp2 in Hp2. lia.
  * destruct v as [| | | | vl | | | | |]; try congruence. revert vl l' Hmatch.
    induction IHp as [|p pl Hp HF IH]; intros [|v vl] l' Hmatch; try congruence.
    - now inv Hmatch.
    - do 2 (break_match_hyp; try congruence). inv Hmatch.
      rewrite length_app. cbn. erewrite Hp, IH by eassumption. reflexivity.
  * destruct v as [| | | | | vl | | | |]; try congruence. revert vl l' Hmatch.
    induction IHp as [|[p1 p2] pl [Hp1 Hp2] HF IH];
      intros [|[v1 v2] vl] l' Hmatch; try congruence.
    - now inv Hmatch.
    - repeat (break_match_hyp; try congruence). inv Hmatch.
      rewrite !length_app. cbn. erewrite Hp1, Hp2, IH by eassumption. lia.
  * destruct v as [| | | | | | | | | bits]; try congruence. revert bits l' Hmatch.
    induction IHp as [|[pv sz u ty sg endi] segs Hseg HF IH]; intros bits l' Hmatch.
    - case_match; invMatch. reflexivity.
    - simpl in Hseg. repeat (case_match; subst; try congruence).
      + rename select (null _ && _ = true) into Hall. apply andb_true_iff in Hall as [Hnull _].
        destruct segs; [|discriminate]. cbn. erewrite Hseg by eassumption. lia.
      + inv Hmatch. rewrite length_app. cbn. erewrite Hseg, IH by eassumption. reflexivity.
Qed.

(** The number of bindings of pattern list matching is the number of
    variables in the patterns. *)
Lemma match_pattern_list_length vs :
  forall lp vs', match_pattern_list lp vs = Matches vs' ->
    PatListVars lp = length vs'.
Proof.
  induction vs as [|v vs IHvs]; destruct lp as [|p lp]; intros vs' Hmatch; simpl in Hmatch;
    try invMatch; auto.
  unfold match_and in Hmatch.
  destruct (match_pattern p v) eqn:Hp, (match_pattern_list lp vs) eqn:Hl; invMatch.
  cbn. rewrite length_app.
  apply IHvs in Hl. rewrite <- Hl.
  erewrite match_pattern_length; [reflexivity | eassumption].
Qed.

(** Matching only variables against a value seq. gives back the value seq. *)
Lemma match_pattern_list_vars :
  forall l, match_pattern_list (repeat PVar (length l)) l = Matches l.
Proof.
  induction l as [|v l IHl]; simpl; auto.
  rewrite IHl. reflexivity.
Qed.

(** Matching a single pattern as a list is the same as matching the pattern. *)
Lemma match_pattern_list_single :
  forall p v, match_pattern_list [p] [v] = match_pattern p v.
Proof.
  intros. simpl. unfold match_and.
  destruct match_pattern; auto. by rewrite app_nil_r.
Qed.

(** Matching with variables inside a tuple, gives back the elements of the tuple *)
Lemma match_pattern_list_tuple_vars :
  forall l, match_pattern_list [PTuple (repeat PVar (length l))] [VTuple l] = Matches l.
Proof.
  intros l. rewrite match_pattern_list_single.
  induction l as [|v l IHl]; simpl; auto.
  simpl in IHl. rewrite IHl. reflexivity.
Qed.

(** Concrete consequence of the previous theorem for map. (length_map is needed) *)
Corollary match_pattern_list_tuple_vars_map :
  forall l (f : Val -> Val), match_pattern_list [PTuple (repeat PVar (length l))] [VTuple (map f l)] = Matches (map f l).
Proof.
  intros l f. rewrite <- (length_map f l). apply match_pattern_list_tuple_vars.
Qed.

(** The previous property expressed slightly strengthened. *)
Lemma match_pattern_list_tuple_vars_length :
  forall m l0 vs, match_pattern_list [PTuple (repeat PVar m)] [VTuple l0] = Matches vs ->
  m = length l0 /\ vs = l0.
Proof.
  intros m l0 vs Hmatch. rewrite match_pattern_list_single in Hmatch.
  revert l0 vs Hmatch. induction m as [|m IHm]; destruct l0 as [|v l0]; intros vs Hmatch;
    simpl in *; try (invMatch; auto; fail).
  unfold match_and in Hmatch. break_match_hyp; invMatch.
  edestruct IHm as [Hlen Hvs]; [eassumption |].
  subst. auto.
Qed.

(** Matching property for maps containing only pattern variables. *)
Lemma match_pattern_list_map_vars_length :
  forall m l0 vs, match_pattern_list [PMap (repeat (PVar, PVar) m)] [VMap l0] = Matches vs ->
  m = length l0 /\ vs = flatten_list l0.
Proof.
  intros m l0 vs Hmatch. rewrite match_pattern_list_single in Hmatch.
  revert l0 vs Hmatch. induction m as [|m IHm]; destruct l0 as [|[k v] l0]; intros vs Hmatch;
    simpl in *; try (invMatch; auto; fail).
  unfold match_and in Hmatch. break_match_hyp; invMatch.
  edestruct IHm as [Hlen Hvs]; [eassumption |].
  subst. auto.
Qed.

(** Matching a map pattern containing only variables gives back the keys and
    values of the map. *)
Lemma match_pattern_list_map_vars :
  forall l, match_pattern_list [PMap (repeat (PVar , PVar) (length l))] [VMap l] = Matches (flatten_list l).
Proof.
  intros l. rewrite match_pattern_list_single.
  induction l as [|[k v] l IHl]; simpl; auto.
  simpl in IHl. rewrite IHl. reflexivity.
Qed.

(** Consequences of the previous lemma for mapped maps. *)
Corollary match_pattern_list_map_vars_map :
  forall l (f : Val*Val -> Val*Val), match_pattern_list [PMap (repeat (PVar , PVar) (length l))] [VMap (map f l)] = Matches (flatten_list (map f l)).
Proof.
  intros l f. rewrite <- (length_map f l). apply match_pattern_list_map_vars.
Qed.

Corollary match_pattern_list_map_vars_prod_map :
  forall l (f : Val -> Val), match_pattern_list [PMap (repeat (PVar , PVar) (length l))] [VMap (map (prod_map f f) l)] = Matches (flatten_list (map (prod_map f f) l)).
Proof.
  intros l f. apply match_pattern_list_map_vars_map.
Qed.

(** Mapping both components of a pair with a pattern-matching lambda is
    `prod_map`. *)
Lemma map_prod_map {A B} (f : A -> B) :
  (fun '(a, b) => (f a, f b)) = prod_map f f.
Proof.
  extensionality x. by destruct x.
Qed.
