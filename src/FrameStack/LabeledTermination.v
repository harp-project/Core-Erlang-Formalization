(**
  This file contains the inductive definition for (frame stack) termination of Core
  Erlang expressions, with side-effect traces. It is equivalent to the
  termination expressed with the semantics in `SubstSemanticsLabeled.v` (see
  `semantic_iff_termination_labeled` in `SubstSemanticsLabeledLemmas.v`). Its rules
  have the same names and order as the rules of the unlabeled termination
  relation (`Termination.v`).
*)

From CoreErlang.FrameStack Require Export SubstSemanticsLabeled.

Import ListNotations.

(** This property holds true if a |fs, e| configuration terminates in k steps with l sideeffects. *)
Definition terminates_in_k_sem_labeled (fs : FrameStack) (e : Redex) (k : nat) (l : list SideEffect)
  : Prop :=
  exists (res : Redex), is_result res /\ ⟨fs, e⟩ -[k , l]->ₗ ⟨[], res⟩.

(** A more practical way to define termination in k steps (the side effects of
    the steps are collected into the trace `l`) *)
Reserved Notation "⟨ fs , e ⟩ l – k ↓" (at level 0).
Inductive terminates_in_k : FrameStack -> Redex -> SideEffectList -> nat -> Prop :=

(** Cooling: single value *)
| cool_value v xs l k :
  ⟨ xs, RValSeq [v] ⟩ l – k ↓
->
  ⟨ xs, ˝v ⟩ l – S k ↓

(************************************************)
(* heating should be separate for all complex expressions (to be
   syntax-driven).
   Only the intermediate and last steps can be extracted: *)
| step_params xs ident (el : list Exp) (vl : list Val) (v : Val) (e : Exp) l k:
  ⟨ FParams ident (vl ++ [v]) el :: xs, e ⟩ l – k ↓
->
  ⟨ FParams ident vl (e :: el) :: xs, RValSeq [v] ⟩ l – S k ↓

(* technical rule to avoid duplication for 0 subexpressions : *)
| step_params_0 xs ident e (el : list Exp) vl l k:
  ident <> IMap ->
  ⟨FParams ident vl el :: xs, RExp e⟩ l – k ↓
->
  ⟨FParams ident vl (e::el) ::xs, RBox⟩ l – S k ↓

(* 0 subexpression in complex expressions: *)
| cool_params_0 xs ident (vl : list Val) (res : Redex) (l: option SideEffect) ls k:
  ident <> IMap ->
  Some (res, l) = create_result ident vl ->
  ⟨xs, res⟩ ls – k ↓
->
  ⟨FParams ident vl [] ::xs, RBox⟩ (option_cons l ls) – S k ↓

| cool_params xs ident (vl : list Val) (v : Val) (res : Redex) (l : option SideEffect) ls k:
  Some (res, l) = create_result ident (vl ++ [v]) ->
  ⟨xs, res⟩ ls – k ↓
->
  ⟨FParams ident vl [] :: xs, RValSeq [v]⟩ (option_cons l ls) – S k ↓

(************************************************)
(* Heating constructs with list subexpressions: *)
| heat_values (el : list Exp) (xs : list Frame) l k:
  ⟨ (FParams IValues [] el)::xs, RBox ⟩ l – k ↓
->
  ⟨ xs, EValues el ⟩ l – S k ↓

| heat_tuple (el : list Exp) (xs : list Frame) l k:
  ⟨ (FParams ITuple [] el)::xs, RBox ⟩ l – k ↓ 
->
  ⟨ xs, ETuple el ⟩ l – S k ↓

| heat_bin (el : list Exp) (xs : list Frame) l k :
  ⟨ FParams IBin [] el :: xs, RBox ⟩ l – k ↓
->
  ⟨ xs, EBin el ⟩ l – S k ↓

(* This is handled separately, to satisfy the invariant in FCLOSED for maps *)
| heat_map_0 (xs : list Frame) l k:
  ⟨ xs, RValSeq [VMap []] ⟩ l – k ↓ 
->
  ⟨ xs, EMap [] ⟩ l – S k ↓

| heat_map (e1 e2 : Exp) (el : list (Exp * Exp)) (xs : list Frame) l k:
  ⟨ (FParams IMap [] (e2 :: flatten_list el))::xs, e1 ⟩ l – k ↓ 
->
  ⟨ xs, EMap ((e1, e2) :: el) ⟩ l – S k ↓

| heat_call_mod (el : list Exp) (xs : list Frame) (m f : Exp) l k :
  ⟨ FCallMod f el :: xs, m ⟩ l – k ↓
->
  ⟨ xs, ECall m f el ⟩ l – S k ↓

| heat_call_fun (el : list Exp) (xs : list Frame) (v : Val) (f : Exp) l k :
  ⟨ FCallFun v el :: xs, f ⟩ l – k ↓
->
  ⟨ FCallMod f el :: xs, RValSeq [v] ⟩ l – S k ↓

| heat_call_params (el : list Exp) (xs : list Frame) (m f : Val) l k:
  ⟨ (FParams (ICall m f) [] el)::xs, RBox ⟩ l – k ↓
->
  ⟨ FCallFun m el :: xs, RValSeq [f] ⟩ l – S k ↓

| heat_primop (el : list Exp) (xs : list Frame) f l k:
  ⟨ (FParams (IPrimOp f) [] el)::xs, RBox ⟩ l – k ↓ 
->
  ⟨ xs, EPrimOp f el ⟩ l – S k ↓

| heat_app2 (el : list Exp) (xs : list Frame) (v : Val) l k:
  ⟨ (FParams (IApp v) [] el)::xs, RBox ⟩ l – k ↓ 
->
  ⟨ FApp1 el :: xs, RValSeq [v] ⟩ l – S k ↓

(************************************************)
(**  App *)
| heat_app xs e l ls k:
  ⟨FApp1 l :: xs, RExp e⟩ ls – k ↓ 
->
  ⟨xs, EApp e l⟩ ls – S k ↓
(**  List *)
(**  Cooling *)

| cool_cons_1 (hd : Exp) (tl : Val) xs l k :
  ⟨ (FCons2 tl)::xs, RExp hd ⟩ l – k ↓ 
->
  ⟨ (FCons1 hd)::xs, RValSeq [tl] ⟩ l – S k ↓

| cool_cons_2 (hd tl : Val) xs l k:
  ⟨ xs, RValSeq [VCons hd tl] ⟩ l – k ↓ 
->
  ⟨ (FCons2 tl)::xs, RValSeq [hd] ⟩ l – S k ↓

(**  Heating *)
| heat_cons (hd tl : Exp) xs l k:
  ⟨ (FCons1 hd)::xs, RExp tl ⟩ l – k ↓ 
->
  ⟨ xs, ECons hd tl ⟩ l – S k ↓

(**  Let *)
(**  Cooling *)
| cool_let l e2 vs xs ls k:
  length vs = l ->
  ⟨ xs, RExp (e2.[ list_subst vs idsubst ]) ⟩ ls – k ↓ 
->
  ⟨ (FLet l e2)::xs, RValSeq vs ⟩ ls – S k ↓

(**  Heating *)
| heat_let l e1 e2 xs ls k:
  ⟨ (FLet l e2)::xs, RExp e1 ⟩ ls – k ↓ 
->
  ⟨ xs, ELet l e1 e2 ⟩ ls – S k ↓

(**  Seq *)
(**  Cooling *)
| cool_seq e2 v xs l k:
  ⟨ xs, RExp e2 ⟩ l – k ↓ 
->
  ⟨ (FSeq e2)::xs, RValSeq [v] ⟩ l – S k ↓
(**  Heating *)
| heat_seq e1 e2 xs l k:
  ⟨ (FSeq e2)::xs, RExp e1 ⟩ l – k ↓ 
->
  ⟨ xs, ESeq e1 e2 ⟩ l – S k ↓


(**  Fun *)
(**  Cooling *)
| cool_fun e vl xs l k:
  ⟨ xs, RValSeq [ VClos [] 0 vl e ] ⟩ l – k ↓ 
->
  ⟨ xs, EFun vl e ⟩ l – S k ↓
  (* TODO : id <> 0 usually *)


(**  Case *)
(**  Heating *)
| heat_case e l xs ls k:
  ⟨ (FCase1 l)::xs, RExp e ⟩ ls – k ↓ 
->
  ⟨ xs, ECase e l ⟩ ls – S k ↓

(**  Cooling *)
(* reduction started or it is already ongoing, the first pattern matched,
   e1 the guard needs to be evaluated. vs' (the result of the pattern
   matching is stored in the frame) *)
| step_case_match lp e1 e2 l vs vs' xs ls k:
  match_pattern_list lp vs = Matches vs' ->
  ⟨ (FCase2 vs e2.[list_subst vs' idsubst] l)::xs, RExp (e1.[list_subst vs' idsubst]) ⟩ ls – k ↓
->
  ⟨ (FCase1 ((lp,e1,e2)::l))::xs, RValSeq vs ⟩ ls – S k ↓
(* reduction started or it is already ongoing, the first pattern doesn't 
   match, so we check the next pattern *)
| step_case_not_match lp e1 e2 l vs xs ls k:
  match_pattern_list lp vs = NotMatches ->
  ⟨ (FCase1 l)::xs, RValSeq vs ⟩ ls – k ↓ 
->
  ⟨ (FCase1 ((lp,e1,e2)::l))::xs, RValSeq vs ⟩ ls – S k ↓

(* reduction is ongoing, the pattern matched, and the guard is true, thus 
   the reduction continues inside the given clause *)
| step_case_true vs e' l xs ls k:
  ⟨ xs, RExp e' ⟩ ls – k ↓
->
  ⟨ (FCase2 vs e' l)::xs, RValSeq [ VLit (Atom "true") ] ⟩ ls – S k ↓

(* reduction is ongoing, the pattern matched, and the guard is not true
   (e.g., it is false, or a non-boolean value), thus we check the next
   pattern. *)
| step_case_false vs e' l xs k ls v:
  v <> VLit (Atom "true") ->
  ⟨ (FCase1 l)::xs, RValSeq vs ⟩ ls – k ↓
->
  ⟨ (FCase2 vs e' l)::xs, RValSeq [ v ] ⟩ ls – S k ↓

(** Exceptions *)
| cool_case_empty vs xs l k:
  ⟨ xs, RExc if_clause ⟩ l – k ↓
->
  ⟨ (FCase1 [])::xs, RValSeq vs ⟩ l – S k ↓

(** segments *)
(** Heating *)
| heat_seg (seg : Segment Exp Exp) xs l k :
  ⟨FSeg1 (seg_size seg) (seg_unit seg) (seg_type seg) (seg_sign seg) (seg_endian seg) :: xs, seg_val seg⟩ l – k ↓
->
  ⟨ xs, ESeg seg ⟩ l – S k ↓

(** Cooling *)
| cool_seg_val v (size : Exp) unit type sign endian xs l k :
  ⟨ FSeg2 v unit type sign endian :: xs, size ⟩ l – k ↓
->
  ⟨ FSeg1 size unit type sign endian :: xs, RValSeq [v] ⟩ l – S k ↓

| cool_seg_size v vsize type unit sign endian xs r l k :
  segment_to_bitstring v vsize unit type endian = Some r ->
  ⟨ xs, r ⟩ l – k ↓
->
  ⟨ FSeg2 v unit type sign endian :: xs, RValSeq [vsize] ⟩ l – S k ↓

(**  LetRec *)
(**  Cooling *)
(**  Heating *)
| heat_letrec l e lc xs ls k:
  convert_to_closlist (map (fun '(x,y) => (0,x,y)) l) = lc ->
  (* TODO: for now the funids are 0 coded in *)
  ⟨ xs, RExp e.[list_subst lc idsubst] ⟩ ls – k ↓ 
->
  ⟨ xs, ELetRec l e ⟩ ls – S k ↓


(**  Try *)
(**  Cooling *)
| cool_try_ok vl1 e2 vl2 e3 vs xs l k:
  vl1 = length vs ->
  ⟨ xs, RExp e2.[ list_subst vs idsubst ] ⟩ l – k ↓ 
->
  ⟨ (FTry vl1 e2 vl2 e3)::xs, RValSeq vs ⟩ l – S k ↓
| cool_try_err vl1 e2 e3 class reason details xs l k:
  (* in Core Erlang exceptions always have 3 parts *)
  ⟨ xs, RExp e3.[ list_subst [exclass_to_value class; reason; details] idsubst ] ⟩ l – k ↓
->
  ⟨ (FTry vl1 e2 3 e3)::xs, RExc (class, reason, details) ⟩ l – S k ↓
(**  Heating *)
| heat_try e1 vl1 e2 vl2 e3 xs l k:
  ⟨ (FTry vl1 e2 vl2 e3)::xs, RExp e1 ⟩ l – k ↓ 
->
  ⟨ xs, ETry e1 vl1 e2 vl2 e3 ⟩ l – S k ↓

(** Exceptions *)
(** Propagation *)
| prop_exc F exc xs l k:
  isPropagatable F = true ->
  ⟨ xs, RExc exc ⟩ l – k ↓ 
->
  ⟨ F::xs, RExc exc ⟩ l – S k ↓
  (* TODO: details could be appended here to the stack trace *)

(** Ends *)
| term_fin v :
  is_result v -> ⟨ [] , v ⟩ [] – 0 ↓ 
where "⟨ fs , e ⟩ l – k ↓" := (terminates_in_k fs e l k).

(** Termination in some number of steps, with the side-effect trace `l`. *)
Definition terminates (fs : FrameStack) (e : Redex) (l : list SideEffect) :=
  exists n, ⟨ fs, e ⟩ l – n ↓.
Notation "⟨ fs , e ⟩ₗ l ↓" := (terminates fs e l) (at level 0).


(** `inv_term_labeled` inverts a termination hypothesis; `deriv_labeled`
    inverts a termination (or index bound) hypothesis of a known shape, and
    eliminates the impossible results. *)
Ltac inv_term_labeled :=
  match goal with
  | [H : ⟨ _, _ ⟩ _ – _ ↓ |- _] => inv H
  end.
Ltac deriv_labeled :=
  match goal with
  | [H : ?i < length _ |- _] => simpl in *; inv H; auto; try lia
  | [H : ?i <= length _ |- _] => simpl in *; inv H;  auto; try lia
  | [H : ⟨ _, _ ⟩ₗ _ ↓ |- _] => inv H; try inv_result
  | [H : ⟨ _ :: _, RValSeq _ ⟩ _ – _ ↓ |- _] => inv H; try inv_result
  | [H : ⟨ _ :: _, RExc _ ⟩ _ – _ ↓ |- _] => inv H; try inv_result
  | [H : ⟨ _, RExp (EExp _) ⟩ _ – _ ↓ |- _] => inv H; try inv_result
  | [H : ⟨ _, RExp (VVal _) ⟩ _ – _ ↓ |- _] => inv H; try inv_result
  | [H : ⟨ _, RBox ⟩ _ – _ ↓ |- _] => inv H; try inv_result
  end.

(** `change labeled clock to n` replaces the step count of a termination goal
    with `n` (the equality is proved by `lia`). *)
Tactic Notation "change" "labeled" "clock" "to" constr(num) :=
  match goal with
  | |- ⟨ _, _ ⟩ _ – ?k ↓ => replace k with num by lia
  end.

(** The program `inf` does not terminate in any frame stack. *)
Theorem inf_diverges :
  forall n Fs l, ~⟨Fs, inf⟩ l – n↓.
Proof.
  intros n Fs l Hterm. induction n as [n IH] using Wf_nat.lt_wf_ind.
  deriv_labeled. simpl in *. deriv_labeled. do 3 deriv_labeled.
  rename select (Some _ = create_result _ _) into Hres. cbn in Hres. inv Hres.
  unfold inf in IH. apply (IH (1 + k) ltac:(lia)).
  econstructor. reflexivity. cbn. assumption.
Qed.


