Require Stdlib.extraction.Extraction.
Extraction Language Haskell.

From CoreErlang.Interpreter Require Import StepFunctions.
From CoreErlang.Interpreter Require Import Scheduler.
From CoreErlang.Interpreter Require Import OptimisedSubst.

(* Basics of extraction into Haskell *)
Require Import ExtrHaskellBasic.
Require Import ExtrHaskellNatInteger.
Require Import ExtrHaskellZInteger.
Require Import ExtrHaskellString.
Extract Inductive comparison => "Prelude.Ordering" ["Prelude.EQ" "Prelude.LT" "Prelude.GT"].

Extract Inlined Constant app => "(Prelude.++)".
Extract Inlined Constant length => "(Data.List.genericLength)".
(* otherwise the extracted [find] clashes with Data.List.find in the handwritten modules *)
Extract Inlined Constant find => "Data.List.find".

Extract Inlined Constant PosDef.Pos.succ => "(Prelude.+ 1)".
Extract Inlined Constant PosDef.Pos.of_succ_nat => "(Prelude.+ 1)".
(* Z.log2 would otherwise unfold to Pos.size, which depends on the removed Pos.succ *)
Extract Inlined Constant Z.log2 =>
  "(\z -> let go n acc = if n Prelude.<= 1 then acc else go (n `Prelude.div` 2) (acc Prelude.+ 1) in go z 0)".
Extract Inlined Constant Pos.mul => "(Prelude.*)".
Extract Inlined Constant Z.of_nat => "(Prelude.id)".
Extract Inlined Constant Z.to_nat => "(Prelude.id)".
Extract Inlined Constant PosDef.Pos.to_nat => "(Prelude.id)".
Extract Inlined Constant Pos.to_nat => "(Prelude.id)".
Extract Inlined Constant Z.abs => "(Prelude.abs)".
Extract Inlined Constant Z.leb => "(Prelude.<=)".
Extract Inlined Constant Z.ltb => "(Prelude.<)".

Extract Inlined Constant fst => "Prelude.fst".
Extract Inlined Constant snd => "Prelude.snd".
Extract Inlined Constant uncurry => "Prelude.uncurry".
Extract Inlined Constant prod_rect => "Prelude.uncurry".
Extract Inlined Constant unit_rec => "Prelude.const".
Extract Inlined Constant Pos.add => "(Prelude.+)".

(* Operations for extracting gsets and gmaps into HashSets and HashMaps *)
Extract Inlined Constant fold_right => "Prelude.foldr".
Extract Inlined Constant dead_lookup => "Data.HashMap.Strict.lookup".
Extract Inlined Constant dead_delete => "Data.HashMap.Strict.delete".
Extract Inlined Constant dead_domain => "Data.HashMap.Strict.keysSet".
Extract Inlined Constant dead_size => "(\dead -> Prelude.toInteger (Data.HashMap.Strict.size dead))".
Extract Inlined Constant pids_set_to_map => 
  "(\v s -> Data.HashMap.Strict.fromList [(k, v) | k <- Data.HashSet.toList s])".
Extract Inlined Constant pids_insert => "Data.HashSet.insert".
Extract Inlined Constant pids_delete => "Data.HashSet.delete".
Extract Inlined Constant pids_empty => "Data.HashSet.empty".
Extract Inlined Constant pids_member => "Data.HashSet.member".
Extract Inlined Constant pids_union => "Data.HashSet.union".
Extract Inlined Constant pids_singleton => "Data.HashSet.singleton".
Extract Inlined Constant pids_toList => "Data.HashSet.toList".
Extract Inlined Constant pids_fresh =>
  "(\pids -> if Data.HashSet.null pids then 0 else (Prelude.maximum (Data.HashSet.toList pids) Prelude.+ 1))".
Extract Inlined Constant pids_foldWithKey => "Data.HashMap.Strict.foldrWithKey'". (* note the apostrophy *)
Extract Inlined Constant pids_map_set_union => "(\f m -> Data.HashSet.unions [f k v | (k, v) <- Data.HashMap.Strict.toList m])".
Extract Inlined Constant pool_singleton => "Data.HashMap.Strict.singleton".
Extract Inlined Constant pool_lookup => "Data.HashMap.Strict.lookup".
Extract Inlined Constant pool_insert => "Data.HashMap.Strict.insert".
Extract Inlined Constant pool_toList => "Data.HashMap.Strict.toList".
Extract Inlined Constant pool_domain => "Data.HashMap.Strict.keysSet".
Extract Inlined Constant ether_empty => "Data.HashMap.Strict.empty".
Extract Inlined Constant ether_lookup => "Data.HashMap.Strict.lookup".
Extract Inlined Constant ether_insert => "Data.HashMap.Strict.insert".
Extract Inlined Constant ether_toList => "Data.HashMap.Strict.toList".
Extract Inlined Constant ether_domain_toList => "(\eth -> Data.HashSet.toList (Data.HashMap.Strict.keysSet eth))".

(* All these operations are equivalent to Haskell's in-built equality function,
   derived using the Eq typeclass in the preprocessing stage. *)
Extract Inlined Constant Z.eqb => "(Prelude.==)".
Extract Inlined Constant PosDef.Pos.eqb => "(Prelude.==)".
Extract Inlined Constant Lit_beq => "(Prelude.==)".
Extract Inlined Constant Val_eqb_strict => "(Prelude.==)".
Extract Inlined Constant Exp_eqb_strict => "(Prelude.==)".
Extract Inlined Constant Signal_eqb_strict => "(Prelude.==)".

(** NOTE: `Z.quot` and `Z.rem` are not exactly the same as their Haskell counterparts,
          because in Haskell division by 0 gives an error, but in Rocq
          it gives a constant zero. There are already extraction patterns
          like these for Z.div and Z.modulo in ExtrHaskellZNum (imported by
          ExtrHaskellZInteger). *)
Extract Constant Z.quot => "(\n m -> if m Prelude.== 0 then 0 else Prelude.quot n m)".
Extract Constant Z.rem => "(\n m -> if m Prelude.== 0 then 0 else Prelude.rem n m)".

(** NOTE: the following functions are needed for bitstring operations *)
Extract Inlined Constant NatDef.N.sub => "(\n m -> case n of { N0 -> N0; Npos a -> case m of { N0 -> n; Npos b -> if a Prelude.> b then Npos (a Prelude.- b) else N0 } })".
Extract Inlined Constant BinNat.N.sub => "(\n m -> case n of { N0 -> N0; Npos a -> case m of { N0 -> n; Npos b -> if a Prelude.> b then Npos (a Prelude.- b) else N0 } })".
Extract Inlined Constant BinNatDef.N.sub => "(\n m -> case n of { N0 -> N0; Npos a -> case m of { N0 -> n; Npos b -> if a Prelude.> b then Npos (a Prelude.- b) else N0 } })".

Extract Inlined Constant map => "(Prelude.map)".
Extract Inlined Constant List.filter => "(Prelude.filter)".

(** NOTE: The following is a dirty trick. Coq's extraction mechanism is
          very conservative. Even when some functions get replaced by
          constants, some other functions that would have been needed had
          the original function been extracted without constant replacement
          get extracted as well. Ergo, some functions get extracted and never
          get used anywhere.
          
          The trick is to inline these functions, because since they don't
          get used anywhere, they will disappear. However, function can't be
          inlined without constant replacement, so an invalid name is given.
          This way, if an invalid name gets found in the extracted file,
          a function was removed when it wasn't supposed to. *)
Extract Inlined Constant Z.quotrem => "removed_Z_quotrem".
Extract Inlined Constant Z.div_eucl => "removed_Z_div_eucl".
Extract Inlined Constant Z.pos_div_eucl => "removed_Z_pos_div_eucl".
Extract Inlined Constant NatDef.N.pos_div_eucl => "removed_NatDef_N_pos_div_eucl".
Extract Inlined Constant N.eq_dec => "removed_N_eq_dec".
Extract Inlined Constant BinNat.N.eq_dec => "removed_BinNat_N_eq_dec".
Extract Inlined Constant Z.eq_dec => "removed_Z_eq_dec".
Extract Inlined Constant Nat.eq_dec => "removed_Nat_eq_dec".
Extract Inlined Constant Pos.eq_dec => "removed_Pos_eq_dec".
Extract Inlined Constant BinPos.Pos.eq_dec => "removed_BinPos_Pos_eq_dec".
Extract Inlined Constant Pos.dup => "removed_Pos_dup".
Extract Inlined Constant Pos.reverse => "removed_Pos_reverse".
Extract Inlined Constant positives_flatten_go => "removed_positives_flatten_go".
Extract Inlined Constant positives_flatten => "removed_positives_flatten".
Extract Inlined Constant positives_unflatten_go => "removed_positives_unflatten_go".
Extract Inlined Constant positives_unflatten => "removed_positives_flatten".
Extract Inlined Constant Pos.reverse_go => "removed_Pos_reverse_go".
Extract Inlined Constant Pos.app => "removed_Pos_app".
Extract Inlined Constant Z.compare => "removed_Z_compare".
Extract Inlined Constant Z.pos_sub => "removed_Z_pos_sub".
Extract Inlined Constant Z.pred_double => "removed_Z_pred_double".
Extract Inlined Constant Z.succ_double => "removed_Z_succ_double".
Extract Inlined Constant Z.double => "removed_Z_double".
Extract Inlined Constant NatDef.N.leb => "removed_NatDef_N_leb".

Extract Inlined Constant NatDef.N.double => "removed_NatDef_N_double".
Extract Inlined Constant NatDef.N.succ_double => "removed_NatDef_N_succ_double".
Extract Inlined Constant NatDef.N.compare => "removed_NatDef_N_compare".
Extract Inlined Constant PosDef.Pos.sub_mask => "removed_PosDef_Pos_sub_mask".
Extract Inlined Constant PosDef.Pos.sub_mask_carry => "removed_PosDef_Pos_sub_mask_carry".
Extract Inlined Constant PosDef.Pos.double_pred_mask => "removed_PosDef_Pos_double_pred_mask".
Extract Inlined Constant PosDef.Pos.double_mask => "removed_PosDef_Pos_double_mask".
Extract Inlined Constant PosDef.Pos.succ_double_mask => "removed_PosDef_Pos_succ_double_mask".
Extract Inlined Constant Pos.pred => "removed_Pos_pred".
Extract Inlined Constant Pos.add_carry => "removed_Pos_add_carry".
Extract Inlined Constant List.list_eq_dec => "removed_List_list_eq_dec".
Extract Inlined Constant list_eq_dec => "removed_list_eq_dec".
(* the stdpp variants of `Nat.eq_dec` and `list_eq_dec` above *)
Extract Inlined Constant stdpp.numbers.Nat.eq_dec => "removed_stdpp_Nat_eq_dec".
Extract Inlined Constant stdpp.list_basics.list.list_eq_dec => "removed_stdpp_list_eq_dec".
Extract Inlined Constant PosDef.Pos.add => "removed_PosDef_Pos_add".
Extract Inlined Constant PosDef.Pos.add_carry => "removed_PosDef_Pos_add_carry".
Extract Inlined Constant PosDef.Pos.mul => "removed_PosDef_Pos_mul".
Extract Inlined Constant PosDef.Pos.iter_op => "removed_PosDef_Pos_iter_op".
Extract Inlined Constant Pos.iter_op => "removed_Pos_iter_op".
Extract Inlined Constant Pos.pred_double => "removed_Pos_pred_double".
Extract Inlined Constant Pos.succ => "removed_Pos_succ".
Extract Inlined Constant Pos.size => "removed_Pos_size".

Extract Inlined Constant mapM => "removed_mapM".
Extract Inlined Constant mret => "removed_mret".
Extract Inlined Constant mbind => "removed_mbind".
Extract Inlined Constant list_fmap => "removed_list_fmap".

(** NOTE: Since maps and sets get replaced during the extraction process,
          these type definitions will be unused. This is also a dirty trick
          to remove them from the file. *)
Extract Inductive PosDef.Pos.mask => "" ["" "" ""].
Extract Inductive gmap_dep => "" ["" ""].
Extract Inductive gmap_dep_ne => "" ["" "" "" "" "" "" ""].

(** NOTE: The semantics only applies list substitutions of the form
          `e.[list_subst vs idsubst]`, where the values `vs` are closed (if
          the evaluation starts from a closed configuration). For these,
          `optimised_subst vs 0 e` computes the same result (`optimised_subst_list_subst`
          in `OptimisedSubst.v`), but without shifting the substitution function
          (and renaming the substituted values) below binders. Therefore,
          `list_subst vs idsubst` is extracted as `vs`, and `subst` as
          `optimised_subst`. The pattern `()` (the extraction of `idsubst`) makes
          GHC reject any other kind of substitution, instead of silently
          ignoring it.

          Because of Haskell's lazyness, substitutions need to be made
          strict to prevent space leaks. For this purpose, the deepseq was
          used. This constant replacement is here so that `deepseq` does not
          need to be inserted manually. Also note that deepseq requires a few
          typeclass definitions, which are inserted by the preprocessing script. *)
Extract Inlined Constant idsubst => "()".
Extract Inlined Constant list_subst => "(\vs () -> vs)".
Extract Inlined Constant subst =>
  "(\vs base -> let r = optimised_subst vs 0 base in r `deepseq` r)".

(* relative to the project root: use "make extract" *)
Set Extraction Output Directory "src/Interpreter/HaskellSrc/exe/".
Extraction "RocqExtraction.hs"
  optimised_subst
  nodeTauFirstStep makeInitialNode makeInitialConfig currentProcessList
  nodeSimpleStep interProcessStepFuncFast ex_Process 
  isDead isTotallyDead etherNonEmpty.