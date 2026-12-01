 {-# LANGUAGE TemplateHaskell #-} 

module QC where

import qualified Prelude
import qualified Data.Bits
import qualified Data.Char
import qualified Data.HashMap.Strict
import qualified Data.Hashable
import qualified Data.HashSet
import Data.List
import GHC.Base
import Control.DeepSeq

-- RocqExtractionRaw: the unoptimised extraction (HaskellExtractionQuickCheck.v),
--   which uses the maps and sets of stdpp
-- RocqExtraction: the extraction of the interpreter (exe/RocqExtraction.hs), in
--   which maps and sets are replaced by HashMaps and HashSets
import qualified RocqExtractionRaw
import qualified RocqExtraction

import Test.QuickCheck

constructUnoptimisedGmap :: RocqExtractionRaw.RelDecision a a -> RocqExtractionRaw.Countable a -> [(a,b)] -> RocqExtractionRaw.Gmap a b
constructUnoptimisedGmap eqdec count ((x,y):xs) = RocqExtractionRaw.insert (RocqExtractionRaw.map_insert0 (RocqExtractionRaw.gmap_partial_alter eqdec count)) x y (constructUnoptimisedGmap eqdec count xs)
constructUnoptimisedGmap _ _ _ = RocqExtractionRaw.GEmpty

constructOptimisedGmap :: (Data.Hashable.Hashable a) => [(a,b)] -> RocqExtraction.Gmap a b
constructOptimisedGmap ((x,y):xs) = Data.HashMap.Strict.insert x y (constructOptimisedGmap xs)
constructOptimisedGmap _ = Data.HashMap.Strict.empty

constructUnoptimisedGset :: RocqExtractionRaw.RelDecision a a -> RocqExtractionRaw.Countable a -> RocqExtractionRaw.Singleton a (RocqExtractionRaw.Gset a) -> [a] -> RocqExtractionRaw.Gset a
constructUnoptimisedGset eqdec count sing (x:xs) = RocqExtractionRaw.union (RocqExtractionRaw.gset_union eqdec count) (constructUnoptimisedGset eqdec count sing xs) (RocqExtractionRaw.singleton sing x) 
constructUnoptimisedGset eqdec count _ _ = RocqExtractionRaw.gset_empty eqdec count

constructOptimisedGset :: (Data.Hashable.Hashable a) => [a] -> RocqExtraction.Gset a
constructOptimisedGset (x:xs) = Data.HashSet.insert x (constructOptimisedGset xs)
constructOptimisedGset _ = Data.HashSet.empty


mapEquiv :: (Data.Hashable.Hashable a) =>
            RocqExtractionRaw.Countable a ->
            RocqExtractionRaw.RelDecision a a ->
            (b1 -> b2 -> Bool) ->
            RocqExtractionRaw.Gmap a b1 -> RocqExtraction.Gmap a b2 -> Bool
mapEquiv c1a d1a eqb m1 m2 = all (\(k, v) -> case Data.HashMap.Strict.lookup k m2 of Nothing -> False; Just v2 -> eqb v v2) items1 &&
                         all (\(k, v) -> case RocqExtractionRaw.gmap_lookup d1a c1a k m1 of Nothing -> False; Just v2 -> eqb v2 v) items2
  where
    items1 = RocqExtractionRaw.map_to_list (\_ -> RocqExtractionRaw.gmap_fold d1a c1a) m1
    items2 = Data.HashMap.Strict.toList m2

intMapEquiv = mapEquiv RocqExtractionRaw.nat_countable RocqExtractionRaw.eq_dec1 (==)

listEquiv xs ys = all (\y -> y `elem` xs) ys && all (\x -> x `elem` ys) xs

setEquiv :: (Data.Hashable.Hashable a) =>
            RocqExtractionRaw.Countable a ->
            RocqExtractionRaw.RelDecision a a ->
            RocqExtractionRaw.Gset a -> RocqExtraction.Gset a -> Bool
setEquiv ac ad xs ys = all (\k -> Data.HashSet.member k ys) items1 &&
                       all (\k -> RocqExtractionRaw.gset_elem_of_dec ad ac k xs) items2
  where
    items1 = RocqExtractionRaw.elements (RocqExtractionRaw.gset_elements ad ac) xs
    items2 = Data.HashSet.toList ys

intSetEquiv= setEquiv RocqExtractionRaw.nat_countable RocqExtractionRaw.eq_dec1
{-
  For maps:
  insert - all tests are based on it - DONE
  lookup DONE
  delete DONE
  domain DONE
  size DONE
  
  For sets:
  insert - all tests are based on it - DONE
  delete - DONE
  member - DONE
  union - DONE
  fresh
-}
--- MAPS ---
prop_lookup_map :: [(NonNegative Prelude.Integer,  NonNegative Prelude.Integer)] -> NonNegative Prelude.Integer -> Bool
prop_lookup_map dn kn = RocqExtractionRaw.lookup (RocqExtractionRaw.gmap_lookup RocqExtractionRaw.eq_dec1 RocqExtractionRaw.nat_countable) k umap == Data.HashMap.Strict.lookup k omap
  where
    k = getNonNegative kn
    d = map (\(x, y) -> (getNonNegative x, getNonNegative y)) dn
    umap = constructUnoptimisedGmap RocqExtractionRaw.eq_dec1 RocqExtractionRaw.nat_countable d
    omap = constructOptimisedGmap d

prop_delete_map :: [(NonNegative Prelude.Integer,  NonNegative Prelude.Integer)] -> NonNegative Prelude.Integer -> Bool
prop_delete_map dn kn = intMapEquiv
                             (RocqExtractionRaw.delete (RocqExtractionRaw.map_delete (RocqExtractionRaw.gmap_partial_alter RocqExtractionRaw.eq_dec1 RocqExtractionRaw.nat_countable)) k umap)
                             (Data.HashMap.Strict.delete k omap)
  where
    k = getNonNegative kn
    d = map (\(x, y) -> (getNonNegative x, getNonNegative y)) dn
    umap = constructUnoptimisedGmap RocqExtractionRaw.eq_dec1 RocqExtractionRaw.nat_countable d
    omap = constructOptimisedGmap d

prop_domain_map :: [(NonNegative Prelude.Integer,  NonNegative Prelude.Integer)] -> Bool
prop_domain_map dn = intSetEquiv (RocqExtractionRaw.dom (RocqExtractionRaw.gset_dom RocqExtractionRaw.eq_dec1 RocqExtractionRaw.nat_countable) umap)
                           (Data.HashMap.Strict.keysSet omap)
  where
    d = map (\(x, y) -> (getNonNegative x, getNonNegative y)) dn
    umap = constructUnoptimisedGmap RocqExtractionRaw.eq_dec1 RocqExtractionRaw.nat_countable d
    omap = constructOptimisedGmap d

prop_size_map :: [(NonNegative Prelude.Integer,  NonNegative Prelude.Integer)] -> Bool
prop_size_map dn = RocqExtractionRaw.map_size (\_ -> RocqExtractionRaw.gmap_fold RocqExtractionRaw.eq_dec1 RocqExtractionRaw.nat_countable) umap ==
                                         (Prelude.fromIntegral (Data.HashMap.Strict.size omap))
  where
    d = map (\(x, y) -> (getNonNegative x, getNonNegative y)) dn
    umap = constructUnoptimisedGmap RocqExtractionRaw.eq_dec1 RocqExtractionRaw.nat_countable d
    omap = constructOptimisedGmap d


--- SETS ---

prop_delete_set :: [(NonNegative Prelude.Integer)] -> NonNegative Prelude.Integer -> Bool
prop_delete_set dn kn = intSetEquiv
                             (RocqExtractionRaw.difference (RocqExtractionRaw.gset_difference RocqExtractionRaw.eq_dec1 RocqExtractionRaw.nat_countable) uset (RocqExtractionRaw.singleton (RocqExtractionRaw.gset_singleton RocqExtractionRaw.eq_dec1 RocqExtractionRaw.nat_countable) k))
                             (Data.HashSet.delete k oset)
  where
    k = getNonNegative kn
    d = map (\x -> getNonNegative x) dn
    uset = constructUnoptimisedGset RocqExtractionRaw.eq_dec1 RocqExtractionRaw.nat_countable (RocqExtractionRaw.gset_singleton RocqExtractionRaw.eq_dec1 RocqExtractionRaw.nat_countable) d
    oset = constructOptimisedGset d

prop_member_set :: [(NonNegative Prelude.Integer)] -> NonNegative Prelude.Integer -> Bool
prop_member_set dn kn = RocqExtractionRaw.gset_elem_of_dec RocqExtractionRaw.eq_dec1 RocqExtractionRaw.nat_countable k uset == Data.HashSet.member k oset
  where
    k = getNonNegative kn
    d = map (\x -> getNonNegative x) dn
    uset = constructUnoptimisedGset RocqExtractionRaw.eq_dec1 RocqExtractionRaw.nat_countable (RocqExtractionRaw.gset_singleton RocqExtractionRaw.eq_dec1 RocqExtractionRaw.nat_countable) d
    oset = constructOptimisedGset d

prop_union_set :: [(NonNegative Prelude.Integer)] -> [(NonNegative Prelude.Integer)] -> Bool
prop_union_set dn1 dn2 = intSetEquiv (RocqExtractionRaw.union (RocqExtractionRaw.gset_union RocqExtractionRaw.eq_dec1 RocqExtractionRaw.nat_countable) uset1 uset2)
                                     (Data.HashSet.union oset1 oset2)
  where
    d1 = map (\x -> getNonNegative x) dn1
    d2 = map (\x -> getNonNegative x) dn2
    uset1 = constructUnoptimisedGset RocqExtractionRaw.eq_dec1 RocqExtractionRaw.nat_countable (RocqExtractionRaw.gset_singleton RocqExtractionRaw.eq_dec1 RocqExtractionRaw.nat_countable) d1
    uset2 = constructUnoptimisedGset RocqExtractionRaw.eq_dec1 RocqExtractionRaw.nat_countable (RocqExtractionRaw.gset_singleton RocqExtractionRaw.eq_dec1 RocqExtractionRaw.nat_countable) d2
    oset1 = constructOptimisedGset d1
    oset2 = constructOptimisedGset d2

prop_fresh :: [(NonNegative Prelude.Integer)] -> Bool
prop_fresh dn = RocqExtractionRaw.fresh (RocqExtractionRaw.set_fresh (RocqExtractionRaw.gset_elements RocqExtractionRaw.eq_dec1 RocqExtractionRaw.nat_countable) (RocqExtractionRaw.infinite_fresh RocqExtractionRaw.nat_infinite)) uset ==
                (\pids -> if Data.HashSet.null pids then 0 else (Prelude.maximum (Data.HashSet.toList pids) Prelude.+ 1)) oset
  where
    d = map (\x -> getNonNegative x) dn
    uset = constructUnoptimisedGset RocqExtractionRaw.eq_dec1 RocqExtractionRaw.nat_countable (RocqExtractionRaw.gset_singleton RocqExtractionRaw.eq_dec1 RocqExtractionRaw.nat_countable) d
    oset = constructOptimisedGset d


return []
runTests = $forAllProperties (quickCheckWithResult (Args Nothing 10000 10 100 True 2))





