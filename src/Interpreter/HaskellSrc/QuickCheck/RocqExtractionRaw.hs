{-# LANGUAGE StrictData, StandaloneDeriving #-}
{-# OPTIONS_GHC -cpp -XMagicHash #-}
{- For Hugs, use the option -F"cpp -P -traditional" -}

module RocqExtractionRaw where

import qualified Prelude
import qualified Data.Bits
import qualified Data.Char
import qualified Data.HashMap.Strict
import qualified Data.Hashable
import qualified Data.HashSet
import qualified Data.List
import qualified GHC.Base
import Control.DeepSeq


import qualified Prelude

#ifdef __GLASGOW_HASKELL__
import qualified GHC.Base
#if __GLASGOW_HASKELL__ >= 900
import qualified GHC.Exts
#endif
#else
-- HUGS
import qualified IOExts
#endif

#ifdef __GLASGOW_HASKELL__
unsafeCoerce :: a -> b
#if __GLASGOW_HASKELL__ >= 900
unsafeCoerce = GHC.Exts.unsafeCoerce#
#else
unsafeCoerce = GHC.Base.unsafeCoerce#
#endif
#else
-- HUGS
unsafeCoerce :: a -> b
unsafeCoerce = IOExts.unsafeCoerce
#endif

#ifdef __GLASGOW_HASKELL__
type Any = GHC.Base.Any
#else
-- HUGS
type Any = ()
#endif

__ :: any
__ = Prelude.error "Logical or arity value used"

option_map :: (a1 -> a2) -> (Prelude.Maybe a1) -> Prelude.Maybe a2
option_map f o =
  case o of {
   Prelude.Just a -> Prelude.Just (f a);
   Prelude.Nothing -> Prelude.Nothing}

list_rect :: a2 -> (a1 -> (([]) a1) -> a2 -> a2) -> (([]) a1) -> a2
list_rect nil cons l =
  case l of {
   ([]) -> nil;
   (:) a l0 -> cons a l0 (list_rect nil cons l0)}

data Comparison =
   Eq
 | Lt
 | Gt

compOpp :: Comparison -> Comparison
compOpp r =
  case r of {
   Eq -> Eq;
   Lt -> Gt;
   Gt -> Lt}

id :: Any -> Any
id x =
  x

sumbool_rec :: (() -> a1) -> (() -> a1) -> Prelude.Bool -> a1
sumbool_rec left right s =
  case s of {
   Prelude.True -> left __;
   Prelude.False -> right __}

data Uint =
   Nil
 | D0 Uint
 | D1 Uint
 | D2 Uint
 | D3 Uint
 | D4 Uint
 | D5 Uint
 | D6 Uint
 | D7 Uint
 | D8 Uint
 | D9 Uint

data Signed_int =
   Pos Uint
 | Neg Uint

revapp :: Uint -> Uint -> Uint
revapp d d' =
  case d of {
   Nil -> d';
   D0 d0 -> revapp d0 (D0 d');
   D1 d0 -> revapp d0 (D1 d');
   D2 d0 -> revapp d0 (D2 d');
   D3 d0 -> revapp d0 (D3 d');
   D4 d0 -> revapp d0 (D4 d');
   D5 d0 -> revapp d0 (D5 d');
   D6 d0 -> revapp d0 (D6 d');
   D7 d0 -> revapp d0 (D7 d');
   D8 d0 -> revapp d0 (D8 d');
   D9 d0 -> revapp d0 (D9 d')}

rev :: Uint -> Uint
rev d =
  revapp d Nil

double :: Uint -> Uint
double d =
  case d of {
   Nil -> Nil;
   D0 d0 -> D0 (double d0);
   D1 d0 -> D2 (double d0);
   D2 d0 -> D4 (double d0);
   D3 d0 -> D6 (double d0);
   D4 d0 -> D8 (double d0);
   D5 d0 -> D0 (succ_double d0);
   D6 d0 -> D2 (succ_double d0);
   D7 d0 -> D4 (succ_double d0);
   D8 d0 -> D6 (succ_double d0);
   D9 d0 -> D8 (succ_double d0)}

succ_double :: Uint -> Uint
succ_double d =
  case d of {
   Nil -> D1 Nil;
   D0 d0 -> D1 (double d0);
   D1 d0 -> D3 (double d0);
   D2 d0 -> D5 (double d0);
   D3 d0 -> D7 (double d0);
   D4 d0 -> D9 (double d0);
   D5 d0 -> D1 (succ_double d0);
   D6 d0 -> D3 (succ_double d0);
   D7 d0 -> D5 (succ_double d0);
   D8 d0 -> D7 (succ_double d0);
   D9 d0 -> D9 (succ_double d0)}

pred :: Prelude.Integer -> Prelude.Integer
pred = (\n -> Prelude.max 0 (Prelude.pred n))

sub :: Prelude.Integer -> Prelude.Integer -> Prelude.Integer
sub = (\n m -> Prelude.max 0 (n Prelude.- m))

positive_rec :: (Prelude.Integer -> a1 -> a1) -> (Prelude.Integer -> a1 ->
                a1) -> a1 -> Prelude.Integer -> a1
positive_rec xI xO xH p =
  (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
    (\p0 -> xI p0 (positive_rec xI xO xH p0))
    (\p0 -> xO p0 (positive_rec xI xO xH p0))
    (\_ -> xH)
    p

data N =
   N0
 | Npos Prelude.Integer

n_rec :: a1 -> (Prelude.Integer -> a1) -> N -> a1
n_rec n0 npos n =
  case n of {
   N0 -> n0;
   Npos p -> npos p}

compose :: (a2 -> a3) -> (a1 -> a2) -> a1 -> a3
compose g f x =
  g (f x)

ltb :: Prelude.Integer -> Prelude.Integer -> Prelude.Bool
ltb n m =
  (Prelude.<=) (Prelude.succ n) m

succ :: Prelude.Integer -> Prelude.Integer
succ x =
  (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
    (\p -> (\x -> 2 Prelude.* x) (succ p))
    (\p -> (\x -> 2 Prelude.* x Prelude.+ 1) p)
    (\_ -> (\x -> 2 Prelude.* x) 1)
    x

add :: Prelude.Integer -> Prelude.Integer -> Prelude.Integer
add x y =
  (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
    (\p ->
    (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
      (\q -> (\x -> 2 Prelude.* x) (add_carry p q))
      (\q -> (\x -> 2 Prelude.* x Prelude.+ 1) (add p q))
      (\_ -> (\x -> 2 Prelude.* x) (succ p))
      y)
    (\p ->
    (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
      (\q -> (\x -> 2 Prelude.* x Prelude.+ 1) (add p q))
      (\q -> (\x -> 2 Prelude.* x) (add p q))
      (\_ -> (\x -> 2 Prelude.* x Prelude.+ 1) p)
      y)
    (\_ ->
    (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
      (\q -> (\x -> 2 Prelude.* x) (succ q))
      (\q -> (\x -> 2 Prelude.* x Prelude.+ 1) q)
      (\_ -> (\x -> 2 Prelude.* x) 1)
      y)
    x

add_carry :: Prelude.Integer -> Prelude.Integer -> Prelude.Integer
add_carry x y =
  (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
    (\p ->
    (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
      (\q -> (\x -> 2 Prelude.* x Prelude.+ 1) (add_carry p q))
      (\q -> (\x -> 2 Prelude.* x) (add_carry p q))
      (\_ -> (\x -> 2 Prelude.* x Prelude.+ 1) (succ p))
      y)
    (\p ->
    (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
      (\q -> (\x -> 2 Prelude.* x) (add_carry p q))
      (\q -> (\x -> 2 Prelude.* x Prelude.+ 1) (add p q))
      (\_ -> (\x -> 2 Prelude.* x) (succ p))
      y)
    (\_ ->
    (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
      (\q -> (\x -> 2 Prelude.* x Prelude.+ 1) (succ q))
      (\q -> (\x -> 2 Prelude.* x) (succ q))
      (\_ -> (\x -> 2 Prelude.* x Prelude.+ 1) 1)
      y)
    x

pred_double :: Prelude.Integer -> Prelude.Integer
pred_double x =
  (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
    (\p -> (\x -> 2 Prelude.* x Prelude.+ 1) ((\x -> 2 Prelude.* x) p))
    (\p -> (\x -> 2 Prelude.* x Prelude.+ 1) (pred_double p))
    (\_ -> 1)
    x

pred_N :: Prelude.Integer -> N
pred_N x =
  (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
    (\p -> Npos ((\x -> 2 Prelude.* x) p))
    (\p -> Npos (pred_double p))
    (\_ -> N0)
    x

data Mask =
   IsNul
 | IsPos Prelude.Integer
 | IsNeg

succ_double_mask :: Mask -> Mask
succ_double_mask x =
  case x of {
   IsNul -> IsPos 1;
   IsPos p -> IsPos ((\x -> 2 Prelude.* x Prelude.+ 1) p);
   IsNeg -> IsNeg}

double_mask :: Mask -> Mask
double_mask x =
  case x of {
   IsPos p -> IsPos ((\x -> 2 Prelude.* x) p);
   x0 -> x0}

double_pred_mask :: Prelude.Integer -> Mask
double_pred_mask x =
  (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
    (\p -> IsPos ((\x -> 2 Prelude.* x) ((\x -> 2 Prelude.* x) p)))
    (\p -> IsPos ((\x -> 2 Prelude.* x) (pred_double p)))
    (\_ -> IsNul)
    x

sub_mask :: Prelude.Integer -> Prelude.Integer -> Mask
sub_mask x y =
  (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
    (\p ->
    (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
      (\q -> double_mask (sub_mask p q))
      (\q -> succ_double_mask (sub_mask p q))
      (\_ -> IsPos ((\x -> 2 Prelude.* x) p))
      y)
    (\p ->
    (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
      (\q -> succ_double_mask (sub_mask_carry p q))
      (\q -> double_mask (sub_mask p q))
      (\_ -> IsPos (pred_double p))
      y)
    (\_ ->
    (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
      (\_ -> IsNeg)
      (\_ -> IsNeg)
      (\_ -> IsNul)
      y)
    x

sub_mask_carry :: Prelude.Integer -> Prelude.Integer -> Mask
sub_mask_carry x y =
  (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
    (\p ->
    (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
      (\q -> succ_double_mask (sub_mask_carry p q))
      (\q -> double_mask (sub_mask p q))
      (\_ -> IsPos (pred_double p))
      y)
    (\p ->
    (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
      (\q -> double_mask (sub_mask_carry p q))
      (\q -> succ_double_mask (sub_mask_carry p q))
      (\_ -> double_pred_mask p)
      y)
    (\_ -> IsNeg)
    x

mul :: Prelude.Integer -> Prelude.Integer -> Prelude.Integer
mul x y =
  (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
    (\p -> add y ((\x -> 2 Prelude.* x) (mul p y)))
    (\p -> (\x -> 2 Prelude.* x) (mul p y))
    (\_ -> y)
    x

iter :: (a1 -> a1) -> a1 -> Prelude.Integer -> a1
iter f x n =
  (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
    (\n' -> f (iter f (iter f x n') n'))
    (\n' -> iter f (iter f x n') n')
    (\_ -> f x)
    n

div2 :: Prelude.Integer -> Prelude.Integer
div2 p =
  (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
    (\p0 -> p0)
    (\p0 -> p0)
    (\_ -> 1)
    p

div2_up :: Prelude.Integer -> Prelude.Integer
div2_up p =
  (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
    (\p0 -> succ p0)
    (\p0 -> p0)
    (\_ -> 1)
    p

compare_cont :: Comparison -> Prelude.Integer -> Prelude.Integer ->
                Comparison
compare_cont r x y =
  (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
    (\p ->
    (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
      (\q -> compare_cont r p q)
      (\q -> compare_cont Gt p q)
      (\_ -> Gt)
      y)
    (\p ->
    (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
      (\q -> compare_cont Lt p q)
      (\q -> compare_cont r p q)
      (\_ -> Gt)
      y)
    (\_ ->
    (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
      (\_ -> Lt)
      (\_ -> Lt)
      (\_ -> r)
      y)
    x

compare :: Prelude.Integer -> Prelude.Integer -> Comparison
compare =
  compare_cont Eq

eqb :: Prelude.Integer -> Prelude.Integer -> Prelude.Bool
eqb p q =
  (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
    (\p0 ->
    (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
      (\q0 -> eqb p0 q0)
      (\_ -> Prelude.False)
      (\_ -> Prelude.False)
      q)
    (\p0 ->
    (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
      (\_ -> Prelude.False)
      (\q0 -> eqb p0 q0)
      (\_ -> Prelude.False)
      q)
    (\_ ->
    (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
      (\_ -> Prelude.False)
      (\_ -> Prelude.False)
      (\_ -> Prelude.True)
      q)
    p

nsucc_double :: N -> N
nsucc_double x =
  case x of {
   N0 -> Npos 1;
   Npos p -> Npos ((\x -> 2 Prelude.* x Prelude.+ 1) p)}

ndouble :: N -> N
ndouble n =
  case n of {
   N0 -> N0;
   Npos p -> Npos ((\x -> 2 Prelude.* x) p)}

lor :: Prelude.Integer -> Prelude.Integer -> Prelude.Integer
lor p q =
  (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
    (\p0 ->
    (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
      (\q0 -> (\x -> 2 Prelude.* x Prelude.+ 1) (lor p0 q0))
      (\q0 -> (\x -> 2 Prelude.* x Prelude.+ 1) (lor p0 q0))
      (\_ -> p)
      q)
    (\p0 ->
    (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
      (\q0 -> (\x -> 2 Prelude.* x Prelude.+ 1) (lor p0 q0))
      (\q0 -> (\x -> 2 Prelude.* x) (lor p0 q0))
      (\_ -> (\x -> 2 Prelude.* x Prelude.+ 1) p0)
      q)
    (\_ ->
    (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
      (\_ -> q)
      (\q0 -> (\x -> 2 Prelude.* x Prelude.+ 1) q0)
      (\_ -> q)
      q)
    p

land :: Prelude.Integer -> Prelude.Integer -> N
land p q =
  (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
    (\p0 ->
    (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
      (\q0 -> nsucc_double (land p0 q0))
      (\q0 -> ndouble (land p0 q0))
      (\_ -> Npos 1)
      q)
    (\p0 ->
    (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
      (\q0 -> ndouble (land p0 q0))
      (\q0 -> ndouble (land p0 q0))
      (\_ -> N0)
      q)
    (\_ ->
    (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
      (\_ -> Npos 1)
      (\_ -> N0)
      (\_ -> Npos 1)
      q)
    p

ldiff :: Prelude.Integer -> Prelude.Integer -> N
ldiff p q =
  (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
    (\p0 ->
    (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
      (\q0 -> ndouble (ldiff p0 q0))
      (\q0 -> nsucc_double (ldiff p0 q0))
      (\_ -> Npos ((\x -> 2 Prelude.* x) p0))
      q)
    (\p0 ->
    (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
      (\q0 -> ndouble (ldiff p0 q0))
      (\q0 -> ndouble (ldiff p0 q0))
      (\_ -> Npos p)
      q)
    (\_ ->
    (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
      (\_ -> N0)
      (\_ -> Npos 1)
      (\_ -> N0)
      q)
    p

lxor :: Prelude.Integer -> Prelude.Integer -> N
lxor p q =
  (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
    (\p0 ->
    (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
      (\q0 -> ndouble (lxor p0 q0))
      (\q0 -> nsucc_double (lxor p0 q0))
      (\_ -> Npos ((\x -> 2 Prelude.* x) p0))
      q)
    (\p0 ->
    (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
      (\q0 -> nsucc_double (lxor p0 q0))
      (\q0 -> ndouble (lxor p0 q0))
      (\_ -> Npos ((\x -> 2 Prelude.* x Prelude.+ 1) p0))
      q)
    (\_ ->
    (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
      (\q0 -> Npos ((\x -> 2 Prelude.* x) q0))
      (\q0 -> Npos ((\x -> 2 Prelude.* x Prelude.+ 1) q0))
      (\_ -> N0)
      q)
    p

iter_op :: (a1 -> a1 -> a1) -> Prelude.Integer -> a1 -> a1
iter_op op p a =
  (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
    (\p0 -> op a (iter_op op p0 (op a a)))
    (\p0 -> iter_op op p0 (op a a))
    (\_ -> a)
    p

to_nat :: Prelude.Integer -> Prelude.Integer
to_nat x =
  iter_op (Prelude.+) x (Prelude.succ 0)

of_succ_nat :: Prelude.Integer -> Prelude.Integer
of_succ_nat n =
  (\fO fS n -> if n Prelude.== 0 then fO () else fS (n Prelude.- 1))
    (\_ -> 1)
    (\x -> succ (of_succ_nat x))
    n

add_carry0 :: Prelude.Integer -> Prelude.Integer -> Prelude.Integer
add_carry0 x y =
  (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
    (\p ->
    (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
      (\q -> (\x -> 2 Prelude.* x Prelude.+ 1) (add_carry0 p q))
      (\q -> (\x -> 2 Prelude.* x) (add_carry0 p q))
      (\_ -> (\x -> 2 Prelude.* x Prelude.+ 1) ((Prelude.+ 1) p))
      y)
    (\p ->
    (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
      (\q -> (\x -> 2 Prelude.* x) (add_carry0 p q))
      (\q -> (\x -> 2 Prelude.* x Prelude.+ 1) ((Prelude.+) p q))
      (\_ -> (\x -> 2 Prelude.* x) ((Prelude.+ 1) p))
      y)
    (\_ ->
    (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
      (\q -> (\x -> 2 Prelude.* x Prelude.+ 1) ((Prelude.+ 1) q))
      (\q -> (\x -> 2 Prelude.* x) ((Prelude.+ 1) q))
      (\_ -> (\x -> 2 Prelude.* x Prelude.+ 1) 1)
      y)
    x

pred_double0 :: Prelude.Integer -> Prelude.Integer
pred_double0 x =
  (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
    (\p -> (\x -> 2 Prelude.* x Prelude.+ 1) ((\x -> 2 Prelude.* x) p))
    (\p -> (\x -> 2 Prelude.* x Prelude.+ 1) (pred_double0 p))
    (\_ -> 1)
    x

mul0 :: Prelude.Integer -> Prelude.Integer -> Prelude.Integer
mul0 x y =
  (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
    (\p -> (Prelude.+) y ((\x -> 2 Prelude.* x) (mul0 p y)))
    (\p -> (\x -> 2 Prelude.* x) (mul0 p y))
    (\_ -> y)
    x

iter0 :: (a1 -> a1) -> a1 -> Prelude.Integer -> a1
iter0 f x n =
  (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
    (\n' -> f (iter0 f (iter0 f x n') n'))
    (\n' -> iter0 f (iter0 f x n') n')
    (\_ -> f x)
    n

iter_op0 :: (a1 -> a1 -> a1) -> Prelude.Integer -> a1 -> a1
iter_op0 op p a =
  (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
    (\p0 -> op a (iter_op0 op p0 (op a a)))
    (\p0 -> iter_op0 op p0 (op a a))
    (\_ -> a)
    p

to_nat0 :: Prelude.Integer -> Prelude.Integer
to_nat0 x =
  iter_op0 (Prelude.+) x (Prelude.succ 0)

pred0 :: Prelude.Integer -> Prelude.Integer
pred0 x =
  (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
    (\p -> (\x -> 2 Prelude.* x) p)
    (\p -> pred_double0 p)
    (\_ -> 1)
    x

size :: Prelude.Integer -> Prelude.Integer
size p =
  (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
    (\p0 -> (Prelude.+ 1) (size p0))
    (\p0 -> (Prelude.+ 1) (size p0))
    (\_ -> 1)
    p

to_little_uint :: Prelude.Integer -> Uint
to_little_uint p =
  (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
    (\p0 -> succ_double (to_little_uint p0))
    (\p0 -> double (to_little_uint p0))
    (\_ -> D1 Nil)
    p

to_uint :: Prelude.Integer -> Uint
to_uint p =
  rev (to_little_uint p)

eq_dec :: Prelude.Integer -> Prelude.Integer -> Prelude.Bool
eq_dec x y =
  positive_rec (\_ x0 x1 ->
    (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
      (\p ->
      sumbool_rec (\_ -> Prelude.True) (\_ -> Prelude.False) (x0 p))
      (\_ -> Prelude.False)
      (\_ -> Prelude.False)
      x1)
    (\_ x0 x1 ->
    (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
      (\_ -> Prelude.False)
      (\p ->
      sumbool_rec (\_ -> Prelude.True) (\_ -> Prelude.False) (x0 p))
      (\_ -> Prelude.False)
      x1)
    (\x0 ->
    (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
      (\_ -> Prelude.False)
      (\_ -> Prelude.False)
      (\_ -> Prelude.True)
      x0)
    x y

succ_double0 :: N -> N
succ_double0 x =
  case x of {
   N0 -> Npos 1;
   Npos p -> Npos ((\x -> 2 Prelude.* x Prelude.+ 1) p)}

double0 :: N -> N
double0 n =
  case n of {
   N0 -> N0;
   Npos p -> Npos ((\x -> 2 Prelude.* x) p)}

succ_pos :: N -> Prelude.Integer
succ_pos n =
  case n of {
   N0 -> 1;
   Npos p -> succ p}

sub0 :: N -> N -> N
sub0 n m =
  case n of {
   N0 -> N0;
   Npos n' ->
    case m of {
     N0 -> n;
     Npos m' -> case sub_mask n' m' of {
                 IsPos p -> Npos p;
                 _ -> N0}}}

compare0 :: N -> N -> Comparison
compare0 n m =
  case n of {
   N0 -> case m of {
          N0 -> Eq;
          Npos _ -> Lt};
   Npos n' -> case m of {
               N0 -> Gt;
               Npos m' -> compare n' m'}}

leb :: N -> N -> Prelude.Bool
leb x y =
  case compare0 x y of {
   Gt -> Prelude.False;
   _ -> Prelude.True}

pos_div_eucl :: Prelude.Integer -> N -> (,) N N
pos_div_eucl a b =
  (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
    (\a' ->
    case pos_div_eucl a' b of {
     (,) q r ->
      let {r' = succ_double0 r} in
      case leb b r' of {
       Prelude.True -> (,) (succ_double0 q) (sub0 r' b);
       Prelude.False -> (,) (double0 q) r'}})
    (\a' ->
    case pos_div_eucl a' b of {
     (,) q r ->
      let {r' = double0 r} in
      case leb b r' of {
       Prelude.True -> (,) (succ_double0 q) (sub0 r' b);
       Prelude.False -> (,) (double0 q) r'}})
    (\_ ->
    case b of {
     N0 -> (,) N0 (Npos 1);
     Npos p ->
      (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
        (\_ -> (,) N0 (Npos 1))
        (\_ -> (,) N0 (Npos 1))
        (\_ -> (,) (Npos 1) N0)
        p})
    a

lor0 :: N -> N -> N
lor0 n m =
  case n of {
   N0 -> m;
   Npos p -> case m of {
              N0 -> n;
              Npos q -> Npos (lor p q)}}

land0 :: N -> N -> N
land0 n m =
  case n of {
   N0 -> N0;
   Npos p -> case m of {
              N0 -> N0;
              Npos q -> land p q}}

ldiff0 :: N -> N -> N
ldiff0 n m =
  case n of {
   N0 -> N0;
   Npos p -> case m of {
              N0 -> n;
              Npos q -> ldiff p q}}

lxor0 :: N -> N -> N
lxor0 n m =
  case n of {
   N0 -> m;
   Npos p -> case m of {
              N0 -> n;
              Npos q -> lxor p q}}

succ_double1 :: N -> N
succ_double1 x =
  case x of {
   N0 -> Npos 1;
   Npos p -> Npos ((\x -> 2 Prelude.* x Prelude.+ 1) p)}

double1 :: N -> N
double1 n =
  case n of {
   N0 -> N0;
   Npos p -> Npos ((\x -> 2 Prelude.* x) p)}

sub1 :: N -> N -> N
sub1 n m =
  case n of {
   N0 -> N0;
   Npos n' ->
    case m of {
     N0 -> n;
     Npos m' -> case sub_mask n' m' of {
                 IsPos p -> Npos p;
                 _ -> N0}}}

compare1 :: N -> N -> Comparison
compare1 n m =
  case n of {
   N0 -> case m of {
          N0 -> Eq;
          Npos _ -> Lt};
   Npos n' -> case m of {
               N0 -> Gt;
               Npos m' -> compare n' m'}}

leb0 :: N -> N -> Prelude.Bool
leb0 x y =
  case compare1 x y of {
   Gt -> Prelude.False;
   _ -> Prelude.True}

pos_div_eucl0 :: Prelude.Integer -> N -> (,) N N
pos_div_eucl0 a b =
  (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
    (\a' ->
    case pos_div_eucl0 a' b of {
     (,) q r ->
      let {r' = succ_double1 r} in
      case leb0 b r' of {
       Prelude.True -> (,) (succ_double1 q) (sub1 r' b);
       Prelude.False -> (,) (double1 q) r'}})
    (\a' ->
    case pos_div_eucl0 a' b of {
     (,) q r ->
      let {r' = double1 r} in
      case leb0 b r' of {
       Prelude.True -> (,) (succ_double1 q) (sub1 r' b);
       Prelude.False -> (,) (double1 q) r'}})
    (\_ ->
    case b of {
     N0 -> (,) N0 (Npos 1);
     Npos p ->
      (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
        (\_ -> (,) N0 (Npos 1))
        (\_ -> (,) N0 (Npos 1))
        (\_ -> (,) (Npos 1) N0)
        p})
    a

add0 :: N -> N -> N
add0 n m =
  case n of {
   N0 -> m;
   Npos p -> case m of {
              N0 -> n;
              Npos q -> Npos ((Prelude.+) p q)}}

mul1 :: N -> N -> N
mul1 n m =
  case n of {
   N0 -> N0;
   Npos p -> case m of {
              N0 -> N0;
              Npos q -> Npos (mul0 p q)}}

eqb0 :: N -> N -> Prelude.Bool
eqb0 n m =
  case n of {
   N0 -> case m of {
          N0 -> Prelude.True;
          Npos _ -> Prelude.False};
   Npos p -> case m of {
              N0 -> Prelude.False;
              Npos q -> eqb p q}}

ltb0 :: N -> N -> Prelude.Bool
ltb0 x y =
  case compare1 x y of {
   Lt -> Prelude.True;
   _ -> Prelude.False}

min :: N -> N -> N
min n n' =
  case compare1 n n' of {
   Gt -> n';
   _ -> n}

div_eucl :: N -> N -> (,) N N
div_eucl a b =
  case a of {
   N0 -> (,) N0 N0;
   Npos na -> case b of {
               N0 -> (,) N0 a;
               Npos _ -> pos_div_eucl0 na b}}

div :: N -> N -> N
div a b =
  Prelude.fst (div_eucl a b)

modulo :: N -> N -> N
modulo a b =
  Prelude.snd (div_eucl a b)

to_nat1 :: N -> Prelude.Integer
to_nat1 a =
  case a of {
   N0 -> 0;
   Npos p -> to_nat p}

of_nat :: Prelude.Integer -> N
of_nat n =
  (\fO fS n -> if n Prelude.== 0 then fO () else fS (n Prelude.- 1))
    (\_ -> N0)
    (\n' -> Npos (of_succ_nat n'))
    n

eq_dec0 :: N -> N -> Prelude.Bool
eq_dec0 n m =
  n_rec (\x -> case x of {
                N0 -> Prelude.True;
                Npos _ -> Prelude.False})
    (\p x ->
    case x of {
     N0 -> Prelude.False;
     Npos p0 ->
      sumbool_rec (\_ -> Prelude.True) (\_ -> Prelude.False) (eq_dec p p0)})
    n m

double2 :: Prelude.Integer -> Prelude.Integer
double2 x =
  (\fO fP fN n -> if n Prelude.== 0 then fO () else
                   if n Prelude.> 0 then fP n else
                   fN (Prelude.negate n))
    (\_ -> 0)
    (\p -> (\x -> x) ((\x -> 2 Prelude.* x) p))
    (\p -> Prelude.negate ((\x -> 2 Prelude.* x) p))
    x

succ_double2 :: Prelude.Integer -> Prelude.Integer
succ_double2 x =
  (\fO fP fN n -> if n Prelude.== 0 then fO () else
                   if n Prelude.> 0 then fP n else
                   fN (Prelude.negate n))
    (\_ -> (\x -> x) 1)
    (\p -> (\x -> x) ((\x -> 2 Prelude.* x Prelude.+ 1) p))
    (\p -> Prelude.negate (pred_double p))
    x

pred_double1 :: Prelude.Integer -> Prelude.Integer
pred_double1 x =
  (\fO fP fN n -> if n Prelude.== 0 then fO () else
                   if n Prelude.> 0 then fP n else
                   fN (Prelude.negate n))
    (\_ -> Prelude.negate 1)
    (\p -> (\x -> x) (pred_double p))
    (\p -> Prelude.negate ((\x -> 2 Prelude.* x Prelude.+ 1) p))
    x

pos_sub :: Prelude.Integer -> Prelude.Integer -> Prelude.Integer
pos_sub x y =
  (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
    (\p ->
    (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
      (\q -> double2 (pos_sub p q))
      (\q -> succ_double2 (pos_sub p q))
      (\_ -> (\x -> x) ((\x -> 2 Prelude.* x) p))
      y)
    (\p ->
    (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
      (\q -> pred_double1 (pos_sub p q))
      (\q -> double2 (pos_sub p q))
      (\_ -> (\x -> x) (pred_double p))
      y)
    (\_ ->
    (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
      (\q -> Prelude.negate ((\x -> 2 Prelude.* x) q))
      (\q -> Prelude.negate (pred_double q))
      (\_ -> 0)
      y)
    x

opp :: Prelude.Integer -> Prelude.Integer
opp x =
  (\fO fP fN n -> if n Prelude.== 0 then fO () else
                   if n Prelude.> 0 then fP n else
                   fN (Prelude.negate n))
    (\_ -> 0)
    (\x0 -> Prelude.negate x0)
    (\x0 -> (\x -> x) x0)
    x

pow_pos :: Prelude.Integer -> Prelude.Integer -> Prelude.Integer
pow_pos z =
  iter ((Prelude.*) z) ((\x -> x) 1)

pow :: Prelude.Integer -> Prelude.Integer -> Prelude.Integer
pow x y =
  (\fO fP fN n -> if n Prelude.== 0 then fO () else
                   if n Prelude.> 0 then fP n else
                   fN (Prelude.negate n))
    (\_ -> (\x -> x) 1)
    (\p -> pow_pos x p)
    (\_ -> 0)
    y

compare2 :: Prelude.Integer -> Prelude.Integer -> Comparison
compare2 x y =
  (\fO fP fN n -> if n Prelude.== 0 then fO () else
                   if n Prelude.> 0 then fP n else
                   fN (Prelude.negate n))
    (\_ ->
    (\fO fP fN n -> if n Prelude.== 0 then fO () else
                   if n Prelude.> 0 then fP n else
                   fN (Prelude.negate n))
      (\_ -> Eq)
      (\_ -> Lt)
      (\_ -> Gt)
      y)
    (\x' ->
    (\fO fP fN n -> if n Prelude.== 0 then fO () else
                   if n Prelude.> 0 then fP n else
                   fN (Prelude.negate n))
      (\_ -> Gt)
      (\y' -> compare x' y')
      (\_ -> Gt)
      y)
    (\x' ->
    (\fO fP fN n -> if n Prelude.== 0 then fO () else
                   if n Prelude.> 0 then fP n else
                   fN (Prelude.negate n))
      (\_ -> Lt)
      (\_ -> Lt)
      (\y' -> compOpp (compare x' y'))
      y)
    x

leb1 :: Prelude.Integer -> Prelude.Integer -> Prelude.Bool
leb1 x y =
  case compare2 x y of {
   Gt -> Prelude.False;
   _ -> Prelude.True}

ltb1 :: Prelude.Integer -> Prelude.Integer -> Prelude.Bool
ltb1 x y =
  case compare2 x y of {
   Lt -> Prelude.True;
   _ -> Prelude.False}

eqb1 :: Prelude.Integer -> Prelude.Integer -> Prelude.Bool
eqb1 x y =
  (\fO fP fN n -> if n Prelude.== 0 then fO () else
                   if n Prelude.> 0 then fP n else
                   fN (Prelude.negate n))
    (\_ ->
    (\fO fP fN n -> if n Prelude.== 0 then fO () else
                   if n Prelude.> 0 then fP n else
                   fN (Prelude.negate n))
      (\_ -> Prelude.True)
      (\_ -> Prelude.False)
      (\_ -> Prelude.False)
      y)
    (\p ->
    (\fO fP fN n -> if n Prelude.== 0 then fO () else
                   if n Prelude.> 0 then fP n else
                   fN (Prelude.negate n))
      (\_ -> Prelude.False)
      (\q -> eqb p q)
      (\_ -> Prelude.False)
      y)
    (\p ->
    (\fO fP fN n -> if n Prelude.== 0 then fO () else
                   if n Prelude.> 0 then fP n else
                   fN (Prelude.negate n))
      (\_ -> Prelude.False)
      (\_ -> Prelude.False)
      (\q -> eqb p q)
      y)
    x

to_nat2 :: Prelude.Integer -> Prelude.Integer
to_nat2 z =
  (\fO fP fN n -> if n Prelude.== 0 then fO () else
                   if n Prelude.> 0 then fP n else
                   fN (Prelude.negate n))
    (\_ -> 0)
    (\p -> to_nat p)
    (\_ -> 0)
    z

of_nat0 :: Prelude.Integer -> Prelude.Integer
of_nat0 n =
  (\fO fS n -> if n Prelude.== 0 then fO () else fS (n Prelude.- 1))
    (\_ -> 0)
    (\n0 -> (\x -> x) (of_succ_nat n0))
    n

of_N :: N -> Prelude.Integer
of_N n =
  case n of {
   N0 -> 0;
   Npos p -> (\x -> x) p}

pos_div_eucl1 :: Prelude.Integer -> Prelude.Integer -> (,) Prelude.Integer
                 Prelude.Integer
pos_div_eucl1 a b =
  (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
    (\a' ->
    case pos_div_eucl1 a' b of {
     (,) q r ->
      let {
       r' = (Prelude.+) ((Prelude.*) ((\x -> x) ((\x -> 2 Prelude.* x) 1)) r)
              ((\x -> x) 1)}
      in
      case ltb1 r' b of {
       Prelude.True -> (,)
        ((Prelude.*) ((\x -> x) ((\x -> 2 Prelude.* x) 1)) q) r';
       Prelude.False -> (,)
        ((Prelude.+) ((Prelude.*) ((\x -> x) ((\x -> 2 Prelude.* x) 1)) q)
          ((\x -> x) 1))
        ((Prelude.-) r' b)}})
    (\a' ->
    case pos_div_eucl1 a' b of {
     (,) q r ->
      let {r' = (Prelude.*) ((\x -> x) ((\x -> 2 Prelude.* x) 1)) r} in
      case ltb1 r' b of {
       Prelude.True -> (,)
        ((Prelude.*) ((\x -> x) ((\x -> 2 Prelude.* x) 1)) q) r';
       Prelude.False -> (,)
        ((Prelude.+) ((Prelude.*) ((\x -> x) ((\x -> 2 Prelude.* x) 1)) q)
          ((\x -> x) 1))
        ((Prelude.-) r' b)}})
    (\_ ->
    case leb1 ((\x -> x) ((\x -> 2 Prelude.* x) 1)) b of {
     Prelude.True -> (,) 0 ((\x -> x) 1);
     Prelude.False -> (,) ((\x -> x) 1) 0})
    a

div_eucl0 :: Prelude.Integer -> Prelude.Integer -> (,) Prelude.Integer
             Prelude.Integer
div_eucl0 a b =
  (\fO fP fN n -> if n Prelude.== 0 then fO () else
                   if n Prelude.> 0 then fP n else
                   fN (Prelude.negate n))
    (\_ -> (,) 0 0)
    (\a' ->
    (\fO fP fN n -> if n Prelude.== 0 then fO () else
                   if n Prelude.> 0 then fP n else
                   fN (Prelude.negate n))
      (\_ -> (,) 0 a)
      (\_ -> pos_div_eucl1 a' b)
      (\b' ->
      case pos_div_eucl1 a' ((\x -> x) b') of {
       (,) q r ->
        (\fO fP fN n -> if n Prelude.== 0 then fO () else
                   if n Prelude.> 0 then fP n else
                   fN (Prelude.negate n))
          (\_ -> (,) (opp q) 0)
          (\_ -> (,) (opp ((Prelude.+) q ((\x -> x) 1)))
          ((Prelude.+) b r))
          (\_ -> (,) (opp ((Prelude.+) q ((\x -> x) 1))) ((Prelude.+) b r))
          r})
      b)
    (\a' ->
    (\fO fP fN n -> if n Prelude.== 0 then fO () else
                   if n Prelude.> 0 then fP n else
                   fN (Prelude.negate n))
      (\_ -> (,) 0 a)
      (\_ ->
      case pos_div_eucl1 a' b of {
       (,) q r ->
        (\fO fP fN n -> if n Prelude.== 0 then fO () else
                   if n Prelude.> 0 then fP n else
                   fN (Prelude.negate n))
          (\_ -> (,) (opp q) 0)
          (\_ -> (,) (opp ((Prelude.+) q ((\x -> x) 1)))
          ((Prelude.-) b r))
          (\_ -> (,) (opp ((Prelude.+) q ((\x -> x) 1))) ((Prelude.-) b r))
          r})
      (\b' ->
      case pos_div_eucl1 a' ((\x -> x) b') of {
       (,) q r -> (,) q (opp r)})
      b)
    a

div0 :: Prelude.Integer -> Prelude.Integer -> Prelude.Integer
div0 = (\n m -> if m Prelude.== 0 then 0 else Prelude.div n m)

modulo0 :: Prelude.Integer -> Prelude.Integer -> Prelude.Integer
modulo0 = (\n m -> if m Prelude.== 0 then n else Prelude.mod n m)

quotrem :: Prelude.Integer -> Prelude.Integer -> (,) Prelude.Integer
           Prelude.Integer
quotrem a b =
  (\fO fP fN n -> if n Prelude.== 0 then fO () else
                   if n Prelude.> 0 then fP n else
                   fN (Prelude.negate n))
    (\_ -> (,) 0 0)
    (\a0 ->
    (\fO fP fN n -> if n Prelude.== 0 then fO () else
                   if n Prelude.> 0 then fP n else
                   fN (Prelude.negate n))
      (\_ -> (,) 0 a)
      (\b0 ->
      case pos_div_eucl a0 (Npos b0) of {
       (,) q r -> (,) (of_N q) (of_N r)})
      (\b0 ->
      case pos_div_eucl a0 (Npos b0) of {
       (,) q r -> (,) (opp (of_N q)) (of_N r)})
      b)
    (\a0 ->
    (\fO fP fN n -> if n Prelude.== 0 then fO () else
                   if n Prelude.> 0 then fP n else
                   fN (Prelude.negate n))
      (\_ -> (,) 0 a)
      (\b0 ->
      case pos_div_eucl a0 (Npos b0) of {
       (,) q r -> (,) (opp (of_N q)) (opp (of_N r))})
      (\b0 ->
      case pos_div_eucl a0 (Npos b0) of {
       (,) q r -> (,) (of_N q) (opp (of_N r))})
      b)
    a

quot :: Prelude.Integer -> Prelude.Integer -> Prelude.Integer
quot a b =
  Prelude.fst (quotrem a b)

rem :: Prelude.Integer -> Prelude.Integer -> Prelude.Integer
rem a b =
  Prelude.snd (quotrem a b)

div1 :: Prelude.Integer -> Prelude.Integer
div1 z =
  (\fO fP fN n -> if n Prelude.== 0 then fO () else
                   if n Prelude.> 0 then fP n else
                   fN (Prelude.negate n))
    (\_ -> 0)
    (\p ->
    (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
      (\_ -> (\x -> x) (div2 p))
      (\_ -> (\x -> x) (div2 p))
      (\_ -> 0)
      p)
    (\p -> Prelude.negate (div2_up p))
    z

shiftl :: Prelude.Integer -> Prelude.Integer -> Prelude.Integer
shiftl a n =
  (\fO fP fN n -> if n Prelude.== 0 then fO () else
                   if n Prelude.> 0 then fP n else
                   fN (Prelude.negate n))
    (\_ -> a)
    (\p ->
    iter ((Prelude.*) ((\x -> x) ((\x -> 2 Prelude.* x) 1))) a p)
    (\p -> iter div1 a p)
    n

shiftr :: Prelude.Integer -> Prelude.Integer -> Prelude.Integer
shiftr a n =
  shiftl a (opp n)

lor1 :: Prelude.Integer -> Prelude.Integer -> Prelude.Integer
lor1 a b =
  (\fO fP fN n -> if n Prelude.== 0 then fO () else
                   if n Prelude.> 0 then fP n else
                   fN (Prelude.negate n))
    (\_ -> b)
    (\a0 ->
    (\fO fP fN n -> if n Prelude.== 0 then fO () else
                   if n Prelude.> 0 then fP n else
                   fN (Prelude.negate n))
      (\_ -> a)
      (\b0 -> (\x -> x) (lor a0 b0))
      (\b0 -> Prelude.negate (succ_pos (ldiff0 (pred_N b0) (Npos a0))))
      b)
    (\a0 ->
    (\fO fP fN n -> if n Prelude.== 0 then fO () else
                   if n Prelude.> 0 then fP n else
                   fN (Prelude.negate n))
      (\_ -> a)
      (\b0 -> Prelude.negate
      (succ_pos (ldiff0 (pred_N a0) (Npos b0))))
      (\b0 -> Prelude.negate (succ_pos (land0 (pred_N a0) (pred_N b0))))
      b)
    a

land1 :: Prelude.Integer -> Prelude.Integer -> Prelude.Integer
land1 a b =
  (\fO fP fN n -> if n Prelude.== 0 then fO () else
                   if n Prelude.> 0 then fP n else
                   fN (Prelude.negate n))
    (\_ -> 0)
    (\a0 ->
    (\fO fP fN n -> if n Prelude.== 0 then fO () else
                   if n Prelude.> 0 then fP n else
                   fN (Prelude.negate n))
      (\_ -> 0)
      (\b0 -> of_N (land a0 b0))
      (\b0 -> of_N (ldiff0 (Npos a0) (pred_N b0)))
      b)
    (\a0 ->
    (\fO fP fN n -> if n Prelude.== 0 then fO () else
                   if n Prelude.> 0 then fP n else
                   fN (Prelude.negate n))
      (\_ -> 0)
      (\b0 -> of_N (ldiff0 (Npos b0) (pred_N a0)))
      (\b0 -> Prelude.negate (succ_pos (lor0 (pred_N a0) (pred_N b0))))
      b)
    a

lxor1 :: Prelude.Integer -> Prelude.Integer -> Prelude.Integer
lxor1 a b =
  (\fO fP fN n -> if n Prelude.== 0 then fO () else
                   if n Prelude.> 0 then fP n else
                   fN (Prelude.negate n))
    (\_ -> b)
    (\a0 ->
    (\fO fP fN n -> if n Prelude.== 0 then fO () else
                   if n Prelude.> 0 then fP n else
                   fN (Prelude.negate n))
      (\_ -> a)
      (\b0 -> of_N (lxor a0 b0))
      (\b0 -> Prelude.negate (succ_pos (lxor0 (Npos a0) (pred_N b0))))
      b)
    (\a0 ->
    (\fO fP fN n -> if n Prelude.== 0 then fO () else
                   if n Prelude.> 0 then fP n else
                   fN (Prelude.negate n))
      (\_ -> a)
      (\b0 -> Prelude.negate (succ_pos (lxor0 (pred_N a0) (Npos b0))))
      (\b0 -> of_N (lxor0 (pred_N a0) (pred_N b0)))
      b)
    a

pred1 :: Prelude.Integer -> Prelude.Integer
pred1 x =
  (Prelude.+) x (Prelude.negate 1)

abs :: Prelude.Integer -> Prelude.Integer
abs z =
  (\fO fP fN n -> if n Prelude.== 0 then fO () else
                   if n Prelude.> 0 then fP n else
                   fN (Prelude.negate n))
    (\_ -> 0)
    (\p -> (\x -> x) p)
    (\p -> (\x -> x) p)
    z

abs_N :: Prelude.Integer -> N
abs_N z =
  (\fO fP fN n -> if n Prelude.== 0 then fO () else
                   if n Prelude.> 0 then fP n else
                   fN (Prelude.negate n))
    (\_ -> N0)
    (\p -> Npos p)
    (\p -> Npos p)
    z

to_N :: Prelude.Integer -> N
to_N z =
  (\fO fP fN n -> if n Prelude.== 0 then fO () else
                   if n Prelude.> 0 then fP n else
                   fN (Prelude.negate n))
    (\_ -> N0)
    (\p -> Npos p)
    (\_ -> N0)
    z

to_int :: Prelude.Integer -> Signed_int
to_int n =
  (\fO fP fN n -> if n Prelude.== 0 then fO () else
                   if n Prelude.> 0 then fP n else
                   fN (Prelude.negate n))
    (\_ -> Pos (D0 Nil))
    (\p -> Pos (to_uint p))
    (\p -> Neg (to_uint p))
    n

iter1 :: Prelude.Integer -> (a1 -> a1) -> a1 -> a1
iter1 n f x =
  (\fO fP fN n -> if n Prelude.== 0 then fO () else
                   if n Prelude.> 0 then fP n else
                   fN (Prelude.negate n))
    (\_ -> x)
    (\p -> iter0 f x p)
    (\_ -> x)
    n

log2 :: Prelude.Integer -> Prelude.Integer
log2 z =
  (\fO fP fN n -> if n Prelude.== 0 then fO () else
                   if n Prelude.> 0 then fP n else
                   fN (Prelude.negate n))
    (\_ -> 0)
    (\p0 ->
    (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
      (\p -> (\x -> x) (size p))
      (\p -> (\x -> x) (size p))
      (\_ -> 0)
      p0)
    (\_ -> 0)
    z

lnot :: Prelude.Integer -> Prelude.Integer
lnot a =
  pred1 (opp a)

ones :: Prelude.Integer -> Prelude.Integer
ones n =
  pred1 (shiftl ((\x -> x) 1) n)

repeat :: a1 -> Prelude.Integer -> ([]) a1
repeat x n =
  (\fO fS n -> if n Prelude.== 0 then fO () else fS (n Prelude.- 1))
    (\_ -> ([]))
    (\k -> (:) x (repeat x k))
    n

nth :: Prelude.Integer -> (([]) a1) -> a1 -> a1
nth n l default0 =
  (\fO fS n -> if n Prelude.== 0 then fO () else fS (n Prelude.- 1))
    (\_ -> case l of {
            ([]) -> default0;
            (:) x _ -> x})
    (\m -> case l of {
            ([]) -> default0;
            (:) _ l' -> nth m l' default0})
    n

firstn :: Prelude.Integer -> (([]) a1) -> ([]) a1
firstn n l =
  (\fO fS n -> if n Prelude.== 0 then fO () else fS (n Prelude.- 1))
    (\_ -> ([]))
    (\n0 -> case l of {
             ([]) -> ([]);
             (:) a l0 -> (:) a (firstn n0 l0)})
    n

skipn :: Prelude.Integer -> (([]) a1) -> ([]) a1
skipn n l =
  (\fO fS n -> if n Prelude.== 0 then fO () else fS (n Prelude.- 1))
    (\_ -> l)
    (\n0 -> case l of {
             ([]) -> ([]);
             (:) _ l0 -> skipn n0 l0})
    n

nth_error :: (([]) a1) -> Prelude.Integer -> Prelude.Maybe a1
nth_error l n =
  (\fO fS n -> if n Prelude.== 0 then fO () else fS (n Prelude.- 1))
    (\_ ->
    case l of {
     ([]) -> Prelude.Nothing;
     (:) x _ -> Prelude.Just x})
    (\n0 ->
    case l of {
     ([]) -> Prelude.Nothing;
     (:) _ l' -> nth_error l' n0})
    n

rev0 :: (([]) a1) -> ([]) a1
rev0 l =
  case l of {
   ([]) -> ([]);
   (:) x l' -> (Prelude.++) (rev0 l') ((:) x ([]))}

rev_append :: (([]) a1) -> (([]) a1) -> ([]) a1
rev_append l l' =
  case l of {
   ([]) -> l';
   (:) a l0 -> rev_append l0 ((:) a l')}

list_eq_dec :: (a1 -> a1 -> Prelude.Bool) -> (([]) a1) -> (([]) a1) ->
               Prelude.Bool
list_eq_dec eq_dec4 l l' =
  list_rect (\x ->
    case x of {
     ([]) -> Prelude.True;
     (:) _ _ -> Prelude.False}) (\a _ x x0 ->
    case x0 of {
     ([]) -> Prelude.False;
     (:) a0 l0 ->
      sumbool_rec (\_ ->
        sumbool_rec (\_ -> Prelude.True) (\_ -> Prelude.False) (x l0)) (\_ ->
        Prelude.False) (eq_dec4 a a0)})
    l l'

fold_left :: (a1 -> a2 -> a1) -> (([]) a2) -> a1 -> a1
fold_left f l a0 =
  case l of {
   ([]) -> a0;
   (:) b l0 -> fold_left f l0 (f a0 b)}

existsb :: (a1 -> Prelude.Bool) -> (([]) a1) -> Prelude.Bool
existsb f l =
  case l of {
   ([]) -> Prelude.False;
   (:) a l0 -> (Prelude.||) (f a) (existsb f l0)}

filter :: (a1 -> Prelude.Bool) -> (([]) a1) -> ([]) a1
filter f l =
  case l of {
   ([]) -> ([]);
   (:) x l0 ->
    case f x of {
     Prelude.True -> (:) x (filter f l0);
     Prelude.False -> filter f l0}}

find :: (a1 -> Prelude.Bool) -> (([]) a1) -> Prelude.Maybe a1
find f l =
  case l of {
   ([]) -> Prelude.Nothing;
   (:) x tl ->
    case f x of {
     Prelude.True -> Prelude.Just x;
     Prelude.False -> find f tl}}

zero :: Prelude.Char
zero =
  '\000'

one :: Prelude.Char
one =
  '\001'

shift :: Prelude.Bool -> Prelude.Char -> Prelude.Char
shift c a =
  (\f a -> f (Data.Bits.testBit (Data.Char.ord a) 0)
              (Data.Bits.testBit (Data.Char.ord a) 1)
              (Data.Bits.testBit (Data.Char.ord a) 2)
              (Data.Bits.testBit (Data.Char.ord a) 3)
              (Data.Bits.testBit (Data.Char.ord a) 4)
              (Data.Bits.testBit (Data.Char.ord a) 5)
              (Data.Bits.testBit (Data.Char.ord a) 6)
              (Data.Bits.testBit (Data.Char.ord a) 7))
    (\a1 a2 a3 a4 a5 a6 a7 _ ->
    (\b0 b1 b2 b3 b4 b5 b6 b7 -> Data.Char.chr (
      (if b0 then Data.Bits.shiftL 1 0 else 0) Prelude.+
      (if b1 then Data.Bits.shiftL 1 1 else 0) Prelude.+
      (if b2 then Data.Bits.shiftL 1 2 else 0) Prelude.+
      (if b3 then Data.Bits.shiftL 1 3 else 0) Prelude.+
      (if b4 then Data.Bits.shiftL 1 4 else 0) Prelude.+
      (if b5 then Data.Bits.shiftL 1 5 else 0) Prelude.+
      (if b6 then Data.Bits.shiftL 1 6 else 0) Prelude.+
      (if b7 then Data.Bits.shiftL 1 7 else 0)))
    c a1 a2 a3 a4 a5 a6 a7)
    a

ascii_of_pos :: Prelude.Integer -> Prelude.Char
ascii_of_pos =
  let {
   loop n p =
     (\fO fS n -> if n Prelude.== 0 then fO () else fS (n Prelude.- 1))
       (\_ -> zero)
       (\n' ->
       (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
         (\p' -> shift Prelude.True (loop n' p'))
         (\p' -> shift Prelude.False (loop n' p'))
         (\_ -> one)
         p)
       n}
  in loop (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
       (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ 0))))))))

ascii_of_N :: N -> Prelude.Char
ascii_of_N n =
  case n of {
   N0 -> zero;
   Npos p -> ascii_of_pos p}

ascii_of_nat :: Prelude.Integer -> Prelude.Char
ascii_of_nat a =
  ascii_of_N (of_nat a)

n_of_digits :: (([]) Prelude.Bool) -> N
n_of_digits l =
  case l of {
   ([]) -> N0;
   (:) b l' ->
    add0 (case b of {
           Prelude.True -> Npos 1;
           Prelude.False -> N0})
      (mul1 (Npos ((\x -> 2 Prelude.* x) 1)) (n_of_digits l'))}

n_of_ascii :: Prelude.Char -> N
n_of_ascii a =
  (\f a -> f (Data.Bits.testBit (Data.Char.ord a) 0)
              (Data.Bits.testBit (Data.Char.ord a) 1)
              (Data.Bits.testBit (Data.Char.ord a) 2)
              (Data.Bits.testBit (Data.Char.ord a) 3)
              (Data.Bits.testBit (Data.Char.ord a) 4)
              (Data.Bits.testBit (Data.Char.ord a) 5)
              (Data.Bits.testBit (Data.Char.ord a) 6)
              (Data.Bits.testBit (Data.Char.ord a) 7))
    (\a0 a1 a2 a3 a4 a5 a6 a7 ->
    n_of_digits ((:) a0 ((:) a1 ((:) a2 ((:) a3 ((:) a4 ((:) a5 ((:) a6 ((:)
      a7 ([]))))))))))
    a

nat_of_ascii :: Prelude.Char -> Prelude.Integer
nat_of_ascii a =
  to_nat1 (n_of_ascii a)

compare3 :: Prelude.Char -> Prelude.Char -> Comparison
compare3 a b =
  compare1 (n_of_ascii a) (n_of_ascii b)

compare4 :: Prelude.String -> Prelude.String -> Comparison
compare4 s1 s2 =
  case s1 of {
   ([]) -> case s2 of {
            ([]) -> Eq;
            (:) _ _ -> Lt};
   (:) c1 s1' ->
    case s2 of {
     ([]) -> Gt;
     (:) c2 s2' -> case compare3 c1 c2 of {
                    Eq -> compare4 s1' s2';
                    x -> x}}}

string_of_list_ascii :: (([]) Prelude.Char) -> Prelude.String
string_of_list_ascii s =
  case s of {
   ([]) -> "";
   (:) ch s0 -> (:) ch (string_of_list_ascii s0)}

type Decision = Prelude.Bool

decide :: Decision -> Prelude.Bool
decide decision =
  decision

type RelDecision a b = a -> b -> Decision

decide_rel :: (RelDecision a1 a2) -> a1 -> a2 -> Decision
decide_rel relDecision =
  relDecision

prod_map :: (a1 -> a2) -> (a3 -> a4) -> ((,) a1 a3) -> (,) a2 a4
prod_map f g p =
  (,) (f (Prelude.fst p)) (g (Prelude.snd p))

type Empty a = a

empty :: (Empty a1) -> a1
empty empty0 =
  empty0

type Union a = a -> a -> a

union :: (Union a1) -> a1 -> a1 -> a1
union union0 =
  union0

union_list :: (Empty a1) -> (Union a1) -> (([]) a1) -> a1
union_list h h0 =
  Prelude.foldr (union h0) (empty h)

type Difference a = a -> a -> a

difference :: (Difference a1) -> a1 -> a1 -> a1
difference difference0 =
  difference0

type Singleton a b = a -> b

singleton :: (Singleton a1 a2) -> a1 -> a2
singleton singleton0 =
  singleton0

list_to_set :: (Singleton a1 a2) -> (Empty a2) -> (Union a2) -> (([]) 
               a1) -> a2
list_to_set h h0 h1 l =
  case l of {
   ([]) -> empty h0;
   (:) x l0 -> union h1 (singleton h x) (list_to_set h h0 h1 l0)}

type MRet m = () -> Any -> m

mret :: (MRet a1) -> a2 -> a1
mret mRet x =
  unsafeCoerce mRet __ x

type MBind m = () -> () -> (Any -> m) -> m -> m

mbind :: (MBind a1) -> (a2 -> a1) -> a1 -> a1
mbind mBind x x0 =
  unsafeCoerce mBind __ __ x x0

type FMap m = () -> () -> (Any -> Any) -> m -> m

fmap :: (FMap a1) -> (a2 -> a3) -> a1 -> a1
fmap fMap x x0 =
  unsafeCoerce fMap __ __ x x0

type Lookup k a m = k -> m -> Prelude.Maybe a

lookup :: (Lookup a1 a2 a3) -> a1 -> a3 -> Prelude.Maybe a2
lookup lookup0 =
  lookup0

type SingletonM k a m = k -> a -> m

singletonM :: (SingletonM a1 a2 a3) -> a1 -> a2 -> a3
singletonM singletonM0 =
  singletonM0

type Insert k a m = k -> a -> m -> m

insert :: (Insert a1 a2 a3) -> a1 -> a2 -> a3 -> a3
insert insert0 =
  insert0

type Delete k m = k -> m -> m

delete :: (Delete a1 a2) -> a1 -> a2 -> a2
delete delete0 =
  delete0

type PartialAlter k a m =
  ((Prelude.Maybe a) -> Prelude.Maybe a) -> k -> m -> m

partial_alter :: (PartialAlter a1 a2 a3) -> ((Prelude.Maybe a2) ->
                 Prelude.Maybe a2) -> a1 -> a3 -> a3
partial_alter partialAlter =
  partialAlter

type Dom m d = m -> d

dom :: (Dom a1 a2) -> a1 -> a2
dom dom0 =
  dom0

type Merge m =
  () -> () -> () -> ((Prelude.Maybe Any) -> (Prelude.Maybe Any) ->
  Prelude.Maybe Any) -> m -> m -> m

merge :: (Merge a1) -> ((Prelude.Maybe a2) -> (Prelude.Maybe a3) ->
         Prelude.Maybe a4) -> a1 -> a1 -> a1
merge merge0 x x0 x1 =
  unsafeCoerce merge0 __ __ __ x x0 x1

type UnionWith a m = (a -> a -> Prelude.Maybe a) -> m -> m -> m

union_with :: (UnionWith a1 a2) -> (a1 -> a1 -> Prelude.Maybe a1) -> a2 -> a2
              -> a2
union_with unionWith =
  unionWith

type DifferenceWith a m = (a -> a -> Prelude.Maybe a) -> m -> m -> m

difference_with :: (DifferenceWith a1 a2) -> (a1 -> a1 -> Prelude.Maybe 
                   a1) -> a2 -> a2 -> a2
difference_with differenceWith =
  differenceWith

type Elements a c = c -> ([]) a

elements :: (Elements a1 a2) -> a2 -> ([]) a1
elements elements0 =
  elements0

type Size c = c -> Prelude.Integer

type Fresh a c = c -> a

fresh :: (Fresh a1 a2) -> a2 -> a1
fresh fresh0 =
  fresh0

type Infinite a =
  Fresh a (([]) a)
  -- singleton inductive, whose constructor was Build_Infinite
  
infinite_fresh :: (Infinite a1) -> Fresh a1 (([]) a1)
infinite_fresh infinite =
  infinite

unit_eq_dec :: RelDecision () ()
unit_eq_dec x y =
  Prelude.const (\_ -> Prelude.True) x y

prod_eq_dec :: (RelDecision a1 a1) -> (RelDecision a2 a2) -> RelDecision
               ((,) a1 a2) ((,) a1 a2)
prod_eq_dec eqDecision0 eqDecision1 x y =
  Prelude.uncurry (\a b x0 ->
    case x0 of {
     (,) a0 b0 ->
      sumbool_rec (\_ ->
        sumbool_rec (\_ -> Prelude.True) (\_ -> Prelude.False)
          (decide_rel eqDecision1 b b0))
        (\_ -> Prelude.False) (decide_rel eqDecision0 a a0)})
    x y

option_eq_dec :: (RelDecision a1 a1) -> RelDecision (Prelude.Maybe a1)
                 (Prelude.Maybe a1)
option_eq_dec dec mx my =
  case mx of {
   Prelude.Just x ->
    case my of {
     Prelude.Just y -> decide (decide_rel dec x y);
     Prelude.Nothing -> Prelude.False};
   Prelude.Nothing ->
    case my of {
     Prelude.Just _ -> Prelude.False;
     Prelude.Nothing -> Prelude.True}}

option_ret :: Any -> Prelude.Maybe Any
option_ret x =
  Prelude.Just x

option_bind :: (Any -> Prelude.Maybe Any) -> (Prelude.Maybe Any) ->
               Prelude.Maybe Any
option_bind f mx =
  case mx of {
   Prelude.Just x -> f x;
   Prelude.Nothing -> Prelude.Nothing}

option_fmap :: (Any -> Any) -> (Prelude.Maybe Any) -> Prelude.Maybe Any
option_fmap =
  option_map

option_union_with :: UnionWith a1 (Prelude.Maybe a1)
option_union_with f mx my =
  case mx of {
   Prelude.Just x ->
    case my of {
     Prelude.Just y -> f x y;
     Prelude.Nothing -> Prelude.Just x};
   Prelude.Nothing -> my}

option_difference_with :: DifferenceWith a1 (Prelude.Maybe a1)
option_difference_with f mx my =
  case mx of {
   Prelude.Just x ->
    case my of {
     Prelude.Just y -> f x y;
     Prelude.Nothing -> Prelude.Just x};
   Prelude.Nothing -> Prelude.Nothing}

eq_dec1 :: RelDecision Prelude.Integer Prelude.Integer
eq_dec1 =
  (Prelude.==)

eq_dec2 :: RelDecision Prelude.Integer Prelude.Integer
eq_dec2 =
  eq_dec

app :: Prelude.Integer -> Prelude.Integer -> Prelude.Integer
app p1 p2 =
  (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
    (\p3 -> (\x -> 2 Prelude.* x Prelude.+ 1) (app p1 p3))
    (\p3 -> (\x -> 2 Prelude.* x) (app p1 p3))
    (\_ -> p1)
    p2

reverse_go :: Prelude.Integer -> Prelude.Integer -> Prelude.Integer
reverse_go p1 p2 =
  (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
    (\p3 -> reverse_go ((\x -> 2 Prelude.* x Prelude.+ 1) p1) p3)
    (\p3 -> reverse_go ((\x -> 2 Prelude.* x) p1) p3)
    (\_ -> p1)
    p2

reverse :: Prelude.Integer -> Prelude.Integer
reverse =
  reverse_go 1

dup :: Prelude.Integer -> Prelude.Integer
dup p =
  (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
    (\p' -> (\x -> 2 Prelude.* x Prelude.+ 1)
    ((\x -> 2 Prelude.* x Prelude.+ 1) (dup p')))
    (\p' -> (\x -> 2 Prelude.* x) ((\x -> 2 Prelude.* x) (dup p')))
    (\_ -> 1)
    p

eq_dec3 :: RelDecision N N
eq_dec3 =
  eq_dec0

reverse0 :: (([]) a1) -> ([]) a1
reverse0 l =
  rev_append l ([])

list_eq_dec0 :: (RelDecision a1 a1) -> RelDecision (([]) a1) (([]) a1)
list_eq_dec0 =
  list_eq_dec

list_fmap :: (Any -> Any) -> (([]) Any) -> ([]) Any
list_fmap f l =
  case l of {
   ([]) -> ([]);
   (:) x l0 -> (:) (f x) (list_fmap f l0)}

mapM :: (MBind a1) -> (MRet a1) -> (a2 -> a1) -> (([]) a2) -> a1
mapM h h0 f l =
  case l of {
   ([]) -> mret h0 ([]);
   (:) x l0 ->
    mbind h (\y -> mbind h (\k -> mret h0 ((:) y k)) (mapM h h0 f l0)) (f x)}

positives_flatten_go :: (([]) Prelude.Integer) -> Prelude.Integer ->
                        Prelude.Integer
positives_flatten_go xs acc =
  case xs of {
   ([]) -> acc;
   (:) x xs0 ->
    positives_flatten_go xs0
      (app ((\x -> 2 Prelude.* x) ((\x -> 2 Prelude.* x Prelude.+ 1) acc))
        (reverse (dup x)))}

positives_flatten :: (([]) Prelude.Integer) -> Prelude.Integer
positives_flatten xs =
  positives_flatten_go xs 1

positives_unflatten_go :: Prelude.Integer -> (([]) Prelude.Integer) ->
                          Prelude.Integer -> Prelude.Maybe
                          (([]) Prelude.Integer)
positives_unflatten_go p acc_xs acc_elm =
  (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
    (\p0 ->
    (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
      (\p' ->
      positives_unflatten_go p' acc_xs ((\x -> 2 Prelude.* x Prelude.+ 1)
        acc_elm))
      (\_ -> Prelude.Nothing)
      (\_ -> Prelude.Nothing)
      p0)
    (\p0 ->
    (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
      (\p' -> positives_unflatten_go p' ((:) acc_elm acc_xs) 1)
      (\p' ->
      positives_unflatten_go p' acc_xs ((\x -> 2 Prelude.* x) acc_elm))
      (\_ -> Prelude.Nothing)
      p0)
    (\_ -> Prelude.Just acc_xs)
    p

positives_unflatten :: Prelude.Integer -> Prelude.Maybe
                       (([]) Prelude.Integer)
positives_unflatten p =
  positives_unflatten_go p ([]) 1

z_to_little_endian :: Prelude.Integer -> Prelude.Integer -> Prelude.Integer
                      -> ([]) Prelude.Integer
z_to_little_endian m n =
  iter1 m (\rec0 z -> (:) (land1 z (ones n)) (rec0 (shiftr z n))) (\_ ->
    ([]))

little_endian_to_Z :: Prelude.Integer -> (([]) Prelude.Integer) ->
                      Prelude.Integer
little_endian_to_Z n bs =
  case bs of {
   ([]) -> 0;
   (:) b bs0 -> lor1 b (shiftl (little_endian_to_Z n bs0) n)}

data Countable a =
   Build_Countable (a -> Prelude.Integer) (Prelude.Integer -> Prelude.Maybe
                                          a)

encode :: (RelDecision a1 a1) -> (Countable a1) -> a1 -> Prelude.Integer
encode _ countable =
  case countable of {
   Build_Countable encode0 _ -> encode0}

decode :: (RelDecision a1 a1) -> (Countable a1) -> Prelude.Integer ->
          Prelude.Maybe a1
decode _ countable =
  case countable of {
   Build_Countable _ decode0 -> decode0}

inj_countable :: (RelDecision a1 a1) -> (Countable a1) -> (RelDecision 
                 a2 a2) -> (a2 -> a1) -> (a1 -> Prelude.Maybe a2) ->
                 Countable a2
inj_countable eqDecision0 h _ f g =
  Build_Countable (\y -> encode eqDecision0 h (f y)) (\p ->
    mbind (unsafeCoerce (\_ _ -> option_bind)) g
      (decode (unsafeCoerce eqDecision0) (unsafeCoerce h) p))

unit_countable :: Countable ()
unit_countable =
  Build_Countable (\_ -> 1) (\_ -> Prelude.Just ())

prod_encode_fst :: Prelude.Integer -> Prelude.Integer
prod_encode_fst p =
  (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
    (\p0 -> (\x -> 2 Prelude.* x Prelude.+ 1) ((\x -> 2 Prelude.* x)
    (prod_encode_fst p0)))
    (\p0 -> (\x -> 2 Prelude.* x) ((\x -> 2 Prelude.* x)
    (prod_encode_fst p0)))
    (\_ -> 1)
    p

prod_encode_snd :: Prelude.Integer -> Prelude.Integer
prod_encode_snd p =
  (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
    (\p0 -> (\x -> 2 Prelude.* x) ((\x -> 2 Prelude.* x Prelude.+ 1)
    (prod_encode_snd p0)))
    (\p0 -> (\x -> 2 Prelude.* x) ((\x -> 2 Prelude.* x)
    (prod_encode_snd p0)))
    (\_ -> (\x -> 2 Prelude.* x) 1)
    p

prod_encode :: Prelude.Integer -> Prelude.Integer -> Prelude.Integer
prod_encode p q =
  (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
    (\p0 ->
    (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
      (\q0 -> (\x -> 2 Prelude.* x Prelude.+ 1)
      ((\x -> 2 Prelude.* x Prelude.+ 1) (prod_encode p0 q0)))
      (\q0 -> (\x -> 2 Prelude.* x Prelude.+ 1) ((\x -> 2 Prelude.* x)
      (prod_encode p0 q0)))
      (\_ -> (\x -> 2 Prelude.* x Prelude.+ 1)
      ((\x -> 2 Prelude.* x Prelude.+ 1) (prod_encode_fst p0)))
      q)
    (\p0 ->
    (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
      (\q0 -> (\x -> 2 Prelude.* x) ((\x -> 2 Prelude.* x Prelude.+ 1)
      (prod_encode p0 q0)))
      (\q0 -> (\x -> 2 Prelude.* x) ((\x -> 2 Prelude.* x)
      (prod_encode p0 q0)))
      (\_ -> (\x -> 2 Prelude.* x) ((\x -> 2 Prelude.* x Prelude.+ 1)
      (prod_encode_fst p0)))
      q)
    (\_ ->
    (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
      (\q0 -> (\x -> 2 Prelude.* x Prelude.+ 1)
      ((\x -> 2 Prelude.* x Prelude.+ 1) (prod_encode_snd q0)))
      (\q0 -> (\x -> 2 Prelude.* x Prelude.+ 1) ((\x -> 2 Prelude.* x)
      (prod_encode_snd q0)))
      (\_ -> (\x -> 2 Prelude.* x Prelude.+ 1) 1)
      q)
    p

prod_decode_fst :: Prelude.Integer -> Prelude.Maybe Prelude.Integer
prod_decode_fst p =
  (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
    (\p0 ->
    (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
      (\p1 -> Prelude.Just
      (case prod_decode_fst p1 of {
        Prelude.Just q -> (\x -> 2 Prelude.* x Prelude.+ 1) q;
        Prelude.Nothing -> 1}))
      (\p1 -> Prelude.Just
      (case prod_decode_fst p1 of {
        Prelude.Just q -> (\x -> 2 Prelude.* x Prelude.+ 1) q;
        Prelude.Nothing -> 1}))
      (\_ -> Prelude.Just 1)
      p0)
    (\p0 ->
    (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
      (\p1 ->
      fmap (unsafeCoerce (\_ _ -> option_fmap)) (\x -> (\x -> 2 Prelude.* x)
        x) (prod_decode_fst p1))
      (\p1 ->
      fmap (unsafeCoerce (\_ _ -> option_fmap)) (\x -> (\x -> 2 Prelude.* x)
        x) (prod_decode_fst p1))
      (\_ -> Prelude.Nothing)
      p0)
    (\_ -> Prelude.Just 1)
    p

prod_decode_snd :: Prelude.Integer -> Prelude.Maybe Prelude.Integer
prod_decode_snd p =
  (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
    (\p0 ->
    (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
      (\p1 -> Prelude.Just
      (case prod_decode_snd p1 of {
        Prelude.Just q -> (\x -> 2 Prelude.* x Prelude.+ 1) q;
        Prelude.Nothing -> 1}))
      (\p1 ->
      fmap (unsafeCoerce (\_ _ -> option_fmap)) (\x -> (\x -> 2 Prelude.* x)
        x) (prod_decode_snd p1))
      (\_ -> Prelude.Just 1)
      p0)
    (\p0 ->
    (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
      (\p1 -> Prelude.Just
      (case prod_decode_snd p1 of {
        Prelude.Just q -> (\x -> 2 Prelude.* x Prelude.+ 1) q;
        Prelude.Nothing -> 1}))
      (\p1 ->
      fmap (unsafeCoerce (\_ _ -> option_fmap)) (\x -> (\x -> 2 Prelude.* x)
        x) (prod_decode_snd p1))
      (\_ -> Prelude.Just 1)
      p0)
    (\_ -> Prelude.Nothing)
    p

prod_countable :: (RelDecision a1 a1) -> (Countable a1) -> (RelDecision 
                  a2 a2) -> (Countable a2) -> Countable ((,) a1 a2)
prod_countable eqDecision0 h eqDecision1 h0 =
  Build_Countable (\xy ->
    prod_encode (encode eqDecision0 h (Prelude.fst xy))
      (encode eqDecision1 h0 (Prelude.snd xy)))
    (\p ->
    mbind (unsafeCoerce (\_ _ -> option_bind)) (\x ->
      mbind (unsafeCoerce (\_ _ -> option_bind)) (\y -> Prelude.Just ((,) x
        y))
        (mbind (unsafeCoerce (\_ _ -> option_bind))
          (decode (unsafeCoerce eqDecision1) (unsafeCoerce h0))
          (unsafeCoerce prod_decode_snd p)))
      (mbind (unsafeCoerce (\_ _ -> option_bind))
        (decode (unsafeCoerce eqDecision0) (unsafeCoerce h))
        (unsafeCoerce prod_decode_fst p)))

list_countable :: (RelDecision a1 a1) -> (Countable a1) -> Countable
                  (([]) a1)
list_countable eqDecision0 h =
  Build_Countable (\xs ->
    positives_flatten
      (fmap (unsafeCoerce (\_ _ -> list_fmap)) (encode eqDecision0 h)
        (unsafeCoerce xs)))
    (\p ->
    mbind (unsafeCoerce (\_ _ -> option_bind)) (\positives ->
      mapM (unsafeCoerce (\_ _ -> option_bind))
        (unsafeCoerce (\_ -> option_ret))
        (decode (unsafeCoerce eqDecision0) (unsafeCoerce h)) positives)
      (unsafeCoerce positives_unflatten p))

n_countable :: Countable N
n_countable =
  Build_Countable (\x -> case x of {
                          N0 -> 1;
                          Npos p -> (Prelude.+ 1) p})
    (\p ->
    case decide (decide_rel eq_dec2 p 1) of {
     Prelude.True -> Prelude.Just N0;
     Prelude.False -> Prelude.Just (Npos (pred0 p))})

nat_countable :: Countable Prelude.Integer
nat_countable =
  Build_Countable (\x -> encode eq_dec3 n_countable (of_nat x)) (\p ->
    fmap (unsafeCoerce (\_ _ -> option_fmap)) to_nat1
      (decode (unsafeCoerce eq_dec3) (unsafeCoerce n_countable) p))

bv_modulus :: N -> Prelude.Integer
bv_modulus n =
  pow ((\x -> x) ((\x -> 2 Prelude.* x) 1)) (of_N n)

bv_half_modulus :: N -> Prelude.Integer
bv_half_modulus n =
  div0 (bv_modulus n) ((\x -> x) ((\x -> 2 Prelude.* x) 1))

bv_wrap :: N -> Prelude.Integer -> Prelude.Integer
bv_wrap n z =
  modulo0 z (bv_modulus n)

bv_swrap :: N -> Prelude.Integer -> Prelude.Integer
bv_swrap n z =
  (Prelude.-) (bv_wrap n ((Prelude.+) z (bv_half_modulus n)))
    (bv_half_modulus n)

type Bv = Prelude.Integer
  -- singleton inductive, whose constructor was BV
  
bv_unsigned :: N -> Bv -> Prelude.Integer
bv_unsigned _ b =
  b

bv_signed :: N -> Bv -> Prelude.Integer
bv_signed n b =
  bv_swrap n (bv_unsigned n b)

z_to_bv :: N -> Prelude.Integer -> Bv
z_to_bv =
  bv_wrap

bv_extract :: N -> N -> N -> Bv -> Bv
bv_extract n s l b =
  z_to_bv l (shiftr (bv_unsigned n b) (of_N s))

bv_concat :: N -> N -> N -> Bv -> Bv -> Bv
bv_concat n n1 n2 b1 b2 =
  z_to_bv n (lor1 (shiftl (bv_unsigned n1 b1) (of_N n2)) (bv_unsigned n2 b2))

data Bvn =
   Bv_to_bvn N Bv

bvn_n :: Bvn -> N
bvn_n b =
  case b of {
   Bv_to_bvn bvn_n0 _ -> bvn_n0}

bvn_val :: Bvn -> Bv
bvn_val b =
  case b of {
   Bv_to_bvn _ bvn_val0 -> bvn_val0}

bvn_unsigned :: Bvn -> Prelude.Integer
bvn_unsigned b =
  bv_unsigned (bvn_n b) (bvn_val b)

string_of_uint :: Uint -> Prelude.String
string_of_uint d =
  case d of {
   Nil -> "";
   D0 d0 -> (:) '0' (string_of_uint d0);
   D1 d0 -> (:) '1' (string_of_uint d0);
   D2 d0 -> (:) '2' (string_of_uint d0);
   D3 d0 -> (:) '3' (string_of_uint d0);
   D4 d0 -> (:) '4' (string_of_uint d0);
   D5 d0 -> (:) '5' (string_of_uint d0);
   D6 d0 -> (:) '6' (string_of_uint d0);
   D7 d0 -> (:) '7' (string_of_uint d0);
   D8 d0 -> (:) '8' (string_of_uint d0);
   D9 d0 -> (:) '9' (string_of_uint d0)}

string_of_uint0 :: Uint -> Prelude.String
string_of_uint0 d =
  case d of {
   Nil -> "0";
   _ -> string_of_uint d}

string_of_int :: Signed_int -> Prelude.String
string_of_int d =
  case d of {
   Pos d0 -> string_of_uint0 d0;
   Neg d0 -> (:) '-' (string_of_uint0 d0)}

null :: (([]) a1) -> Prelude.Bool
null l =
  case l of {
   ([]) -> Prelude.True;
   (:) _ _ -> Prelude.False}

replace_nth_error :: (([]) a1) -> Prelude.Integer -> a1 -> Prelude.Maybe
                     (([]) a1)
replace_nth_error l i e =
  (\fO fS n -> if n Prelude.== 0 then fO () else fS (n Prelude.- 1))
    (\_ ->
    case l of {
     ([]) -> Prelude.Nothing;
     (:) _ xs -> Prelude.Just ((:) e xs)})
    (\n ->
    case l of {
     ([]) -> Prelude.Nothing;
     (:) x xs ->
      case replace_nth_error xs n e of {
       Prelude.Just l' -> Prelude.Just ((:) x l');
       Prelude.Nothing -> Prelude.Nothing}})
    i

type PID = Prelude.Integer

data Lit =
   Atom Prelude.String
 | Integer Prelude.Integer

data BinType =
   IntType
 | FloatType
 | BinaryType
 | BitstringType
 | Utf8Type
 | Utf16Type
 | Utf32Type

data BinSign =
   Signed
 | Unsigned

data BinEnd =
   BigEndian
 | LittleEndian
 | NativeEndian

data Segment t1 t2 =
   Build_Segment t1 t2 Prelude.Integer BinType BinSign BinEnd

seg_val :: (Segment a1 a2) -> a1
seg_val s =
  case s of {
   Build_Segment seg_val0 _ _ _ _ _ -> seg_val0}

seg_size :: (Segment a1 a2) -> a2
seg_size s =
  case s of {
   Build_Segment _ seg_size0 _ _ _ _ -> seg_size0}

seg_unit :: (Segment a1 a2) -> Prelude.Integer
seg_unit s =
  case s of {
   Build_Segment _ _ seg_unit0 _ _ _ -> seg_unit0}

seg_type :: (Segment a1 a2) -> BinType
seg_type s =
  case s of {
   Build_Segment _ _ _ seg_type0 _ _ -> seg_type0}

seg_sign :: (Segment a1 a2) -> BinSign
seg_sign s =
  case s of {
   Build_Segment _ _ _ _ seg_sign0 _ -> seg_sign0}

seg_endian :: (Segment a1 a2) -> BinEnd
seg_endian s =
  case s of {
   Build_Segment _ _ _ _ _ seg_endian0 -> seg_endian0}

type FunId = (,) Prelude.Integer Prelude.Integer

type Var = Prelude.Integer

data Exp =
   VVal Val
 | EExp NonVal
data Val =
   VNil
 | VLit Lit
 | VPid PID
 | VCons Val Val
 | VTuple (([]) Val)
 | VMap (([]) ((,) Val Val))
 | VVar Var
 | VFunId FunId
 | VClos (([]) ((,) ((,) Prelude.Integer Prelude.Integer) Exp)) Prelude.Integer 
 Prelude.Integer Exp
 | VBitstring Bvn
data NonVal =
   EFun Prelude.Integer Exp
 | EValues (([]) Exp)
 | ECons Exp Exp
 | ETuple (([]) Exp)
 | EMap (([]) ((,) Exp Exp))
 | ECall Exp Exp (([]) Exp)
 | EPrimOp Prelude.String (([]) Exp)
 | EApp Exp (([]) Exp)
 | ECase Exp (([]) ((,) ((,) (([]) Pat) Exp) Exp))
 | ELet Prelude.Integer Exp Exp
 | ESeq Exp Exp
 | ELetRec (([]) ((,) Prelude.Integer Exp)) Exp
 | ETry Exp Prelude.Integer Exp Prelude.Integer Exp
 | EBin (([]) Exp)
 | ESeg (Segment Exp Exp)
data Pat =
   PVar
 | PLit Lit
 | PCons Pat Pat
 | PTuple (([]) Pat)
 | PMap (([]) ((,) Pat Pat))
 | PNil
 | PBin (([]) (Segment Pat Val))

errorVal :: Val
errorVal =
  VLit (Atom "error")

data ExcClass =
   Error
 | Throw
 | Exit

exclass_to_value :: ExcClass -> Val
exclass_to_value ex =
  case ex of {
   Error -> VLit (Atom "error");
   Throw -> VLit (Atom "throw");
   Exit -> VLit (Atom "exit")}

type Exception = (,) ((,) ExcClass Val) Val

badarith :: Val -> Exception
badarith v =
  (,) ((,) Error (VLit (Atom "badarith"))) v

badarg :: Val -> Exception
badarg v =
  (,) ((,) Error (VLit (Atom "badarg"))) v

badmap :: Val -> Exception
badmap v =
  (,) ((,) Error (VTuple ((:) (VLit (Atom "badmap")) ((:) v ([]))))) VNil

badkey :: Val -> Exception
badkey v =
  (,) ((,) Error (VTuple ((:) (VLit (Atom "badkey")) ((:) v ([]))))) VNil

undef :: Val -> Exception
undef v =
  (,) ((,) Error (VLit (Atom "undef"))) v

badfun :: Val -> Exception
badfun v =
  (,) ((,) Error (VTuple ((:) (VLit (Atom "badfun")) ((:) v ([]))))) VNil

badarity :: Val -> Val -> Exception
badarity f args =
  (,) ((,) Error (VTuple ((:) (VLit (Atom "badarity")) ((:) (VTuple ((:) f
    ((:) args ([])))) ([]))))) VNil

if_clause :: Exception
if_clause =
  (,) ((,) Error (VLit (Atom "if_clause"))) VNil

timeout_value :: Val -> Exception
timeout_value v =
  (,) ((,) Error (VLit (Atom "timeout_value"))) v

type ValSeq = ([]) Val

data Redex =
   RExp Exp
 | RValSeq ValSeq
 | RExc Exception
 | RBox

convert_to_closlist :: (([]) ((,) ((,) Prelude.Integer Prelude.Integer) Exp))
                       -> ([]) Val
convert_to_closlist l =
  (Prelude.map) (\pat ->
    case pat of {
     (,) y e -> case y of {
                 (,) id0 vc -> VClos l id0 vc e}})
    l

patVars :: Pat -> Prelude.Integer
patVars p =
  case p of {
   PVar -> Prelude.succ 0;
   PCons hd tl -> (Prelude.+) (patVars hd) (patVars tl);
   PTuple l -> Prelude.foldr (\x y -> (Prelude.+) (patVars x) y) 0 l;
   PMap l ->
    Prelude.foldr (\pat y ->
      case pat of {
       (,) a b -> (Prelude.+) ((Prelude.+) (patVars a) (patVars b)) y}) 0 l;
   PBin l ->
    Prelude.foldr (\seg acc -> (Prelude.+) (patVars (seg_val seg)) acc) 0 l;
   _ -> 0}

patListVars :: (([]) Pat) -> Prelude.Integer
patListVars pl =
  Prelude.foldr (\x y -> (Prelude.+) (patVars x) y) 0 pl

type Renaming = Prelude.Integer -> Prelude.Integer

upren :: Renaming -> Renaming
upren _UU03c1_ n =
  (\fO fS n -> if n Prelude.== 0 then fO () else fS (n Prelude.- 1))
    (\_ -> 0)
    (\n' -> Prelude.succ (_UU03c1_ n'))
    n

iterate :: (a1 -> a1) -> Prelude.Integer -> a1 -> a1
iterate f n a =
  (\fO fS n -> if n Prelude.== 0 then fO () else fS (n Prelude.- 1))
    (\_ -> a)
    (\n' -> f (iterate f n' a))
    n

rename :: Renaming -> Exp -> Exp
rename _UU03c1_ ex =
  case ex of {
   VVal e -> VVal (renameVal _UU03c1_ e);
   EExp e -> EExp (renameNonVal _UU03c1_ e)}

renameVal :: Renaming -> Val -> Val
renameVal _UU03c1_ ex =
  case ex of {
   VCons hd tl -> VCons (renameVal _UU03c1_ hd) (renameVal _UU03c1_ tl);
   VTuple l -> VTuple ((Prelude.map) (renameVal _UU03c1_) l);
   VMap l -> VMap
    ((Prelude.map) (prod_map (renameVal _UU03c1_) (renameVal _UU03c1_)) l);
   VVar n -> VVar (_UU03c1_ n);
   VFunId n0 -> case n0 of {
                 (,) n a -> VFunId ((,) (_UU03c1_ n) a)};
   VClos ext id0 vl e -> VClos
    ((Prelude.map) (\pat ->
      case pat of {
       (,) y x ->
        case y of {
         (,) i ls -> (,) ((,) i ls)
          (rename
            (iterate upren ((Prelude.+) ((Data.List.genericLength) ext) ls)
              _UU03c1_)
            x)}})
      ext)
    id0 vl
    (rename
      (iterate upren ((Prelude.+) ((Data.List.genericLength) ext) vl)
        _UU03c1_)
      e);
   VBitstring b -> VBitstring b;
   _ -> ex}

renameNonVal :: Renaming -> NonVal -> NonVal
renameNonVal _UU03c1_ ex =
  case ex of {
   EFun vl e -> EFun vl (rename (iterate upren vl _UU03c1_) e);
   EValues el -> EValues ((Prelude.map) (rename _UU03c1_) el);
   ECons hd tl -> ECons (rename _UU03c1_ hd) (rename _UU03c1_ tl);
   ETuple l -> ETuple ((Prelude.map) (rename _UU03c1_) l);
   EMap l -> EMap
    ((Prelude.map) (prod_map (rename _UU03c1_) (rename _UU03c1_)) l);
   ECall m f l -> ECall (rename _UU03c1_ m) (rename _UU03c1_ f)
    ((Prelude.map) (rename _UU03c1_) l);
   EPrimOp f l -> EPrimOp f ((Prelude.map) (rename _UU03c1_) l);
   EApp e l -> EApp (rename _UU03c1_ e) ((Prelude.map) (rename _UU03c1_) l);
   ECase e l -> ECase (rename _UU03c1_ e)
    ((Prelude.map) (\pat ->
      case pat of {
       (,) y0 y ->
        case y0 of {
         (,) p x -> (,) ((,) ((Prelude.map) (renamePat _UU03c1_) p)
          (rename (iterate upren (patListVars p) _UU03c1_) x))
          (rename (iterate upren (patListVars p) _UU03c1_) y)}})
      l);
   ELet l e1 e2 -> ELet l (rename _UU03c1_ e1)
    (rename (iterate upren l _UU03c1_) e2);
   ESeq e1 e2 -> ESeq (rename _UU03c1_ e1) (rename _UU03c1_ e2);
   ELetRec l e -> ELetRec
    ((Prelude.map) (\pat ->
      case pat of {
       (,) n x -> (,) n
        (rename
          (iterate upren ((Prelude.+) ((Data.List.genericLength) l) n)
            _UU03c1_)
          x)})
      l)
    (rename (iterate upren ((Data.List.genericLength) l) _UU03c1_) e);
   ETry e1 vl1 e2 vl2 e3 -> ETry (rename _UU03c1_ e1) vl1
    (rename (iterate upren vl1 _UU03c1_) e2) vl2
    (rename (iterate upren vl2 _UU03c1_) e3);
   EBin l -> EBin ((Prelude.map) (rename _UU03c1_) l);
   ESeg seg ->
    case seg of {
     Build_Segment val size0 u t s e -> ESeg (Build_Segment
      (rename _UU03c1_ val) (rename _UU03c1_ size0) u t s e)}}

renamePat :: Renaming -> Pat -> Pat
renamePat _UU03c1_ p =
  case p of {
   PCons hd tl -> PCons (renamePat _UU03c1_ hd) (renamePat _UU03c1_ tl);
   PTuple l -> PTuple ((Prelude.map) (renamePat _UU03c1_) l);
   PMap l -> PMap
    ((Prelude.map) (prod_map (renamePat _UU03c1_) (renamePat _UU03c1_)) l);
   PBin segments -> PBin
    ((Prelude.map) (\seg ->
      case seg of {
       Build_Segment val size0 u t s e -> Build_Segment
        (renamePat _UU03c1_ val) (renameVal _UU03c1_ size0) u t s e})
      segments);
   _ -> p}

type Substitution = Prelude.Integer -> Prelude.Either Val Prelude.Integer

idsubst :: Substitution
idsubst x =
  Prelude.Right x

shift0 :: Substitution -> Substitution
shift0 _UU03be_ s =
  case _UU03be_ s of {
   Prelude.Left exp -> Prelude.Left (renameVal (\x -> Prelude.succ x) exp);
   Prelude.Right num -> Prelude.Right (Prelude.succ num)}

up_subst :: Substitution -> Substitution
up_subst _UU03be_ x =
  (\fO fS n -> if n Prelude.== 0 then fO () else fS (n Prelude.- 1))
    (\_ -> Prelude.Right 0)
    (\x' -> shift0 _UU03be_ x')
    x

subst :: Substitution -> Exp -> Exp
subst = 
  (\_UU03be_ base ->
    case base of {
     VVal v -> 
        let v' = (substVal _UU03be_ v)
        in v' `deepseq` VVal v';
     EExp e -> 
        let e' = (substNonVal _UU03be_ e)
        in e' `deepseq` EExp e'})


substVal :: Substitution -> Val -> Val
substVal _UU03be_ ex =
  case ex of {
   VCons hd tl -> VCons (substVal _UU03be_ hd) (substVal _UU03be_ tl);
   VTuple l -> VTuple ((Prelude.map) (substVal _UU03be_) l);
   VMap l -> VMap
    ((Prelude.map) (prod_map (substVal _UU03be_) (substVal _UU03be_)) l);
   VVar n ->
    case _UU03be_ n of {
     Prelude.Left exp -> exp;
     Prelude.Right num -> VVar num};
   VFunId n0 ->
    case n0 of {
     (,) n a ->
      case _UU03be_ n of {
       Prelude.Left exp -> exp;
       Prelude.Right num -> VFunId ((,) num a)}};
   VClos ext id0 vl e -> VClos
    ((Prelude.map) (\pat ->
      case pat of {
       (,) y x ->
        case y of {
         (,) i ls -> (,) ((,) i ls)
          (subst
            (iterate up_subst
              ((Prelude.+) ((Data.List.genericLength) ext) ls) _UU03be_)
            x)}})
      ext)
    id0 vl
    (subst
      (iterate up_subst ((Prelude.+) ((Data.List.genericLength) ext) vl)
        _UU03be_)
      e);
   VBitstring b -> VBitstring b;
   _ -> ex}

substNonVal :: Substitution -> NonVal -> NonVal
substNonVal _UU03be_ ex =
  case ex of {
   EFun vl e -> EFun vl (subst (iterate up_subst vl _UU03be_) e);
   EValues el -> EValues ((Prelude.map) (subst _UU03be_) el);
   ECons hd tl -> ECons (subst _UU03be_ hd) (subst _UU03be_ tl);
   ETuple l -> ETuple ((Prelude.map) (subst _UU03be_) l);
   EMap l -> EMap
    ((Prelude.map) (prod_map (subst _UU03be_) (subst _UU03be_)) l);
   ECall m f l -> ECall (subst _UU03be_ m) (subst _UU03be_ f)
    ((Prelude.map) (subst _UU03be_) l);
   EPrimOp f l -> EPrimOp f ((Prelude.map) (subst _UU03be_) l);
   EApp e l -> EApp (subst _UU03be_ e) ((Prelude.map) (subst _UU03be_) l);
   ECase e l -> ECase (subst _UU03be_ e)
    ((Prelude.map) (\pat ->
      case pat of {
       (,) y0 y ->
        case y0 of {
         (,) p x -> (,) ((,) ((Prelude.map) (substPat _UU03be_) p)
          (subst (iterate up_subst (patListVars p) _UU03be_) x))
          (subst (iterate up_subst (patListVars p) _UU03be_) y)}})
      l);
   ELet l e1 e2 -> ELet l (subst _UU03be_ e1)
    (subst (iterate up_subst l _UU03be_) e2);
   ESeq e1 e2 -> ESeq (subst _UU03be_ e1) (subst _UU03be_ e2);
   ELetRec l e -> ELetRec
    ((Prelude.map) (\pat ->
      case pat of {
       (,) n x -> (,) n
        (subst
          (iterate up_subst ((Prelude.+) ((Data.List.genericLength) l) n)
            _UU03be_)
          x)})
      l)
    (subst (iterate up_subst ((Data.List.genericLength) l) _UU03be_) e);
   ETry e1 vl1 e2 vl2 e3 -> ETry (subst _UU03be_ e1) vl1
    (subst (iterate up_subst vl1 _UU03be_) e2) vl2
    (subst (iterate up_subst vl2 _UU03be_) e3);
   EBin l -> EBin ((Prelude.map) (subst _UU03be_) l);
   ESeg seg ->
    case seg of {
     Build_Segment val size0 u t s e -> ESeg (Build_Segment
      (subst _UU03be_ val) (subst _UU03be_ size0) u t s e)}}

substPat :: Substitution -> Pat -> Pat
substPat _UU03c3_ p =
  case p of {
   PCons hd tl -> PCons (substPat _UU03c3_ hd) (substPat _UU03c3_ tl);
   PTuple l -> PTuple ((Prelude.map) (substPat _UU03c3_) l);
   PMap l -> PMap
    ((Prelude.map) (prod_map (substPat _UU03c3_) (substPat _UU03c3_)) l);
   PBin segments -> PBin
    ((Prelude.map) (\seg ->
      case seg of {
       Build_Segment val size0 u t s e -> Build_Segment
        (substPat _UU03c3_ val) (substVal _UU03c3_ size0) u t s e})
      segments);
   _ -> p}

scons :: a1 -> (Prelude.Integer -> a1) -> Prelude.Integer -> a1
scons s _UU03c3_ x =
  (\fO fS n -> if n Prelude.== 0 then fO () else fS (n Prelude.- 1))
    (\_ -> s)
    (\y -> _UU03c3_ y)
    x

list_subst :: (([]) Val) -> Substitution -> Substitution
list_subst l _UU03be_ =
  Prelude.foldr (\v acc -> scons (Prelude.Left v) acc) _UU03be_ l

bvn_eqb :: Bvn -> Bvn -> Prelude.Bool
bvn_eqb b1 b2 =
  (Prelude.&&) (eqb0 (bvn_n b1) (bvn_n b2))
    (eqb1 (bvn_unsigned b1) (bvn_unsigned b2))

bvn_ltb :: Bvn -> Bvn -> Prelude.Bool
bvn_ltb b1 b2 =
  let {n1 = bvn_n b1} in
  let {n2 = bvn_n b2} in
  let {m = min n1 n2} in
  let {p1 = shiftr (bv_unsigned (bvn_n b1) (bvn_val b1)) (of_N (sub1 n1 m))}
  in
  let {p2 = shiftr (bv_unsigned (bvn_n b2) (bvn_val b2)) (of_N (sub1 n2 m))}
  in
  (Prelude.||) (ltb1 p1 p2) ((Prelude.&&) (eqb1 p1 p2) (ltb0 n1 n2))

z_to_bv_little :: N -> Prelude.Integer -> Bv
z_to_bv_little n z =
  let {
   k = div
         (add0 n (Npos ((\x -> 2 Prelude.* x Prelude.+ 1)
           ((\x -> 2 Prelude.* x Prelude.+ 1) 1))))
         (Npos ((\x -> 2 Prelude.* x) ((\x -> 2 Prelude.* x)
         ((\x -> 2 Prelude.* x) 1))))}
  in
  let {
   last_width = sub1 n
                  (mul1 (Npos ((\x -> 2 Prelude.* x) ((\x -> 2 Prelude.* x)
                    ((\x -> 2 Prelude.* x) 1)))) (sub1 k (Npos 1)))}
  in
  let {
   high_bytes = z_to_little_endian (of_N (sub1 k (Npos 1))) ((\x -> x)
                  ((\x -> 2 Prelude.* x) ((\x -> 2 Prelude.* x)
                  ((\x -> 2 Prelude.* x) 1)))) z}
  in
  let {
   high_part = little_endian_to_Z ((\x -> x) ((\x -> 2 Prelude.* x)
                 ((\x -> 2 Prelude.* x) ((\x -> 2 Prelude.* x) 1))))
                 (reverse0 high_bytes)}
  in
  let {
   last_digit = modulo0
                  (shiftr z
                    (of_N
                      (mul1 (Npos ((\x -> 2 Prelude.* x)
                        ((\x -> 2 Prelude.* x) ((\x -> 2 Prelude.* x) 1))))
                        (sub1 k (Npos 1)))))
                  (pow ((\x -> x) ((\x -> 2 Prelude.* x) 1))
                    (of_N last_width))}
  in
  z_to_bv n
    ((Prelude.+)
      ((Prelude.*) high_part
        (pow ((\x -> x) ((\x -> 2 Prelude.* x) 1)) (of_N last_width)))
      last_digit)

little_bv_to_Z :: N -> Bv -> Prelude.Integer
little_bv_to_Z n bits =
  let {
   k = div
         (add0 n (Npos ((\x -> 2 Prelude.* x Prelude.+ 1)
           ((\x -> 2 Prelude.* x Prelude.+ 1) 1))))
         (Npos ((\x -> 2 Prelude.* x) ((\x -> 2 Prelude.* x)
         ((\x -> 2 Prelude.* x) 1))))}
  in
  let {
   last_width = sub1 n
                  (mul1 (Npos ((\x -> 2 Prelude.* x) ((\x -> 2 Prelude.* x)
                    ((\x -> 2 Prelude.* x) 1)))) (sub1 k (Npos 1)))}
  in
  let {v = bv_unsigned n bits} in
  let {
   last_digit = modulo0 v
                  (pow ((\x -> x) ((\x -> 2 Prelude.* x) 1))
                    (of_N last_width))}
  in
  let {
   high_part = div0 v
                 (pow ((\x -> x) ((\x -> 2 Prelude.* x) 1))
                   (of_N last_width))}
  in
  let {
   high_bytes = reverse0
                  (z_to_little_endian (of_N (sub1 k (Npos 1))) ((\x -> x)
                    ((\x -> 2 Prelude.* x) ((\x -> 2 Prelude.* x)
                    ((\x -> 2 Prelude.* x) 1)))) high_part)}
  in
  little_endian_to_Z ((\x -> x) ((\x -> 2 Prelude.* x) ((\x -> 2 Prelude.* x)
    ((\x -> 2 Prelude.* x) 1))))
    ((Prelude.++) high_bytes ((:) last_digit ([])))

bvn_empty :: Bvn
bvn_empty =
  Bv_to_bvn N0 (z_to_bv N0 0)

bvn_app :: Bvn -> Bvn -> Bvn
bvn_app a b =
  Bv_to_bvn (add0 (bvn_n a) (bvn_n b))
    (bv_concat (add0 (bvn_n a) (bvn_n b)) (bvn_n a) (bvn_n b) (bvn_val a)
      (bvn_val b))

bvn_byte :: Prelude.Integer -> Bvn
bvn_byte z =
  Bv_to_bvn (Npos ((\x -> 2 Prelude.* x) ((\x -> 2 Prelude.* x)
    ((\x -> 2 Prelude.* x) 1))))
    (z_to_bv (Npos ((\x -> 2 Prelude.* x) ((\x -> 2 Prelude.* x)
      ((\x -> 2 Prelude.* x) 1)))) z)

bvn_aligned :: Bvn -> Prelude.Bool
bvn_aligned b =
  eqb0
    (modulo (bvn_n b) (Npos ((\x -> 2 Prelude.* x) ((\x -> 2 Prelude.* x)
      ((\x -> 2 Prelude.* x) 1)))))
    N0

bvn_byte_size :: Bvn -> N
bvn_byte_size b =
  add0
    (div (bvn_n b) (Npos ((\x -> 2 Prelude.* x) ((\x -> 2 Prelude.* x)
      ((\x -> 2 Prelude.* x) 1)))))
    (case bvn_aligned b of {
      Prelude.True -> N0;
      Prelude.False -> Npos 1})

bvn_to_bytes :: Bvn -> (,) (([]) Prelude.Integer) Bvn
bvn_to_bytes b =
  let {n = bvn_n b} in
  let {
   r = modulo n (Npos ((\x -> 2 Prelude.* x) ((\x -> 2 Prelude.* x)
         ((\x -> 2 Prelude.* x) 1))))}
  in
  let {
   m = div n (Npos ((\x -> 2 Prelude.* x) ((\x -> 2 Prelude.* x)
         ((\x -> 2 Prelude.* x) 1))))}
  in
  (,)
  (reverse0
    (z_to_little_endian (of_N m) ((\x -> x) ((\x -> 2 Prelude.* x)
      ((\x -> 2 Prelude.* x) ((\x -> 2 Prelude.* x) 1))))
      (shiftr (bvn_unsigned b) (of_N r))))
  (Bv_to_bvn r (bv_extract (bvn_n b) N0 r (bvn_val b)))

bvn_split :: N -> Bvn -> (,) Bvn Bvn
bvn_split n b =
  let {front = bv_extract (bvn_n b) (sub1 (bvn_n b) n) n (bvn_val b)} in
  let {rest = bv_extract (bvn_n b) N0 (sub1 (bvn_n b) n) (bvn_val b)} in
  (,) (Bv_to_bvn n front) (Bv_to_bvn (sub1 (bvn_n b) n) rest)

bvn_to_chars :: Bvn -> ([]) Prelude.Char
bvn_to_chars b =
  (Prelude.map) (\z -> ascii_of_nat (to_nat2 z))
    (Prelude.fst (bvn_to_bytes b))

cmp :: Prelude.String -> Prelude.String -> Comparison
cmp =
  compare4

list_eqb :: (a1 -> a1 -> Prelude.Bool) -> (([]) a1) -> (([]) a1) ->
            Prelude.Bool
list_eqb eq l1 l2 =
  case l1 of {
   ([]) -> case l2 of {
            ([]) -> Prelude.True;
            (:) _ _ -> Prelude.False};
   (:) x xs ->
    case l2 of {
     ([]) -> Prelude.False;
     (:) y ys -> (Prelude.&&) (eq x y) (list_eqb eq xs ys)}}

lit_beq :: Lit -> Lit -> Prelude.Bool
lit_beq l1 l2 =
  case l1 of {
   Atom a1 ->
    case l2 of {
     Atom a2 ->
      case ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
             a1 a2 of {
       Prelude.True -> Prelude.True;
       Prelude.False -> Prelude.False};
     Integer _ -> Prelude.False};
   Integer i1 ->
    case l2 of {
     Atom _ -> Prelude.False;
     Integer i2 -> eqb1 i1 i2}}

funid_eqb :: FunId -> FunId -> Prelude.Bool
funid_eqb v1 v2 =
  case v1 of {
   (,) fid1 num1 ->
    case v2 of {
     (,) fid2 num2 ->
      (Prelude.&&) ((Prelude.==) fid1 fid2) ((Prelude.==) num1 num2)}}

val_eqb :: Val -> Val -> Prelude.Bool
val_eqb e1 e2 =
  case e1 of {
   VNil -> case e2 of {
            VNil -> Prelude.True;
            _ -> Prelude.False};
   VLit l -> case e2 of {
              VLit l' -> lit_beq l l';
              _ -> Prelude.False};
   VPid _ -> case e2 of {
              VPid _ -> Prelude.True;
              _ -> Prelude.False};
   VCons hd tl ->
    case e2 of {
     VCons hd' tl' -> (Prelude.&&) (val_eqb hd hd') (val_eqb tl tl');
     _ -> Prelude.False};
   VTuple l ->
    case e2 of {
     VTuple l' ->
      let {
       blist l0 l'0 =
         case l0 of {
          ([]) ->
           case l'0 of {
            ([]) -> Prelude.True;
            (:) _ _ -> Prelude.False};
          (:) x xs ->
           case l'0 of {
            ([]) -> Prelude.False;
            (:) x' xs' -> (Prelude.&&) (val_eqb x x') (blist xs xs')}}}
      in blist l l';
     _ -> Prelude.False};
   VMap l ->
    case e2 of {
     VMap l' ->
      let {
       blist l0 l'0 =
         case l0 of {
          ([]) ->
           case l'0 of {
            ([]) -> Prelude.True;
            (:) _ _ -> Prelude.False};
          (:) y0 xs ->
           case y0 of {
            (,) x y ->
             case l'0 of {
              ([]) -> Prelude.False;
              (:) y1 xs' ->
               case y1 of {
                (,) x' y' ->
                 (Prelude.&&) (val_eqb x x')
                   ((Prelude.&&) (val_eqb y y') (blist xs xs'))}}}}}
      in blist l l';
     _ -> Prelude.False};
   VVar v -> case e2 of {
              VVar v' -> (Prelude.==) v v';
              _ -> Prelude.False};
   VFunId v -> case e2 of {
                VFunId v' -> funid_eqb v v';
                _ -> Prelude.False};
   VClos _ id0 _ _ ->
    case e2 of {
     VClos _ id' _ _ -> (Prelude.==) id0 id';
     _ -> Prelude.False};
   VBitstring b1 ->
    case e2 of {
     VBitstring b2 -> bvn_eqb b1 b2;
     _ -> Prelude.False}}

string_ltb :: Prelude.String -> Prelude.String -> Prelude.Bool
string_ltb s1 s2 =
  case cmp s1 s2 of {
   Lt -> Prelude.True;
   _ -> Prelude.False}

lit_ltb :: Lit -> Lit -> Prelude.Bool
lit_ltb l1 l2 =
  case l1 of {
   Atom s ->
    case l2 of {
     Atom s' -> string_ltb s s';
     Integer _ -> Prelude.False};
   Integer x -> case l2 of {
                 Atom _ -> Prelude.True;
                 Integer x' -> ltb1 x x'}}

list_less :: (a1 -> a1 -> Prelude.Bool) -> (a1 -> a1 -> Prelude.Bool) ->
             (([]) a1) -> (([]) a1) -> Prelude.Bool
list_less less eq a b =
  case a of {
   ([]) -> case b of {
            ([]) -> Prelude.False;
            (:) _ _ -> Prelude.True};
   (:) x xs ->
    case b of {
     ([]) -> Prelude.False;
     (:) y ys ->
      case eq x y of {
       Prelude.True -> list_less less eq xs ys;
       Prelude.False -> less x y}}}

val_ltb :: Val -> Val -> Prelude.Bool
val_ltb k v =
  case k of {
   VNil ->
    case v of {
     VCons _ _ -> Prelude.True;
     VBitstring _ -> Prelude.True;
     _ -> Prelude.False};
   VLit l -> case v of {
              VLit l' -> lit_ltb l l';
              _ -> Prelude.True};
   VPid _ ->
    case v of {
     VNil -> Prelude.True;
     VCons _ _ -> Prelude.True;
     VTuple _ -> Prelude.True;
     VMap _ -> Prelude.True;
     VBitstring _ -> Prelude.True;
     _ -> Prelude.False};
   VCons hd tl ->
    case v of {
     VCons hd' tl' ->
      case val_eqb hd hd' of {
       Prelude.True -> val_ltb tl tl';
       Prelude.False -> val_ltb hd hd'};
     VBitstring _ -> Prelude.True;
     _ -> Prelude.False};
   VTuple l ->
    case v of {
     VNil -> Prelude.True;
     VCons _ _ -> Prelude.True;
     VTuple l' ->
      (Prelude.||)
        (ltb ((Data.List.genericLength) l) ((Data.List.genericLength) l'))
        ((Prelude.&&)
          ((Prelude.==) ((Data.List.genericLength) l)
            ((Data.List.genericLength) l'))
          (list_less val_ltb val_eqb l l'));
     VMap _ -> Prelude.True;
     VBitstring _ -> Prelude.True;
     _ -> Prelude.False};
   VMap l ->
    case v of {
     VNil -> Prelude.True;
     VCons _ _ -> Prelude.True;
     VMap l' ->
      (Prelude.||)
        (ltb ((Data.List.genericLength) l) ((Data.List.genericLength) l'))
        ((Prelude.&&)
          ((Prelude.==) ((Data.List.genericLength) l)
            ((Data.List.genericLength) l'))
          ((Prelude.||)
            (let {
              list_less0 l0 l'0 =
                case l0 of {
                 ([]) ->
                  case l'0 of {
                   ([]) -> Prelude.False;
                   (:) _ _ -> Prelude.True};
                 (:) p xs ->
                  case p of {
                   (,) x _ ->
                    case l'0 of {
                     ([]) -> Prelude.False;
                     (:) p0 ys ->
                      case p0 of {
                       (,) x' _ ->
                        case val_eqb x x' of {
                         Prelude.True -> list_less0 xs ys;
                         Prelude.False -> val_ltb x x'}}}}}}
             in list_less0 l l')
            ((Prelude.&&)
              (list_eqb val_eqb ((Prelude.map) Prelude.fst l)
                ((Prelude.map) Prelude.fst l'))
              (let {
                list_less0 l0 l'0 =
                  case l0 of {
                   ([]) ->
                    case l'0 of {
                     ([]) -> Prelude.False;
                     (:) _ _ -> Prelude.True};
                   (:) p xs ->
                    case p of {
                     (,) _ y ->
                      case l'0 of {
                       ([]) -> Prelude.False;
                       (:) p0 ys ->
                        case p0 of {
                         (,) _ y' ->
                          case val_eqb y y' of {
                           Prelude.True -> list_less0 xs ys;
                           Prelude.False -> val_ltb y y'}}}}}}
               in list_less0 l l'))));
     VBitstring _ -> Prelude.True;
     _ -> Prelude.False};
   VClos _ id0 _ _ ->
    case v of {
     VLit _ -> Prelude.False;
     VVar _ -> Prelude.False;
     VFunId _ -> Prelude.False;
     VClos _ id' _ _ -> ltb id0 id';
     _ -> Prelude.True};
   VBitstring b1 ->
    case v of {
     VBitstring b2 -> bvn_ltb b1 b2;
     _ -> Prelude.False};
   _ -> Prelude.False}

map_insert :: Val -> Val -> (([]) ((,) Val Val)) -> ([]) ((,) Val Val)
map_insert k v m =
  case m of {
   ([]) -> (:) ((,) k v) ([]);
   (:) p ms ->
    case p of {
     (,) k' v' ->
      case val_ltb k k' of {
       Prelude.True -> (:) ((,) k v) ((:) ((,) k' v') ms);
       Prelude.False ->
        case val_eqb k k' of {
         Prelude.True -> m;
         Prelude.False -> (:) ((,) k' v') (map_insert k v ms)}}}}

map_put :: Val -> Val -> (([]) ((,) Val Val)) -> ([]) ((,) Val Val)
map_put k v m =
  case m of {
   ([]) -> (:) ((,) k v) ([]);
   (:) p ms ->
    case p of {
     (,) k' v' ->
      case val_ltb k k' of {
       Prelude.True -> (:) ((,) k v) ((:) ((,) k' v') ms);
       Prelude.False ->
        case val_eqb k k' of {
         Prelude.True -> (:) ((,) k v) ms;
         Prelude.False -> (:) ((,) k' v') (map_put k v ms)}}}}

map_get :: Val -> (([]) ((,) Val Val)) -> Prelude.Maybe Val
map_get k m =
  case m of {
   ([]) -> Prelude.Nothing;
   (:) p ms ->
    case p of {
     (,) k' v' ->
      case val_ltb k' k of {
       Prelude.True -> map_get k ms;
       Prelude.False ->
        case val_eqb k k' of {
         Prelude.True -> Prelude.Just v';
         Prelude.False -> Prelude.Nothing}}}}

make_val_map :: (([]) ((,) Val Val)) -> ([]) ((,) Val Val)
make_val_map l =
  case l of {
   ([]) -> ([]);
   (:) p vs -> case p of {
                (,) k v -> map_insert k v (make_val_map vs)}}

flatten_list :: (([]) ((,) a1 a1)) -> ([]) a1
flatten_list l =
  case l of {
   ([]) -> ([]);
   (:) p xs -> case p of {
                (,) x y -> (:) x ((:) y (flatten_list xs))}}

deflatten_list :: (([]) a1) -> ([]) ((,) a1 a1)
deflatten_list l =
  case l of {
   ([]) -> ([]);
   (:) x l0 ->
    case l0 of {
     ([]) -> ([]);
     (:) y xs -> (:) ((,) x y) (deflatten_list xs)}}

decode_int :: N -> BinSign -> BinEnd -> Bv -> Prelude.Integer
decode_int w sign endi bits =
  let {
   raw = case endi of {
          LittleEndian -> z_to_bv w (little_bv_to_Z w bits);
          _ -> bits}}
  in
  case sign of {
   Signed -> bv_signed w raw;
   Unsigned -> bv_unsigned w raw}

data Match a =
   Matches a
 | NotMatches
 | NotSupported

bind_match :: (Match a1) -> (a1 -> Match a2) -> Match a2
bind_match r f =
  case r of {
   Matches a -> f a;
   NotMatches -> NotMatches;
   NotSupported -> NotSupported}

match_and :: (a1 -> a2 -> a3) -> (Match a1) -> (Match a2) -> Match a3
match_and f r1 r2 =
  case r1 of {
   Matches a ->
    case r2 of {
     Matches b -> Matches (f a b);
     NotMatches -> NotMatches;
     NotSupported -> NotSupported};
   NotMatches -> case r2 of {
                  NotSupported -> NotSupported;
                  _ -> NotMatches};
   NotSupported -> NotSupported}

decode_bits :: Bvn -> BinType -> N -> BinSign -> BinEnd -> Match Val
decode_bits bits type0 unit0 sign endi =
  case type0 of {
   IntType -> Matches (VLit (Integer
    (decode_int (bvn_n bits) sign endi (bvn_val bits))));
   BinaryType ->
    case eqb0 (modulo (bvn_n bits) unit0) N0 of {
     Prelude.True -> Matches (VBitstring bits);
     Prelude.False -> NotMatches};
   BitstringType -> Matches (VBitstring bits);
   _ -> NotSupported}

match_pattern :: Pat -> Val -> Match (([]) Val)
match_pattern p e =
  case p of {
   PVar -> Matches ((:) e ([]));
   PLit l0 ->
    case e of {
     VLit l ->
      case lit_beq l l0 of {
       Prelude.True -> Matches ([]);
       Prelude.False -> NotMatches};
     _ -> NotMatches};
   PCons p1 p2 ->
    case e of {
     VCons v1 v2 ->
      match_and (Prelude.++) (match_pattern p1 v1) (match_pattern p2 v2);
     _ -> NotMatches};
   PTuple pl ->
    case e of {
     VTuple vl ->
      let {
       match_and_bind_elements pl0 vl0 =
         case pl0 of {
          ([]) -> case vl0 of {
                   ([]) -> Matches ([]);
                   (:) _ _ -> NotMatches};
          (:) p0 ps ->
           case vl0 of {
            ([]) -> NotMatches;
            (:) v vs ->
             match_and (Prelude.++) (match_pattern p0 v)
               (match_and_bind_elements ps vs)}}}
      in match_and_bind_elements pl vl;
     _ -> NotMatches};
   PMap pl ->
    case e of {
     VMap vl ->
      let {
       match_and_bind_elements pl0 vl0 =
         case pl0 of {
          ([]) -> case vl0 of {
                   ([]) -> Matches ([]);
                   (:) _ _ -> NotMatches};
          (:) y ps ->
           case y of {
            (,) p1 p2 ->
             case vl0 of {
              ([]) -> NotMatches;
              (:) y0 vs ->
               case y0 of {
                (,) v1 v2 ->
                 match_and (Prelude.++)
                   (match_and (Prelude.++) (match_pattern p1 v1)
                     (match_pattern p2 v2))
                   (match_and_bind_elements ps vs)}}}}}
      in match_and_bind_elements pl vl;
     _ -> NotMatches};
   PNil -> case e of {
            VNil -> Matches ([]);
            _ -> NotMatches};
   PBin segs ->
    case e of {
     VBitstring bits ->
      let {
       match_segs l bits0 =
         case l of {
          ([]) ->
           case eqb0 (bvn_n bits0) N0 of {
            Prelude.True -> Matches ([]);
            Prelude.False -> NotMatches};
          (:) s segs0 ->
           case s of {
            Build_Segment pv seg_size0 u ty sg endi ->
             case seg_size0 of {
              VLit sz ->
               case (Prelude.&&) (null segs0) (lit_beq sz (Atom "all")) of {
                Prelude.True ->
                 bind_match (decode_bits bits0 ty (of_nat u) sg endi)
                   (match_pattern pv);
                Prelude.False ->
                 case sz of {
                  Atom _ -> NotMatches;
                  Integer n ->
                   let {total = mul1 (to_N n) (of_nat u)} in
                   case (Prelude.||) (ltb1 n 0) (ltb0 (bvn_n bits0) total) of {
                    Prelude.True -> NotMatches;
                    Prelude.False ->
                     case bvn_split total bits0 of {
                      (,) front rest ->
                       match_and (Prelude.++)
                         (bind_match
                           (decode_bits front ty (of_nat u) sg endi)
                           (match_pattern pv))
                         (match_segs segs0 rest)}}}};
              _ -> NotMatches}}}}
      in match_segs segs bits;
     _ -> NotMatches}}

match_pattern_list :: (([]) Pat) -> ValSeq -> Match (([]) Val)
match_pattern_list pl vl =
  case pl of {
   ([]) -> case vl of {
            ([]) -> Matches ([]);
            (:) _ _ -> NotMatches};
   (:) p ps ->
    case vl of {
     ([]) -> NotMatches;
     (:) v vs ->
      match_and (Prelude.++) (match_pattern p v) (match_pattern_list ps vs)}}

data SideEffectId =
   Input
 | Output
 | AtomCreation

type SideEffect = (,) SideEffectId (([]) Val)

data PrimopCode =
   PMatchFail
 | PRaise
 | PNothing
 | PRecvNext
 | PPeekMsg
 | PRemoveMsg
 | PRecvWaitTimeout

data BIFCode =
   BPlus
 | BMinus
 | BMult
 | BDivide
 | BRem
 | BDiv
 | BSl
 | BSr
 | BAbs
 | BBXor
 | BBNot
 | BBOr
 | BBAnd
 | BFwrite
 | BFread
 | BAnd
 | BOr
 | BNot
 | BXor
 | BEq
 | BTypeEq
 | BNeq
 | BTypeNeq
 | BApp
 | BMinusMinus
 | BSplit
 | BMember
 | BKeyfind
 | BKeymember
 | BReverse
 | BTupleToList
 | BListToTuple
 | BListToAtom
 | BIntegerToList
 | BListToInteger
 | BBinaryToInteger
 | BAtomToList
 | BBinaryToAtom
 | BListToBinary
 | BIolistToBinary
 | BIolistSize
 | BLt
 | BLe
 | BGt
 | BGe
 | BLength
 | BTupleSize
 | BTl
 | BHd
 | BElement
 | BSetElement
 | BIsNumber
 | BIsInteger
 | BIsAtom
 | BIsBoolean
 | BIsBinary
 | BIsBitstring
 | BIsList
 | BIsTuple
 | BIsFunction
 | BIsMap
 | BIsPid
 | BIsPort
 | BError
 | BExit
 | BThrow
 | BSend
 | BSpawn
 | BSpawnLink
 | BProcessFlag
 | BSelf
 | BLink
 | BUnLink
 | BNothing
 | BFunInfo
 | BGet
 | BPut
 | BByteSize
 | BBitSize
 | BBinaryToList
 | BBitstringToList
 | BDeleteElement
 | BInsertElement
 | BMakeTuple
 | BSize
 | BMapSize
 | BFromKeys
 | BMax
 | BMin
 | BSplitBinary

convert_primop_to_code :: Prelude.String -> PrimopCode
convert_primop_to_code s =
  case ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool) s
         "match_fail" of {
   Prelude.True -> PMatchFail;
   Prelude.False ->
    case ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool) s
           "raise" of {
     Prelude.True -> PRaise;
     Prelude.False ->
      case ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
             s "recv_next" of {
       Prelude.True -> PRecvNext;
       Prelude.False ->
        case ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
               s "recv_peek_message" of {
         Prelude.True -> PPeekMsg;
         Prelude.False ->
          case ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                 s "remove_message" of {
           Prelude.True -> PRemoveMsg;
           Prelude.False ->
            case ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                   s "recv_wait_timeout" of {
             Prelude.True -> PRecvWaitTimeout;
             Prelude.False -> PNothing}}}}}}

convert_string_to_code :: ((,) Prelude.String Prelude.String) -> BIFCode
convert_string_to_code pat =
  case pat of {
   (,) sf sn ->
    case ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
           sf "erlang" of {
     Prelude.True ->
      case ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
             sn "+" of {
       Prelude.True -> BPlus;
       Prelude.False ->
        case ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
               sn "-" of {
         Prelude.True -> BMinus;
         Prelude.False ->
          case ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                 sn "*" of {
           Prelude.True -> BMult;
           Prelude.False ->
            case ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                   sn "/" of {
             Prelude.True -> BDivide;
             Prelude.False ->
              case ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                     sn "bsl" of {
               Prelude.True -> BSl;
               Prelude.False ->
                case ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                       sn "bsr" of {
                 Prelude.True -> BSr;
                 Prelude.False ->
                  case ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                         sn "rem" of {
                   Prelude.True -> BRem;
                   Prelude.False ->
                    case ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                           sn "div" of {
                     Prelude.True -> BDiv;
                     Prelude.False ->
                      case ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                             sn "abs" of {
                       Prelude.True -> BAbs;
                       Prelude.False ->
                        case ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                               sn "bxor" of {
                         Prelude.True -> BBXor;
                         Prelude.False ->
                          case ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                 sn "bnot" of {
                           Prelude.True -> BBNot;
                           Prelude.False ->
                            case ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                   sn "band" of {
                             Prelude.True -> BBAnd;
                             Prelude.False ->
                              case ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                     sn "bor" of {
                               Prelude.True -> BBOr;
                               Prelude.False ->
                                case ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                       sn "and" of {
                                 Prelude.True -> BAnd;
                                 Prelude.False ->
                                  case ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                         sn "or" of {
                                   Prelude.True -> BOr;
                                   Prelude.False ->
                                    case ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                           sn "not" of {
                                     Prelude.True -> BNot;
                                     Prelude.False ->
                                      case ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                             sn "xor" of {
                                       Prelude.True -> BXor;
                                       Prelude.False ->
                                        case ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                               sn "==" of {
                                         Prelude.True -> BEq;
                                         Prelude.False ->
                                          case ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                                 sn "=:=" of {
                                           Prelude.True -> BTypeEq;
                                           Prelude.False ->
                                            case ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                                   sn "/=" of {
                                             Prelude.True -> BNeq;
                                             Prelude.False ->
                                              case ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                                     sn "=/=" of {
                                               Prelude.True -> BTypeNeq;
                                               Prelude.False ->
                                                case ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                                       sn "++" of {
                                                 Prelude.True -> BApp;
                                                 Prelude.False ->
                                                  case ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                                         sn "--" of {
                                                   Prelude.True ->
                                                    BMinusMinus;
                                                   Prelude.False ->
                                                    case ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                                           sn "tuple_to_list" of {
                                                     Prelude.True ->
                                                      BTupleToList;
                                                     Prelude.False ->
                                                      case ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                                             sn
                                                             "list_to_tuple" of {
                                                       Prelude.True ->
                                                        BListToTuple;
                                                       Prelude.False ->
                                                        case ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                                               sn
                                                               "list_to_atom" of {
                                                         Prelude.True ->
                                                          BListToAtom;
                                                         Prelude.False ->
                                                          case ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                                                 sn
                                                                 "integer_to_list" of {
                                                           Prelude.True ->
                                                            BIntegerToList;
                                                           Prelude.False ->
                                                            case ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                                                   sn "<" of {
                                                             Prelude.True ->
                                                              BLt;
                                                             Prelude.False ->
                                                              case ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                                                    sn ">" of {
                                                               Prelude.True ->
                                                                BGt;
                                                               Prelude.False ->
                                                                case 
                                                                ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                                                  sn "=<" of {
                                                                 Prelude.True ->
                                                                  BLe;
                                                                 Prelude.False ->
                                                                  case 
                                                                  ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                                                    sn ">=" of {
                                                                   Prelude.True ->
                                                                    BGe;
                                                                   Prelude.False ->
                                                                    case 
                                                                    ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                                                    sn
                                                                    "length" of {
                                                                     Prelude.True ->
                                                                    BLength;
                                                                     Prelude.False ->
                                                                    case 
                                                                    ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                                                    sn
                                                                    "tuple_size" of {
                                                                     Prelude.True ->
                                                                    BTupleSize;
                                                                     Prelude.False ->
                                                                    case 
                                                                    ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                                                    sn "hd" of {
                                                                     Prelude.True ->
                                                                    BHd;
                                                                     Prelude.False ->
                                                                    case 
                                                                    ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                                                    sn "tl" of {
                                                                     Prelude.True ->
                                                                    BTl;
                                                                     Prelude.False ->
                                                                    case 
                                                                    ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                                                    sn
                                                                    "element" of {
                                                                     Prelude.True ->
                                                                    BElement;
                                                                     Prelude.False ->
                                                                    case 
                                                                    ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                                                    sn
                                                                    "setelement" of {
                                                                     Prelude.True ->
                                                                    BSetElement;
                                                                     Prelude.False ->
                                                                    case 
                                                                    ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                                                    sn
                                                                    "is_number" of {
                                                                     Prelude.True ->
                                                                    BIsNumber;
                                                                     Prelude.False ->
                                                                    case 
                                                                    ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                                                    sn
                                                                    "is_integer" of {
                                                                     Prelude.True ->
                                                                    BIsInteger;
                                                                     Prelude.False ->
                                                                    case 
                                                                    ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                                                    sn
                                                                    "is_atom" of {
                                                                     Prelude.True ->
                                                                    BIsAtom;
                                                                     Prelude.False ->
                                                                    case 
                                                                    ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                                                    sn
                                                                    "is_boolean" of {
                                                                     Prelude.True ->
                                                                    BIsBoolean;
                                                                     Prelude.False ->
                                                                    case 
                                                                    ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                                                    sn
                                                                    "is_list" of {
                                                                     Prelude.True ->
                                                                    BIsList;
                                                                     Prelude.False ->
                                                                    case 
                                                                    ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                                                    sn
                                                                    "is_tuple" of {
                                                                     Prelude.True ->
                                                                    BIsTuple;
                                                                     Prelude.False ->
                                                                    case 
                                                                    ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                                                    sn
                                                                    "fun_info" of {
                                                                     Prelude.True ->
                                                                    BFunInfo;
                                                                     Prelude.False ->
                                                                    case 
                                                                    ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                                                    sn
                                                                    "error" of {
                                                                     Prelude.True ->
                                                                    BError;
                                                                     Prelude.False ->
                                                                    case 
                                                                    ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                                                    sn "exit" of {
                                                                     Prelude.True ->
                                                                    BExit;
                                                                     Prelude.False ->
                                                                    case 
                                                                    ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                                                    sn
                                                                    "throw" of {
                                                                     Prelude.True ->
                                                                    BThrow;
                                                                     Prelude.False ->
                                                                    case 
                                                                    ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                                                    sn "!" of {
                                                                     Prelude.True ->
                                                                    BSend;
                                                                     Prelude.False ->
                                                                    case 
                                                                    ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                                                    sn
                                                                    "spawn" of {
                                                                     Prelude.True ->
                                                                    BSpawn;
                                                                     Prelude.False ->
                                                                    case 
                                                                    ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                                                    sn
                                                                    "spawn_link" of {
                                                                     Prelude.True ->
                                                                    BSpawnLink;
                                                                     Prelude.False ->
                                                                    case 
                                                                    ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                                                    sn
                                                                    "process_flag" of {
                                                                     Prelude.True ->
                                                                    BProcessFlag;
                                                                     Prelude.False ->
                                                                    case 
                                                                    ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                                                    sn "self" of {
                                                                     Prelude.True ->
                                                                    BSelf;
                                                                     Prelude.False ->
                                                                    case 
                                                                    ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                                                    sn "link" of {
                                                                     Prelude.True ->
                                                                    BLink;
                                                                     Prelude.False ->
                                                                    case 
                                                                    ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                                                    sn
                                                                    "unlink" of {
                                                                     Prelude.True ->
                                                                    BUnLink;
                                                                     Prelude.False ->
                                                                    case 
                                                                    ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                                                    sn
                                                                    "is_bitstring" of {
                                                                     Prelude.True ->
                                                                    BIsBitstring;
                                                                     Prelude.False ->
                                                                    case 
                                                                    ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                                                    sn
                                                                    "is_binary" of {
                                                                     Prelude.True ->
                                                                    BIsBinary;
                                                                     Prelude.False ->
                                                                    case 
                                                                    ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                                                    sn
                                                                    "byte_size" of {
                                                                     Prelude.True ->
                                                                    BByteSize;
                                                                     Prelude.False ->
                                                                    case 
                                                                    ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                                                    sn
                                                                    "bit_size" of {
                                                                     Prelude.True ->
                                                                    BBitSize;
                                                                     Prelude.False ->
                                                                    case 
                                                                    ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                                                    sn
                                                                    "binary_to_list" of {
                                                                     Prelude.True ->
                                                                    BBinaryToList;
                                                                     Prelude.False ->
                                                                    case 
                                                                    ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                                                    sn
                                                                    "bitstring_to_list" of {
                                                                     Prelude.True ->
                                                                    BBitstringToList;
                                                                     Prelude.False ->
                                                                    case 
                                                                    ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                                                    sn
                                                                    "split_binary" of {
                                                                     Prelude.True ->
                                                                    BSplitBinary;
                                                                     Prelude.False ->
                                                                    case 
                                                                    ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                                                    sn
                                                                    "iolist_to_binary" of {
                                                                     Prelude.True ->
                                                                    BIolistToBinary;
                                                                     Prelude.False ->
                                                                    case 
                                                                    ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                                                    sn
                                                                    "iolist_size" of {
                                                                     Prelude.True ->
                                                                    BIolistSize;
                                                                     Prelude.False ->
                                                                    case 
                                                                    ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                                                    sn
                                                                    "list_to_binary" of {
                                                                     Prelude.True ->
                                                                    BListToBinary;
                                                                     Prelude.False ->
                                                                    case 
                                                                    ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                                                    sn
                                                                    "list_to_integer" of {
                                                                     Prelude.True ->
                                                                    BListToInteger;
                                                                     Prelude.False ->
                                                                    case 
                                                                    ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                                                    sn
                                                                    "binary_to_integer" of {
                                                                     Prelude.True ->
                                                                    BBinaryToInteger;
                                                                     Prelude.False ->
                                                                    case 
                                                                    ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                                                    sn
                                                                    "atom_to_list" of {
                                                                     Prelude.True ->
                                                                    BAtomToList;
                                                                     Prelude.False ->
                                                                    case 
                                                                    ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                                                    sn
                                                                    "binary_to_atom" of {
                                                                     Prelude.True ->
                                                                    BBinaryToAtom;
                                                                     Prelude.False ->
                                                                    case 
                                                                    ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                                                    sn
                                                                    "is_function" of {
                                                                     Prelude.True ->
                                                                    BIsFunction;
                                                                     Prelude.False ->
                                                                    case 
                                                                    ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                                                    sn
                                                                    "is_map" of {
                                                                     Prelude.True ->
                                                                    BIsMap;
                                                                     Prelude.False ->
                                                                    case 
                                                                    ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                                                    sn
                                                                    "is_pid" of {
                                                                     Prelude.True ->
                                                                    BIsPid;
                                                                     Prelude.False ->
                                                                    case 
                                                                    ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                                                    sn
                                                                    "is_port" of {
                                                                     Prelude.True ->
                                                                    BIsPort;
                                                                     Prelude.False ->
                                                                    case 
                                                                    ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                                                    sn
                                                                    "delete_element" of {
                                                                     Prelude.True ->
                                                                    BDeleteElement;
                                                                     Prelude.False ->
                                                                    case 
                                                                    ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                                                    sn
                                                                    "insert_element" of {
                                                                     Prelude.True ->
                                                                    BInsertElement;
                                                                     Prelude.False ->
                                                                    case 
                                                                    ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                                                    sn
                                                                    "make_tuple" of {
                                                                     Prelude.True ->
                                                                    BMakeTuple;
                                                                     Prelude.False ->
                                                                    case 
                                                                    ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                                                    sn "size" of {
                                                                     Prelude.True ->
                                                                    BSize;
                                                                     Prelude.False ->
                                                                    case 
                                                                    ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                                                    sn
                                                                    "map_size" of {
                                                                     Prelude.True ->
                                                                    BMapSize;
                                                                     Prelude.False ->
                                                                    case 
                                                                    ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                                                    sn "max" of {
                                                                     Prelude.True ->
                                                                    BMax;
                                                                     Prelude.False ->
                                                                    case 
                                                                    ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                                                    sn "min" of {
                                                                     Prelude.True ->
                                                                    BMin;
                                                                     Prelude.False ->
                                                                    BNothing}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}};
     Prelude.False ->
      case ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
             sf "io" of {
       Prelude.True ->
        case ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
               sn "fwrite" of {
         Prelude.True -> BFwrite;
         Prelude.False ->
          case ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                 sn "fread" of {
           Prelude.True -> BFread;
           Prelude.False -> BNothing}};
       Prelude.False ->
        case ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
               sf "lists" of {
         Prelude.True ->
          case ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                 sn "split" of {
           Prelude.True -> BSplit;
           Prelude.False ->
            case ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                   sn "member" of {
             Prelude.True -> BMember;
             Prelude.False ->
              case ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                     sn "keyfind" of {
               Prelude.True -> BKeyfind;
               Prelude.False ->
                case ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                       sn "keymember" of {
                 Prelude.True -> BKeymember;
                 Prelude.False ->
                  case ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                         sn "reverse" of {
                   Prelude.True -> BReverse;
                   Prelude.False -> BNothing}}}}};
         Prelude.False ->
          case ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                 sf "maps" of {
           Prelude.True ->
            case ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                   sn "get" of {
             Prelude.True -> BGet;
             Prelude.False ->
              case ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                     sn "put" of {
               Prelude.True -> BPut;
               Prelude.False ->
                case ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                       sn "from_keys" of {
                 Prelude.True -> BFromKeys;
                 Prelude.False -> BNothing}}};
           Prelude.False -> BNothing}}}}}

eval_arith :: Prelude.String -> Prelude.String -> (([]) Val) -> Redex
eval_arith mname fname params =
  case convert_string_to_code ((,) mname fname) of {
   BPlus ->
    case params of {
     ([]) -> RExc (undef (VLit (Atom fname)));
     (:) a l ->
      case a of {
       VLit l0 ->
        case l0 of {
         Atom _ ->
          case l of {
           ([]) -> RExc
            (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ([])))));
           (:) b l1 ->
            case l1 of {
             ([]) -> RExc
              (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
                ([]))))));
             (:) _ _ -> RExc (undef (VLit (Atom fname)))}};
         Integer a0 ->
          case l of {
           ([]) -> RValSeq ((:) (VLit (Integer a0)) ([]));
           (:) b l1 ->
            case b of {
             VLit l2 ->
              case l2 of {
               Atom _ ->
                case l1 of {
                 ([]) -> RExc
                  (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
                    ([]))))));
                 (:) _ _ -> RExc (undef (VLit (Atom fname)))};
               Integer b0 ->
                case l1 of {
                 ([]) -> RValSeq ((:) (VLit (Integer ((Prelude.+) a0 b0)))
                  ([]));
                 (:) _ _ -> RExc (undef (VLit (Atom fname)))}};
             VTuple _ ->
              case l1 of {
               ([]) -> RExc
                (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
                  ([]))))));
               (:) _ _ -> RExc (undef (VLit (Atom fname)))};
             VMap _ ->
              case l1 of {
               ([]) -> RExc
                (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
                  ([]))))));
               (:) _ _ -> RExc (undef (VLit (Atom fname)))};
             _ ->
              case l1 of {
               ([]) -> RExc
                (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
                  ([]))))));
               (:) _ _ -> RExc (undef (VLit (Atom fname)))}}}};
       VTuple _ ->
        case l of {
         ([]) -> RExc
          (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ([])))));
         (:) b l1 ->
          case l1 of {
           ([]) -> RExc
            (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
              ([]))))));
           (:) _ _ -> RExc (undef (VLit (Atom fname)))}};
       VMap _ ->
        case l of {
         ([]) -> RExc
          (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ([])))));
         (:) b l1 ->
          case l1 of {
           ([]) -> RExc
            (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
              ([]))))));
           (:) _ _ -> RExc (undef (VLit (Atom fname)))}};
       _ ->
        case l of {
         ([]) -> RExc
          (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ([])))));
         (:) b l0 ->
          case l0 of {
           ([]) -> RExc
            (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
              ([]))))));
           (:) _ _ -> RExc (undef (VLit (Atom fname)))}}}};
   BMinus ->
    case params of {
     ([]) -> RExc (undef (VLit (Atom fname)));
     (:) a l ->
      case a of {
       VLit l0 ->
        case l0 of {
         Atom _ ->
          case l of {
           ([]) -> RExc
            (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ([])))));
           (:) b l1 ->
            case l1 of {
             ([]) -> RExc
              (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
                ([]))))));
             (:) _ _ -> RExc (undef (VLit (Atom fname)))}};
         Integer a0 ->
          case l of {
           ([]) -> RValSeq ((:) (VLit (Integer ((Prelude.-) 0 a0))) ([]));
           (:) b l1 ->
            case b of {
             VLit l2 ->
              case l2 of {
               Atom _ ->
                case l1 of {
                 ([]) -> RExc
                  (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
                    ([]))))));
                 (:) _ _ -> RExc (undef (VLit (Atom fname)))};
               Integer b0 ->
                case l1 of {
                 ([]) -> RValSeq ((:) (VLit (Integer ((Prelude.-) a0 b0)))
                  ([]));
                 (:) _ _ -> RExc (undef (VLit (Atom fname)))}};
             VTuple _ ->
              case l1 of {
               ([]) -> RExc
                (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
                  ([]))))));
               (:) _ _ -> RExc (undef (VLit (Atom fname)))};
             VMap _ ->
              case l1 of {
               ([]) -> RExc
                (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
                  ([]))))));
               (:) _ _ -> RExc (undef (VLit (Atom fname)))};
             _ ->
              case l1 of {
               ([]) -> RExc
                (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
                  ([]))))));
               (:) _ _ -> RExc (undef (VLit (Atom fname)))}}}};
       VTuple _ ->
        case l of {
         ([]) -> RExc
          (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ([])))));
         (:) b l1 ->
          case l1 of {
           ([]) -> RExc
            (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
              ([]))))));
           (:) _ _ -> RExc (undef (VLit (Atom fname)))}};
       VMap _ ->
        case l of {
         ([]) -> RExc
          (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ([])))));
         (:) b l1 ->
          case l1 of {
           ([]) -> RExc
            (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
              ([]))))));
           (:) _ _ -> RExc (undef (VLit (Atom fname)))}};
       _ ->
        case l of {
         ([]) -> RExc
          (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ([])))));
         (:) b l0 ->
          case l0 of {
           ([]) -> RExc
            (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
              ([]))))));
           (:) _ _ -> RExc (undef (VLit (Atom fname)))}}}};
   BMult ->
    case params of {
     ([]) -> RExc (undef (VLit (Atom fname)));
     (:) a l ->
      case a of {
       VLit l0 ->
        case l0 of {
         Atom _ ->
          case l of {
           ([]) -> RExc (undef (VLit (Atom fname)));
           (:) b l1 ->
            case l1 of {
             ([]) -> RExc
              (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
                ([]))))));
             (:) _ _ -> RExc (undef (VLit (Atom fname)))}};
         Integer a0 ->
          case l of {
           ([]) -> RExc (undef (VLit (Atom fname)));
           (:) b l1 ->
            case b of {
             VLit l2 ->
              case l2 of {
               Atom _ ->
                case l1 of {
                 ([]) -> RExc
                  (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
                    ([]))))));
                 (:) _ _ -> RExc (undef (VLit (Atom fname)))};
               Integer b0 ->
                case l1 of {
                 ([]) -> RValSeq ((:) (VLit (Integer ((Prelude.*) a0 b0)))
                  ([]));
                 (:) _ _ -> RExc (undef (VLit (Atom fname)))}};
             VTuple _ ->
              case l1 of {
               ([]) -> RExc
                (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
                  ([]))))));
               (:) _ _ -> RExc (undef (VLit (Atom fname)))};
             VMap _ ->
              case l1 of {
               ([]) -> RExc
                (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
                  ([]))))));
               (:) _ _ -> RExc (undef (VLit (Atom fname)))};
             _ ->
              case l1 of {
               ([]) -> RExc
                (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
                  ([]))))));
               (:) _ _ -> RExc (undef (VLit (Atom fname)))}}}};
       VTuple _ ->
        case l of {
         ([]) -> RExc (undef (VLit (Atom fname)));
         (:) b l1 ->
          case l1 of {
           ([]) -> RExc
            (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
              ([]))))));
           (:) _ _ -> RExc (undef (VLit (Atom fname)))}};
       VMap _ ->
        case l of {
         ([]) -> RExc (undef (VLit (Atom fname)));
         (:) b l1 ->
          case l1 of {
           ([]) -> RExc
            (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
              ([]))))));
           (:) _ _ -> RExc (undef (VLit (Atom fname)))}};
       _ ->
        case l of {
         ([]) -> RExc (undef (VLit (Atom fname)));
         (:) b l0 ->
          case l0 of {
           ([]) -> RExc
            (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
              ([]))))));
           (:) _ _ -> RExc (undef (VLit (Atom fname)))}}}};
   BDivide ->
    case params of {
     ([]) -> RExc (undef (VLit (Atom fname)));
     (:) a l ->
      case a of {
       VLit l0 ->
        case l0 of {
         Atom _ ->
          case l of {
           ([]) -> RExc (undef (VLit (Atom fname)));
           (:) b l1 ->
            case l1 of {
             ([]) -> RExc
              (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
                ([]))))));
             (:) _ _ -> RExc (undef (VLit (Atom fname)))}};
         Integer a0 ->
          case l of {
           ([]) -> RExc (undef (VLit (Atom fname)));
           (:) b l1 ->
            case b of {
             VLit l2 ->
              case l2 of {
               Atom _ ->
                case l1 of {
                 ([]) -> RExc
                  (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
                    ([]))))));
                 (:) _ _ -> RExc (undef (VLit (Atom fname)))};
               Integer b0 ->
                (\fO fP fN n -> if n Prelude.== 0 then fO () else
                   if n Prelude.> 0 then fP n else
                   fN (Prelude.negate n))
                  (\_ ->
                  case l1 of {
                   ([]) -> RExc
                    (badarith (VTuple ((:) (VLit (Atom fname)) ((:) (VLit
                      (Integer a0)) ((:) (VLit (Integer 0)) ([]))))));
                   (:) _ _ -> RExc (undef (VLit (Atom fname)))})
                  (\_ ->
                  case l1 of {
                   ([]) -> RValSeq ((:) (VLit (Integer (div0 a0 b0))) ([]));
                   (:) _ _ -> RExc (undef (VLit (Atom fname)))})
                  (\_ ->
                  case l1 of {
                   ([]) -> RValSeq ((:) (VLit (Integer (div0 a0 b0))) ([]));
                   (:) _ _ -> RExc (undef (VLit (Atom fname)))})
                  b0};
             VTuple _ ->
              case l1 of {
               ([]) -> RExc
                (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
                  ([]))))));
               (:) _ _ -> RExc (undef (VLit (Atom fname)))};
             VMap _ ->
              case l1 of {
               ([]) -> RExc
                (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
                  ([]))))));
               (:) _ _ -> RExc (undef (VLit (Atom fname)))};
             _ ->
              case l1 of {
               ([]) -> RExc
                (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
                  ([]))))));
               (:) _ _ -> RExc (undef (VLit (Atom fname)))}}}};
       VTuple _ ->
        case l of {
         ([]) -> RExc (undef (VLit (Atom fname)));
         (:) b l1 ->
          case l1 of {
           ([]) -> RExc
            (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
              ([]))))));
           (:) _ _ -> RExc (undef (VLit (Atom fname)))}};
       VMap _ ->
        case l of {
         ([]) -> RExc (undef (VLit (Atom fname)));
         (:) b l1 ->
          case l1 of {
           ([]) -> RExc
            (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
              ([]))))));
           (:) _ _ -> RExc (undef (VLit (Atom fname)))}};
       _ ->
        case l of {
         ([]) -> RExc (undef (VLit (Atom fname)));
         (:) b l0 ->
          case l0 of {
           ([]) -> RExc
            (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
              ([]))))));
           (:) _ _ -> RExc (undef (VLit (Atom fname)))}}}};
   BRem ->
    case params of {
     ([]) -> RExc (undef (VLit (Atom fname)));
     (:) a l ->
      case a of {
       VLit l0 ->
        case l0 of {
         Atom _ ->
          case l of {
           ([]) -> RExc (undef (VLit (Atom fname)));
           (:) b l1 ->
            case l1 of {
             ([]) -> RExc
              (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
                ([]))))));
             (:) _ _ -> RExc (undef (VLit (Atom fname)))}};
         Integer a0 ->
          case l of {
           ([]) -> RExc (undef (VLit (Atom fname)));
           (:) b l1 ->
            case b of {
             VLit l2 ->
              case l2 of {
               Atom _ ->
                case l1 of {
                 ([]) -> RExc
                  (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
                    ([]))))));
                 (:) _ _ -> RExc (undef (VLit (Atom fname)))};
               Integer b0 ->
                (\fO fP fN n -> if n Prelude.== 0 then fO () else
                   if n Prelude.> 0 then fP n else
                   fN (Prelude.negate n))
                  (\_ ->
                  case l1 of {
                   ([]) -> RExc
                    (badarith (VTuple ((:) (VLit (Atom fname)) ((:) (VLit
                      (Integer a0)) ((:) (VLit (Integer 0)) ([]))))));
                   (:) _ _ -> RExc (undef (VLit (Atom fname)))})
                  (\_ ->
                  case l1 of {
                   ([]) -> RValSeq ((:) (VLit (Integer (rem a0 b0))) ([]));
                   (:) _ _ -> RExc (undef (VLit (Atom fname)))})
                  (\_ ->
                  case l1 of {
                   ([]) -> RValSeq ((:) (VLit (Integer (rem a0 b0))) ([]));
                   (:) _ _ -> RExc (undef (VLit (Atom fname)))})
                  b0};
             VTuple _ ->
              case l1 of {
               ([]) -> RExc
                (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
                  ([]))))));
               (:) _ _ -> RExc (undef (VLit (Atom fname)))};
             VMap _ ->
              case l1 of {
               ([]) -> RExc
                (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
                  ([]))))));
               (:) _ _ -> RExc (undef (VLit (Atom fname)))};
             _ ->
              case l1 of {
               ([]) -> RExc
                (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
                  ([]))))));
               (:) _ _ -> RExc (undef (VLit (Atom fname)))}}}};
       VTuple _ ->
        case l of {
         ([]) -> RExc (undef (VLit (Atom fname)));
         (:) b l1 ->
          case l1 of {
           ([]) -> RExc
            (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
              ([]))))));
           (:) _ _ -> RExc (undef (VLit (Atom fname)))}};
       VMap _ ->
        case l of {
         ([]) -> RExc (undef (VLit (Atom fname)));
         (:) b l1 ->
          case l1 of {
           ([]) -> RExc
            (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
              ([]))))));
           (:) _ _ -> RExc (undef (VLit (Atom fname)))}};
       _ ->
        case l of {
         ([]) -> RExc (undef (VLit (Atom fname)));
         (:) b l0 ->
          case l0 of {
           ([]) -> RExc
            (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
              ([]))))));
           (:) _ _ -> RExc (undef (VLit (Atom fname)))}}}};
   BDiv ->
    case params of {
     ([]) -> RExc (undef (VLit (Atom fname)));
     (:) a l ->
      case a of {
       VLit l0 ->
        case l0 of {
         Atom _ ->
          case l of {
           ([]) -> RExc (undef (VLit (Atom fname)));
           (:) b l1 ->
            case l1 of {
             ([]) -> RExc
              (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
                ([]))))));
             (:) _ _ -> RExc (undef (VLit (Atom fname)))}};
         Integer a0 ->
          case l of {
           ([]) -> RExc (undef (VLit (Atom fname)));
           (:) b l1 ->
            case b of {
             VLit l2 ->
              case l2 of {
               Atom _ ->
                case l1 of {
                 ([]) -> RExc
                  (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
                    ([]))))));
                 (:) _ _ -> RExc (undef (VLit (Atom fname)))};
               Integer b0 ->
                (\fO fP fN n -> if n Prelude.== 0 then fO () else
                   if n Prelude.> 0 then fP n else
                   fN (Prelude.negate n))
                  (\_ ->
                  case l1 of {
                   ([]) -> RExc
                    (badarith (VTuple ((:) (VLit (Atom fname)) ((:) (VLit
                      (Integer a0)) ((:) (VLit (Integer 0)) ([]))))));
                   (:) _ _ -> RExc (undef (VLit (Atom fname)))})
                  (\_ ->
                  case l1 of {
                   ([]) -> RValSeq ((:) (VLit (Integer (quot a0 b0))) ([]));
                   (:) _ _ -> RExc (undef (VLit (Atom fname)))})
                  (\_ ->
                  case l1 of {
                   ([]) -> RValSeq ((:) (VLit (Integer (quot a0 b0))) ([]));
                   (:) _ _ -> RExc (undef (VLit (Atom fname)))})
                  b0};
             VTuple _ ->
              case l1 of {
               ([]) -> RExc
                (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
                  ([]))))));
               (:) _ _ -> RExc (undef (VLit (Atom fname)))};
             VMap _ ->
              case l1 of {
               ([]) -> RExc
                (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
                  ([]))))));
               (:) _ _ -> RExc (undef (VLit (Atom fname)))};
             _ ->
              case l1 of {
               ([]) -> RExc
                (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
                  ([]))))));
               (:) _ _ -> RExc (undef (VLit (Atom fname)))}}}};
       VTuple _ ->
        case l of {
         ([]) -> RExc (undef (VLit (Atom fname)));
         (:) b l1 ->
          case l1 of {
           ([]) -> RExc
            (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
              ([]))))));
           (:) _ _ -> RExc (undef (VLit (Atom fname)))}};
       VMap _ ->
        case l of {
         ([]) -> RExc (undef (VLit (Atom fname)));
         (:) b l1 ->
          case l1 of {
           ([]) -> RExc
            (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
              ([]))))));
           (:) _ _ -> RExc (undef (VLit (Atom fname)))}};
       _ ->
        case l of {
         ([]) -> RExc (undef (VLit (Atom fname)));
         (:) b l0 ->
          case l0 of {
           ([]) -> RExc
            (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
              ([]))))));
           (:) _ _ -> RExc (undef (VLit (Atom fname)))}}}};
   BSl ->
    case params of {
     ([]) -> RExc (undef (VLit (Atom fname)));
     (:) a l ->
      case a of {
       VLit l0 ->
        case l0 of {
         Atom _ ->
          case l of {
           ([]) -> RExc (undef (VLit (Atom fname)));
           (:) b l1 ->
            case l1 of {
             ([]) -> RExc
              (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
                ([]))))));
             (:) _ _ -> RExc (undef (VLit (Atom fname)))}};
         Integer a0 ->
          case l of {
           ([]) -> RExc (undef (VLit (Atom fname)));
           (:) b l1 ->
            case b of {
             VLit l2 ->
              case l2 of {
               Atom _ ->
                case l1 of {
                 ([]) -> RExc
                  (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
                    ([]))))));
                 (:) _ _ -> RExc (undef (VLit (Atom fname)))};
               Integer b0 ->
                case l1 of {
                 ([]) -> RValSeq ((:) (VLit (Integer (shiftl a0 b0))) ([]));
                 (:) _ _ -> RExc (undef (VLit (Atom fname)))}};
             VTuple _ ->
              case l1 of {
               ([]) -> RExc
                (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
                  ([]))))));
               (:) _ _ -> RExc (undef (VLit (Atom fname)))};
             VMap _ ->
              case l1 of {
               ([]) -> RExc
                (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
                  ([]))))));
               (:) _ _ -> RExc (undef (VLit (Atom fname)))};
             _ ->
              case l1 of {
               ([]) -> RExc
                (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
                  ([]))))));
               (:) _ _ -> RExc (undef (VLit (Atom fname)))}}}};
       VTuple _ ->
        case l of {
         ([]) -> RExc (undef (VLit (Atom fname)));
         (:) b l1 ->
          case l1 of {
           ([]) -> RExc
            (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
              ([]))))));
           (:) _ _ -> RExc (undef (VLit (Atom fname)))}};
       VMap _ ->
        case l of {
         ([]) -> RExc (undef (VLit (Atom fname)));
         (:) b l1 ->
          case l1 of {
           ([]) -> RExc
            (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
              ([]))))));
           (:) _ _ -> RExc (undef (VLit (Atom fname)))}};
       _ ->
        case l of {
         ([]) -> RExc (undef (VLit (Atom fname)));
         (:) b l0 ->
          case l0 of {
           ([]) -> RExc
            (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
              ([]))))));
           (:) _ _ -> RExc (undef (VLit (Atom fname)))}}}};
   BSr ->
    case params of {
     ([]) -> RExc (undef (VLit (Atom fname)));
     (:) a l ->
      case a of {
       VLit l0 ->
        case l0 of {
         Atom _ ->
          case l of {
           ([]) -> RExc (undef (VLit (Atom fname)));
           (:) b l1 ->
            case l1 of {
             ([]) -> RExc
              (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
                ([]))))));
             (:) _ _ -> RExc (undef (VLit (Atom fname)))}};
         Integer a0 ->
          case l of {
           ([]) -> RExc (undef (VLit (Atom fname)));
           (:) b l1 ->
            case b of {
             VLit l2 ->
              case l2 of {
               Atom _ ->
                case l1 of {
                 ([]) -> RExc
                  (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
                    ([]))))));
                 (:) _ _ -> RExc (undef (VLit (Atom fname)))};
               Integer b0 ->
                case l1 of {
                 ([]) -> RValSeq ((:) (VLit (Integer (shiftr a0 b0))) ([]));
                 (:) _ _ -> RExc (undef (VLit (Atom fname)))}};
             VTuple _ ->
              case l1 of {
               ([]) -> RExc
                (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
                  ([]))))));
               (:) _ _ -> RExc (undef (VLit (Atom fname)))};
             VMap _ ->
              case l1 of {
               ([]) -> RExc
                (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
                  ([]))))));
               (:) _ _ -> RExc (undef (VLit (Atom fname)))};
             _ ->
              case l1 of {
               ([]) -> RExc
                (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
                  ([]))))));
               (:) _ _ -> RExc (undef (VLit (Atom fname)))}}}};
       VTuple _ ->
        case l of {
         ([]) -> RExc (undef (VLit (Atom fname)));
         (:) b l1 ->
          case l1 of {
           ([]) -> RExc
            (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
              ([]))))));
           (:) _ _ -> RExc (undef (VLit (Atom fname)))}};
       VMap _ ->
        case l of {
         ([]) -> RExc (undef (VLit (Atom fname)));
         (:) b l1 ->
          case l1 of {
           ([]) -> RExc
            (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
              ([]))))));
           (:) _ _ -> RExc (undef (VLit (Atom fname)))}};
       _ ->
        case l of {
         ([]) -> RExc (undef (VLit (Atom fname)));
         (:) b l0 ->
          case l0 of {
           ([]) -> RExc
            (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
              ([]))))));
           (:) _ _ -> RExc (undef (VLit (Atom fname)))}}}};
   BAbs ->
    case params of {
     ([]) -> RExc (undef (VLit (Atom fname)));
     (:) a l ->
      case a of {
       VLit l0 ->
        case l0 of {
         Atom _ ->
          case l of {
           ([]) -> RExc
            (badarg (VTuple ((:) (VLit (Atom fname)) ((:) a ([])))));
           (:) _ _ -> RExc (undef (VLit (Atom fname)))};
         Integer a0 ->
          case l of {
           ([]) -> RValSeq ((:) (VLit (Integer (abs a0))) ([]));
           (:) _ _ -> RExc (undef (VLit (Atom fname)))}};
       VTuple _ ->
        case l of {
         ([]) -> RExc
          (badarg (VTuple ((:) (VLit (Atom fname)) ((:) a ([])))));
         (:) _ _ -> RExc (undef (VLit (Atom fname)))};
       VMap _ ->
        case l of {
         ([]) -> RExc
          (badarg (VTuple ((:) (VLit (Atom fname)) ((:) a ([])))));
         (:) _ _ -> RExc (undef (VLit (Atom fname)))};
       _ ->
        case l of {
         ([]) -> RExc
          (badarg (VTuple ((:) (VLit (Atom fname)) ((:) a ([])))));
         (:) _ _ -> RExc (undef (VLit (Atom fname)))}}};
   BBXor ->
    case params of {
     ([]) -> RExc (undef (VLit (Atom fname)));
     (:) a l ->
      case a of {
       VLit l0 ->
        case l0 of {
         Atom _ ->
          case l of {
           ([]) -> RExc (undef (VLit (Atom fname)));
           (:) b l1 ->
            case l1 of {
             ([]) -> RExc
              (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
                ([]))))));
             (:) _ _ -> RExc (undef (VLit (Atom fname)))}};
         Integer a0 ->
          case l of {
           ([]) -> RExc (undef (VLit (Atom fname)));
           (:) b l1 ->
            case b of {
             VLit l2 ->
              case l2 of {
               Atom _ ->
                case l1 of {
                 ([]) -> RExc
                  (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
                    ([]))))));
                 (:) _ _ -> RExc (undef (VLit (Atom fname)))};
               Integer b0 ->
                case l1 of {
                 ([]) -> RValSeq ((:) (VLit (Integer (lxor1 a0 b0))) ([]));
                 (:) _ _ -> RExc (undef (VLit (Atom fname)))}};
             VTuple _ ->
              case l1 of {
               ([]) -> RExc
                (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
                  ([]))))));
               (:) _ _ -> RExc (undef (VLit (Atom fname)))};
             VMap _ ->
              case l1 of {
               ([]) -> RExc
                (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
                  ([]))))));
               (:) _ _ -> RExc (undef (VLit (Atom fname)))};
             _ ->
              case l1 of {
               ([]) -> RExc
                (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
                  ([]))))));
               (:) _ _ -> RExc (undef (VLit (Atom fname)))}}}};
       VTuple _ ->
        case l of {
         ([]) -> RExc (undef (VLit (Atom fname)));
         (:) b l1 ->
          case l1 of {
           ([]) -> RExc
            (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
              ([]))))));
           (:) _ _ -> RExc (undef (VLit (Atom fname)))}};
       VMap _ ->
        case l of {
         ([]) -> RExc (undef (VLit (Atom fname)));
         (:) b l1 ->
          case l1 of {
           ([]) -> RExc
            (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
              ([]))))));
           (:) _ _ -> RExc (undef (VLit (Atom fname)))}};
       _ ->
        case l of {
         ([]) -> RExc (undef (VLit (Atom fname)));
         (:) b l0 ->
          case l0 of {
           ([]) -> RExc
            (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
              ([]))))));
           (:) _ _ -> RExc (undef (VLit (Atom fname)))}}}};
   BBNot ->
    case params of {
     ([]) -> RExc (undef (VLit (Atom fname)));
     (:) a l ->
      case a of {
       VLit l0 ->
        case l0 of {
         Atom _ ->
          case l of {
           ([]) -> RExc
            (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ([])))));
           (:) _ _ -> RExc (undef (VLit (Atom fname)))};
         Integer a0 ->
          case l of {
           ([]) -> RValSeq ((:) (VLit (Integer (lnot a0))) ([]));
           (:) _ _ -> RExc (undef (VLit (Atom fname)))}};
       VTuple _ ->
        case l of {
         ([]) -> RExc
          (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ([])))));
         (:) _ _ -> RExc (undef (VLit (Atom fname)))};
       VMap _ ->
        case l of {
         ([]) -> RExc
          (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ([])))));
         (:) _ _ -> RExc (undef (VLit (Atom fname)))};
       _ ->
        case l of {
         ([]) -> RExc
          (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ([])))));
         (:) _ _ -> RExc (undef (VLit (Atom fname)))}}};
   BBOr ->
    case params of {
     ([]) -> RExc (undef (VLit (Atom fname)));
     (:) a l ->
      case a of {
       VLit l0 ->
        case l0 of {
         Atom _ ->
          case l of {
           ([]) -> RExc (undef (VLit (Atom fname)));
           (:) b l1 ->
            case l1 of {
             ([]) -> RExc
              (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
                ([]))))));
             (:) _ _ -> RExc (undef (VLit (Atom fname)))}};
         Integer a0 ->
          case l of {
           ([]) -> RExc (undef (VLit (Atom fname)));
           (:) b l1 ->
            case b of {
             VLit l2 ->
              case l2 of {
               Atom _ ->
                case l1 of {
                 ([]) -> RExc
                  (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
                    ([]))))));
                 (:) _ _ -> RExc (undef (VLit (Atom fname)))};
               Integer b0 ->
                case l1 of {
                 ([]) -> RValSeq ((:) (VLit (Integer (lor1 a0 b0))) ([]));
                 (:) _ _ -> RExc (undef (VLit (Atom fname)))}};
             VTuple _ ->
              case l1 of {
               ([]) -> RExc
                (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
                  ([]))))));
               (:) _ _ -> RExc (undef (VLit (Atom fname)))};
             VMap _ ->
              case l1 of {
               ([]) -> RExc
                (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
                  ([]))))));
               (:) _ _ -> RExc (undef (VLit (Atom fname)))};
             _ ->
              case l1 of {
               ([]) -> RExc
                (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
                  ([]))))));
               (:) _ _ -> RExc (undef (VLit (Atom fname)))}}}};
       VTuple _ ->
        case l of {
         ([]) -> RExc (undef (VLit (Atom fname)));
         (:) b l1 ->
          case l1 of {
           ([]) -> RExc
            (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
              ([]))))));
           (:) _ _ -> RExc (undef (VLit (Atom fname)))}};
       VMap _ ->
        case l of {
         ([]) -> RExc (undef (VLit (Atom fname)));
         (:) b l1 ->
          case l1 of {
           ([]) -> RExc
            (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
              ([]))))));
           (:) _ _ -> RExc (undef (VLit (Atom fname)))}};
       _ ->
        case l of {
         ([]) -> RExc (undef (VLit (Atom fname)));
         (:) b l0 ->
          case l0 of {
           ([]) -> RExc
            (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
              ([]))))));
           (:) _ _ -> RExc (undef (VLit (Atom fname)))}}}};
   BBAnd ->
    case params of {
     ([]) -> RExc (undef (VLit (Atom fname)));
     (:) a l ->
      case a of {
       VLit l0 ->
        case l0 of {
         Atom _ ->
          case l of {
           ([]) -> RExc (undef (VLit (Atom fname)));
           (:) b l1 ->
            case l1 of {
             ([]) -> RExc
              (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
                ([]))))));
             (:) _ _ -> RExc (undef (VLit (Atom fname)))}};
         Integer a0 ->
          case l of {
           ([]) -> RExc (undef (VLit (Atom fname)));
           (:) b l1 ->
            case b of {
             VLit l2 ->
              case l2 of {
               Atom _ ->
                case l1 of {
                 ([]) -> RExc
                  (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
                    ([]))))));
                 (:) _ _ -> RExc (undef (VLit (Atom fname)))};
               Integer b0 ->
                case l1 of {
                 ([]) -> RValSeq ((:) (VLit (Integer (land1 a0 b0))) ([]));
                 (:) _ _ -> RExc (undef (VLit (Atom fname)))}};
             VTuple _ ->
              case l1 of {
               ([]) -> RExc
                (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
                  ([]))))));
               (:) _ _ -> RExc (undef (VLit (Atom fname)))};
             VMap _ ->
              case l1 of {
               ([]) -> RExc
                (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
                  ([]))))));
               (:) _ _ -> RExc (undef (VLit (Atom fname)))};
             _ ->
              case l1 of {
               ([]) -> RExc
                (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
                  ([]))))));
               (:) _ _ -> RExc (undef (VLit (Atom fname)))}}}};
       VTuple _ ->
        case l of {
         ([]) -> RExc (undef (VLit (Atom fname)));
         (:) b l1 ->
          case l1 of {
           ([]) -> RExc
            (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
              ([]))))));
           (:) _ _ -> RExc (undef (VLit (Atom fname)))}};
       VMap _ ->
        case l of {
         ([]) -> RExc (undef (VLit (Atom fname)));
         (:) b l1 ->
          case l1 of {
           ([]) -> RExc
            (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
              ([]))))));
           (:) _ _ -> RExc (undef (VLit (Atom fname)))}};
       _ ->
        case l of {
         ([]) -> RExc (undef (VLit (Atom fname)));
         (:) b l0 ->
          case l0 of {
           ([]) -> RExc
            (badarith (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
              ([]))))));
           (:) _ _ -> RExc (undef (VLit (Atom fname)))}}}};
   _ -> RExc (undef (VLit (Atom fname)))}

eval_io :: Prelude.String -> Prelude.String -> (([]) Val) -> (,) Redex
           (Prelude.Maybe SideEffect)
eval_io mname fname params =
  case convert_string_to_code ((,) mname fname) of {
   BFwrite ->
    (\fO fS n -> if n Prelude.== 0 then fO () else fS (n Prelude.- 1))
      (\_ -> (,) (RExc (undef (VLit (Atom fname)))) Prelude.Nothing)
      (\n ->
      (\fO fS n -> if n Prelude.== 0 then fO () else fS (n Prelude.- 1))
        (\_ -> (,) (RValSeq ((:) (VLit (Atom "ok")) ([]))) (Prelude.Just ((,)
        Output params)))
        (\_ -> (,) (RExc (undef (VLit (Atom fname)))) Prelude.Nothing)
        n)
      ((Data.List.genericLength) params);
   BFread ->
    (\fO fS n -> if n Prelude.== 0 then fO () else fS (n Prelude.- 1))
      (\_ -> (,) (RExc (undef (VLit (Atom fname)))) Prelude.Nothing)
      (\n ->
      (\fO fS n -> if n Prelude.== 0 then fO () else fS (n Prelude.- 1))
        (\_ -> (,) (RExc (undef (VLit (Atom fname)))) Prelude.Nothing)
        (\n0 ->
        (\fO fS n -> if n Prelude.== 0 then fO () else fS (n Prelude.- 1))
          (\_ -> (,) (RValSeq ((:) (VTuple ((:) (VLit (Atom "ok")) ((:)
          (nth (Prelude.succ 0) params errorVal) ([])))) ([]))) (Prelude.Just
          ((,) Input params)))
          (\_ -> (,) (RExc (undef (VLit (Atom fname)))) Prelude.Nothing)
          n0)
        n)
      ((Data.List.genericLength) params);
   _ -> (,) (RExc (undef (VLit (Atom fname)))) Prelude.Nothing}

eval_equality :: Prelude.String -> Prelude.String -> (([]) Val) -> Redex
eval_equality mname fname params =
  case convert_string_to_code ((,) mname fname) of {
   BEq ->
    case params of {
     ([]) -> RExc (undef (VLit (Atom fname)));
     (:) v1 l ->
      case l of {
       ([]) -> RExc (undef (VLit (Atom fname)));
       (:) v2 l0 ->
        case l0 of {
         ([]) ->
          case val_eqb v1 v2 of {
           Prelude.True -> RValSeq ((:) (VLit (Atom "true")) ([]));
           Prelude.False -> RValSeq ((:) (VLit (Atom "false")) ([]))};
         (:) _ _ -> RExc (undef (VLit (Atom fname)))}}};
   BTypeEq ->
    case params of {
     ([]) -> RExc (undef (VLit (Atom fname)));
     (:) v1 l ->
      case l of {
       ([]) -> RExc (undef (VLit (Atom fname)));
       (:) v2 l0 ->
        case l0 of {
         ([]) ->
          case val_eqb v1 v2 of {
           Prelude.True -> RValSeq ((:) (VLit (Atom "true")) ([]));
           Prelude.False -> RValSeq ((:) (VLit (Atom "false")) ([]))};
         (:) _ _ -> RExc (undef (VLit (Atom fname)))}}};
   BNeq ->
    case params of {
     ([]) -> RExc (undef (VLit (Atom fname)));
     (:) v1 l ->
      case l of {
       ([]) -> RExc (undef (VLit (Atom fname)));
       (:) v2 l0 ->
        case l0 of {
         ([]) ->
          case val_eqb v1 v2 of {
           Prelude.True -> RValSeq ((:) (VLit (Atom "false")) ([]));
           Prelude.False -> RValSeq ((:) (VLit (Atom "true")) ([]))};
         (:) _ _ -> RExc (undef (VLit (Atom fname)))}}};
   BTypeNeq ->
    case params of {
     ([]) -> RExc (undef (VLit (Atom fname)));
     (:) v1 l ->
      case l of {
       ([]) -> RExc (undef (VLit (Atom fname)));
       (:) v2 l0 ->
        case l0 of {
         ([]) ->
          case val_eqb v1 v2 of {
           Prelude.True -> RValSeq ((:) (VLit (Atom "false")) ([]));
           Prelude.False -> RValSeq ((:) (VLit (Atom "true")) ([]))};
         (:) _ _ -> RExc (undef (VLit (Atom fname)))}}};
   _ -> RExc (undef (VLit (Atom fname)))}

is_shallow_proper_list :: Val -> Prelude.Bool
is_shallow_proper_list v =
  case v of {
   VNil -> Prelude.True;
   VCons _ y -> is_shallow_proper_list y;
   _ -> Prelude.False}

eval_append :: Val -> Val -> Redex
eval_append v1 v2 =
  case v1 of {
   VNil -> RValSeq ((:) v2 ([]));
   VCons x y ->
    case eval_append y v2 of {
     RValSeq vs ->
      case vs of {
       ([]) -> RExc
        (badarg (VTuple ((:) (VLit (Atom "++")) ((:) v1 ((:) v2 ([]))))));
       (:) res l ->
        case l of {
         ([]) -> RValSeq ((:) (VCons x res) ([]));
         (:) _ _ -> RExc
          (badarg (VTuple ((:) (VLit (Atom "++")) ((:) v1 ((:) v2 ([]))))))}};
     _ -> RExc
      (badarg (VTuple ((:) (VLit (Atom "++")) ((:) v1 ((:) v2 ([]))))))};
   _ -> RExc
    (badarg (VTuple ((:) (VLit (Atom "++")) ((:) v1 ((:) v2 ([]))))))}

subtract_elem :: Val -> Val -> Val
subtract_elem v1 v2 =
  case v1 of {
   VNil -> VNil;
   VCons x y ->
    case val_eqb x v2 of {
     Prelude.True -> y;
     Prelude.False -> VCons x (subtract_elem y v2)};
   _ -> errorVal}

eval_subtract :: Val -> Val -> Redex
eval_subtract v1 v2 =
  case (Prelude.&&) (is_shallow_proper_list v1) (is_shallow_proper_list v2) of {
   Prelude.True ->
    case v2 of {
     VNil -> RValSeq ((:) v1 ([]));
     VCons hd tl -> eval_subtract (subtract_elem v1 hd) tl;
     _ -> RExc
      (badarg (VTuple ((:) (VLit (Atom "--")) ((:) v1 ((:) v2 ([]))))))};
   Prelude.False -> RExc
    (badarg (VTuple ((:) (VLit (Atom "--")) ((:) v1 ((:) v2 ([]))))))}

split_cons :: Prelude.Integer -> Val -> Prelude.Maybe ((,) Val Val)
split_cons n v =
  (\fO fS n -> if n Prelude.== 0 then fO () else fS (n Prelude.- 1))
    (\_ -> Prelude.Just ((,) VNil v))
    (\n' ->
    case v of {
     VCons hd tl ->
      case split_cons n' tl of {
       Prelude.Just p ->
        case p of {
         (,) v1 v2 -> Prelude.Just ((,) (VCons hd v1) v2)};
       Prelude.Nothing -> Prelude.Nothing};
     _ -> Prelude.Nothing})
    n

eval_split :: Val -> Val -> Redex
eval_split v1 v2 =
  case v1 of {
   VLit l ->
    case l of {
     Atom _ -> RExc
      (badarg (VTuple ((:) (VLit (Atom "split")) ((:) v1 ((:) v2 ([]))))));
     Integer i ->
      case v2 of {
       VNil ->
        case ltb1 i 0 of {
         Prelude.True -> RExc
          (badarg (VTuple ((:) (VLit (Atom "split")) ((:) v1 ((:) v2
            ([]))))));
         Prelude.False ->
          case split_cons (to_nat2 i) v2 of {
           Prelude.Just p ->
            case p of {
             (,) l1 l2 -> RValSeq ((:) (VTuple ((:) l1 ((:) l2 ([])))) ([]))};
           Prelude.Nothing -> RExc
            (badarg (VTuple ((:) (VLit (Atom "split")) ((:) v1 ((:) v2
              ([]))))))}};
       VCons _ _ ->
        case ltb1 i 0 of {
         Prelude.True -> RExc
          (badarg (VTuple ((:) (VLit (Atom "split")) ((:) v1 ((:) v2
            ([]))))));
         Prelude.False ->
          case split_cons (to_nat2 i) v2 of {
           Prelude.Just p ->
            case p of {
             (,) l1 l2 -> RValSeq ((:) (VTuple ((:) l1 ((:) l2 ([])))) ([]))};
           Prelude.Nothing -> RExc
            (badarg (VTuple ((:) (VLit (Atom "split")) ((:) v1 ((:) v2
              ([]))))))}};
       _ -> RExc
        (badarg (VTuple ((:) (VLit (Atom "split")) ((:) v1 ((:) v2 ([]))))))}};
   _ -> RExc
    (badarg (VTuple ((:) (VLit (Atom "split")) ((:) v1 ((:) v2 ([]))))))}

eval_transform_list :: Prelude.String -> Prelude.String -> (([]) Val) ->
                       Redex
eval_transform_list mname fname params =
  case convert_string_to_code ((,) mname fname) of {
   BApp ->
    case params of {
     ([]) -> RExc (undef (VLit (Atom fname)));
     (:) v1 l ->
      case l of {
       ([]) -> RExc (undef (VLit (Atom fname)));
       (:) v2 l0 ->
        case l0 of {
         ([]) -> eval_append v1 v2;
         (:) _ _ -> RExc (undef (VLit (Atom fname)))}}};
   BMinusMinus ->
    case params of {
     ([]) -> RExc (undef (VLit (Atom fname)));
     (:) v1 l ->
      case l of {
       ([]) -> RExc (undef (VLit (Atom fname)));
       (:) v2 l0 ->
        case l0 of {
         ([]) -> eval_subtract v1 v2;
         (:) _ _ -> RExc (undef (VLit (Atom fname)))}}};
   BSplit ->
    case params of {
     ([]) -> RExc (undef (VLit (Atom fname)));
     (:) v1 l ->
      case l of {
       ([]) -> RExc (undef (VLit (Atom fname)));
       (:) v2 l0 ->
        case l0 of {
         ([]) -> eval_split v1 v2;
         (:) _ _ -> RExc (undef (VLit (Atom fname)))}}};
   _ -> RExc (undef (VLit (Atom fname)))}

meta_to_cons :: (([]) Val) -> Val
meta_to_cons l =
  case l of {
   ([]) -> VNil;
   (:) x xs -> VCons x (meta_to_cons xs)}

transform_tuple :: Val -> Redex
transform_tuple v =
  case v of {
   VTuple l -> RValSeq ((:) (meta_to_cons l) ([]));
   _ -> RExc
    (badarg (VTuple ((:) (VLit (Atom "tuple_to_list")) ((:) v ([])))))}

mk_list :: Val -> Prelude.Maybe (([]) Val)
mk_list l =
  case l of {
   VNil -> Prelude.Just ([]);
   VCons v1 v2 ->
    case mk_list v2 of {
     Prelude.Just l0 -> Prelude.Just ((:) v1 l0);
     Prelude.Nothing -> Prelude.Nothing};
   _ -> Prelude.Nothing}

eval_list_tuple :: Prelude.String -> Prelude.String -> (([]) Val) -> Redex
eval_list_tuple mname fname params =
  case convert_string_to_code ((,) mname fname) of {
   BTupleToList ->
    case params of {
     ([]) -> RExc (undef (VLit (Atom fname)));
     (:) v l ->
      case l of {
       ([]) -> transform_tuple v;
       (:) _ _ -> RExc (undef (VLit (Atom fname)))}};
   BListToTuple ->
    case params of {
     ([]) -> RExc (undef (VLit (Atom fname)));
     (:) v l ->
      case l of {
       ([]) ->
        case mk_list v of {
         Prelude.Just l0 -> RValSeq ((:) (VTuple l0) ([]));
         Prelude.Nothing -> RExc
          (badarg (VTuple ((:) (VLit (Atom "list_to_tuple")) ((:) v ([])))))};
       (:) _ _ -> RExc (undef (VLit (Atom fname)))}};
   _ -> RExc (undef (VLit (Atom fname)))}

mk_ascii_list :: Val -> Prelude.Maybe (([]) Prelude.Char)
mk_ascii_list l =
  case l of {
   VNil -> Prelude.Just ([]);
   VCons hd v2 ->
    case hd of {
     VLit l0 ->
      case l0 of {
       Atom _ -> Prelude.Nothing;
       Integer v1 ->
        case (Prelude.&&) (leb1 0 v1)
               (leb1 v1 ((\x -> x) ((\x -> 2 Prelude.* x Prelude.+ 1)
                 ((\x -> 2 Prelude.* x Prelude.+ 1)
                 ((\x -> 2 Prelude.* x Prelude.+ 1)
                 ((\x -> 2 Prelude.* x Prelude.+ 1)
                 ((\x -> 2 Prelude.* x Prelude.+ 1)
                 ((\x -> 2 Prelude.* x Prelude.+ 1)
                 ((\x -> 2 Prelude.* x Prelude.+ 1) 1))))))))) of {
         Prelude.True ->
          case mk_ascii_list v2 of {
           Prelude.Just s -> Prelude.Just ((:) (ascii_of_nat (to_nat2 v1)) s);
           Prelude.Nothing -> Prelude.Nothing};
         Prelude.False -> Prelude.Nothing}};
     _ -> Prelude.Nothing};
   _ -> Prelude.Nothing}

mk_byte_list :: Val -> Prelude.Maybe (([]) Prelude.Char)
mk_byte_list l =
  case l of {
   VNil -> Prelude.Just ([]);
   VCons hd v2 ->
    case hd of {
     VLit l0 ->
      case l0 of {
       Atom _ -> Prelude.Nothing;
       Integer v1 ->
        case mk_byte_list v2 of {
         Prelude.Just s -> Prelude.Just ((:)
          (ascii_of_nat
            (to_nat2
              (land1 v1 ((\x -> x) ((\x -> 2 Prelude.* x Prelude.+ 1)
                ((\x -> 2 Prelude.* x Prelude.+ 1)
                ((\x -> 2 Prelude.* x Prelude.+ 1)
                ((\x -> 2 Prelude.* x Prelude.+ 1)
                ((\x -> 2 Prelude.* x Prelude.+ 1)
                ((\x -> 2 Prelude.* x Prelude.+ 1)
                ((\x -> 2 Prelude.* x Prelude.+ 1) 1)))))))))))
          s);
         Prelude.Nothing -> Prelude.Nothing}};
     _ -> Prelude.Nothing};
   _ -> Prelude.Nothing}

string_to_vcons :: Prelude.String -> Val
string_to_vcons s =
  case s of {
   ([]) -> VNil;
   (:) x xs -> VCons (VLit (Integer (of_nat0 (nat_of_ascii x))))
    (string_to_vcons xs)}

digit_value :: Prelude.Char -> Prelude.Maybe Prelude.Integer
digit_value c =
  let {n = nat_of_ascii c} in
  case (Prelude.&&)
         ((Prelude.<=) (Prelude.succ (Prelude.succ (Prelude.succ
           (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
           (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
           (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
           (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
           (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
           (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
           (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
           (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
           (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
           (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
           (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
           (Prelude.succ 0)))))))))))))))))))))))))))))))))))))))))))))))) n)
         ((Prelude.<=) n (Prelude.succ (Prelude.succ (Prelude.succ
           (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
           (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
           (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
           (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
           (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
           (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
           (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
           (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
           (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
           (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
           (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
           (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
           (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
           (Prelude.succ (Prelude.succ
           0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))) of {
   Prelude.True -> Prelude.Just
    (sub n (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
      (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
      (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
      (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
      (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
      (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
      (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
      (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
      (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
      (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
      0)))))))))))))))))))))))))))))))))))))))))))))))));
   Prelude.False ->
    case (Prelude.&&)
           ((Prelude.<=) (Prelude.succ (Prelude.succ (Prelude.succ
             (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
             (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
             (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
             (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
             (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
             (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
             (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
             (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
             (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
             (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
             (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
             (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
             (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
             (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
             (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
             (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
             (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
             (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
             (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
             (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
             (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
             (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
             (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
             (Prelude.succ (Prelude.succ
             0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
             n)
           ((Prelude.<=) n (Prelude.succ (Prelude.succ (Prelude.succ
             (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
             (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
             (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
             (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
             (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
             (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
             (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
             (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
             (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
             (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
             (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
             (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
             (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
             (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
             (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
             (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
             (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
             (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
             (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
             (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
             (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
             (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
             (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
             (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
             (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
             (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
             (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
             (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
             (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
             (Prelude.succ (Prelude.succ (Prelude.succ
             0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) of {
     Prelude.True -> Prelude.Just
      ((Prelude.+)
        (sub n (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
          (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
          (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
          (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
          (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
          (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
          (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
          (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
          (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
          (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
          (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
          (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
          (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
          (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
          (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
          (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
          (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
          (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
          (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
          (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
          (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
          (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
          (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
          (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
          (Prelude.succ
          0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
        (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
        (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
        0)))))))))));
     Prelude.False ->
      case (Prelude.&&)
             ((Prelude.<=) (Prelude.succ (Prelude.succ (Prelude.succ
               (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
               (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
               (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
               (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
               (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
               (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
               (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
               (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
               (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
               (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
               (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
               (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
               (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
               (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
               (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
               (Prelude.succ (Prelude.succ
               0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
               n)
             ((Prelude.<=) n (Prelude.succ (Prelude.succ (Prelude.succ
               (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
               (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
               (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
               (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
               (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
               (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
               (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
               (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
               (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
               (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
               (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
               (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
               (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
               (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
               (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
               (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
               (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
               (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
               (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
               (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
               (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
               (Prelude.succ (Prelude.succ (Prelude.succ
               0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) of {
       Prelude.True -> Prelude.Just
        ((Prelude.+)
          (sub n (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
            (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
            (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
            (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
            (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
            (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
            (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
            (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
            (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
            (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
            (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
            (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
            (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
            (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
            (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
            (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
            (Prelude.succ
            0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
          (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
          (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
          (Prelude.succ (Prelude.succ 0)))))))))));
       Prelude.False -> Prelude.Nothing}}}

parse_digits :: Prelude.Integer -> (([]) Prelude.Char) -> Prelude.Integer ->
                Prelude.Maybe Prelude.Integer
parse_digits base l acc =
  case l of {
   ([]) -> Prelude.Just acc;
   (:) c cs ->
    case digit_value c of {
     Prelude.Just d ->
      case ltb d base of {
       Prelude.True ->
        parse_digits base cs
          ((Prelude.+) ((Prelude.*) acc (of_nat0 base)) (of_nat0 d));
       Prelude.False -> Prelude.Nothing};
     Prelude.Nothing -> Prelude.Nothing}}

parse_integer :: Prelude.Integer -> (([]) Prelude.Char) -> Prelude.Maybe
                 Prelude.Integer
parse_integer base l =
  case Prelude.not
         ((Prelude.&&) ((Prelude.<=) (Prelude.succ (Prelude.succ 0)) base)
           ((Prelude.<=) base (Prelude.succ (Prelude.succ (Prelude.succ
             (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
             (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
             (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
             (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
             (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
             (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
             (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
             (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
             (Prelude.succ 0)))))))))))))))))))))))))))))))))))))) of {
   Prelude.True -> Prelude.Nothing;
   Prelude.False ->
    case l of {
     ([]) -> Prelude.Nothing;
     (:) c cs ->
      case ((Prelude.==) :: Prelude.Char -> Prelude.Char -> Prelude.Bool) c
             '-' of {
       Prelude.True ->
        case cs of {
         ([]) -> Prelude.Nothing;
         (:) _ _ -> option_map opp (parse_digits base cs 0)};
       Prelude.False ->
        case ((Prelude.==) :: Prelude.Char -> Prelude.Char -> Prelude.Bool) c
               '+' of {
         Prelude.True ->
          case cs of {
           ([]) -> Prelude.Nothing;
           (:) _ _ -> parse_digits base cs 0};
         Prelude.False -> parse_digits base l 0}}}}

digit_char :: Prelude.Integer -> Prelude.Char
digit_char d =
  case ltb1 d ((\x -> x) ((\x -> 2 Prelude.* x)
         ((\x -> 2 Prelude.* x Prelude.+ 1) ((\x -> 2 Prelude.* x) 1)))) of {
   Prelude.True ->
    ascii_of_nat
      ((Prelude.+) (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
        (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
        (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
        (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
        (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
        (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
        (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
        (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
        (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
        (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
        0)))))))))))))))))))))))))))))))))))))))))))))))) (to_nat2 d));
   Prelude.False ->
    ascii_of_nat
      ((Prelude.+) (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
        (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
        (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
        (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
        (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
        (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
        (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
        (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
        (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
        (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
        (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
        (Prelude.succ
        0))))))))))))))))))))))))))))))))))))))))))))))))))))))) (to_nat2 d))}

integer_digits :: Prelude.Integer -> Prelude.Integer -> Prelude.Integer ->
                  (([]) Prelude.Char) -> ([]) Prelude.Char
integer_digits fuel base n acc =
  (\fO fS n -> if n Prelude.== 0 then fO () else fS (n Prelude.- 1))
    (\_ -> acc)
    (\fuel' ->
    let {acc' = (:) (digit_char (modulo0 n base)) acc} in
    case ltb1 n base of {
     Prelude.True -> acc';
     Prelude.False -> integer_digits fuel' base (div0 n base) acc'})
    fuel

integer_to_digits :: Prelude.Integer -> Prelude.Integer -> ([]) Prelude.Char
integer_to_digits base z =
  let {
   digits = integer_digits (Prelude.succ (to_nat2 (log2 (abs z)))) base
              (abs z) ([])}
  in
  case ltb1 z 0 of {
   Prelude.True -> (:) '-' digits;
   Prelude.False -> digits}

eval_convert :: Prelude.String -> Prelude.String -> (([]) Val) -> (,) 
                Redex (Prelude.Maybe SideEffect)
eval_convert mname fname params =
  case convert_string_to_code ((,) mname fname) of {
   BListToAtom ->
    case params of {
     ([]) -> (,) (RExc (undef (VLit (Atom fname)))) Prelude.Nothing;
     (:) v l ->
      case l of {
       ([]) ->
        case mk_ascii_list v of {
         Prelude.Just sl -> (,) (RValSeq ((:) (VLit (Atom
          (string_of_list_ascii sl))) ([]))) (Prelude.Just ((,) AtomCreation
          ((:) (VLit (Atom (string_of_list_ascii sl))) ([]))));
         Prelude.Nothing -> (,) (RExc
          (badarg (VTuple ((:) (VLit (Atom "list_to_atom")) ((:) v ([]))))))
          Prelude.Nothing};
       (:) _ _ -> (,) (RExc (undef (VLit (Atom fname)))) Prelude.Nothing}};
   BIntegerToList ->
    case params of {
     ([]) -> (,) (RExc (undef (VLit (Atom fname)))) Prelude.Nothing;
     (:) v1 l ->
      case v1 of {
       VLit l0 ->
        case l0 of {
         Atom _ ->
          case l of {
           ([]) ->
            case v1 of {
             VLit l1 ->
              case l1 of {
               Atom _ -> (,) (RExc
                (badarg (VTuple ((:) (VLit (Atom "integer_to_list")) ((:) v1
                  ([]))))))
                Prelude.Nothing;
               Integer z -> (,) (RValSeq ((:)
                (string_to_vcons (string_of_int (to_int z))) ([])))
                Prelude.Nothing};
             _ -> (,) (RExc
              (badarg (VTuple ((:) (VLit (Atom "integer_to_list")) ((:) v1
                ([]))))))
              Prelude.Nothing};
           (:) v2 l1 ->
            case l1 of {
             ([]) -> (,) (RExc
              (badarg (VTuple ((:) (VLit (Atom "integer_to_list")) ((:) v1
                ((:) v2 ([])))))))
              Prelude.Nothing;
             (:) _ _ -> (,) (RExc (undef (VLit (Atom fname))))
              Prelude.Nothing}};
         Integer z ->
          case l of {
           ([]) ->
            case v1 of {
             VLit l1 ->
              case l1 of {
               Atom _ -> (,) (RExc
                (badarg (VTuple ((:) (VLit (Atom "integer_to_list")) ((:) v1
                  ([]))))))
                Prelude.Nothing;
               Integer z0 -> (,) (RValSeq ((:)
                (string_to_vcons (string_of_int (to_int z0))) ([])))
                Prelude.Nothing};
             _ -> (,) (RExc
              (badarg (VTuple ((:) (VLit (Atom "integer_to_list")) ((:) v1
                ([]))))))
              Prelude.Nothing};
           (:) v2 l1 ->
            case v2 of {
             VLit l2 ->
              case l2 of {
               Atom _ ->
                case l1 of {
                 ([]) -> (,) (RExc
                  (badarg (VTuple ((:) (VLit (Atom "integer_to_list")) ((:)
                    v1 ((:) v2 ([])))))))
                  Prelude.Nothing;
                 (:) _ _ -> (,) (RExc (undef (VLit (Atom fname))))
                  Prelude.Nothing};
               Integer base ->
                case l1 of {
                 ([]) ->
                  case Prelude.not
                         ((Prelude.&&)
                           (leb1 ((\x -> x) ((\x -> 2 Prelude.* x) 1)) base)
                           (leb1 base ((\x -> x) ((\x -> 2 Prelude.* x)
                             ((\x -> 2 Prelude.* x)
                             ((\x -> 2 Prelude.* x Prelude.+ 1)
                             ((\x -> 2 Prelude.* x) ((\x -> 2 Prelude.* x)
                             1)))))))) of {
                   Prelude.True -> (,) (RExc
                    (badarg (VTuple ((:) (VLit (Atom "integer_to_list")) ((:)
                      (VLit (Integer z)) ((:) (VLit (Integer base)) ([])))))))
                    Prelude.Nothing;
                   Prelude.False -> (,) (RValSeq ((:)
                    (string_to_vcons
                      (string_of_list_ascii (integer_to_digits base z)))
                    ([]))) Prelude.Nothing};
                 (:) _ _ -> (,) (RExc (undef (VLit (Atom fname))))
                  Prelude.Nothing}};
             VTuple _ ->
              case l1 of {
               ([]) -> (,) (RExc
                (badarg (VTuple ((:) (VLit (Atom "integer_to_list")) ((:) v1
                  ((:) v2 ([])))))))
                Prelude.Nothing;
               (:) _ _ -> (,) (RExc (undef (VLit (Atom fname))))
                Prelude.Nothing};
             VMap _ ->
              case l1 of {
               ([]) -> (,) (RExc
                (badarg (VTuple ((:) (VLit (Atom "integer_to_list")) ((:) v1
                  ((:) v2 ([])))))))
                Prelude.Nothing;
               (:) _ _ -> (,) (RExc (undef (VLit (Atom fname))))
                Prelude.Nothing};
             _ ->
              case l1 of {
               ([]) -> (,) (RExc
                (badarg (VTuple ((:) (VLit (Atom "integer_to_list")) ((:) v1
                  ((:) v2 ([])))))))
                Prelude.Nothing;
               (:) _ _ -> (,) (RExc (undef (VLit (Atom fname))))
                Prelude.Nothing}}}};
       VTuple _ ->
        case l of {
         ([]) ->
          case v1 of {
           VLit l0 ->
            case l0 of {
             Atom _ -> (,) (RExc
              (badarg (VTuple ((:) (VLit (Atom "integer_to_list")) ((:) v1
                ([]))))))
              Prelude.Nothing;
             Integer z -> (,) (RValSeq ((:)
              (string_to_vcons (string_of_int (to_int z))) ([])))
              Prelude.Nothing};
           _ -> (,) (RExc
            (badarg (VTuple ((:) (VLit (Atom "integer_to_list")) ((:) v1
              ([]))))))
            Prelude.Nothing};
         (:) v2 l1 ->
          case l1 of {
           ([]) -> (,) (RExc
            (badarg (VTuple ((:) (VLit (Atom "integer_to_list")) ((:) v1 ((:)
              v2 ([])))))))
            Prelude.Nothing;
           (:) _ _ -> (,) (RExc (undef (VLit (Atom fname)))) Prelude.Nothing}};
       VMap _ ->
        case l of {
         ([]) ->
          case v1 of {
           VLit l0 ->
            case l0 of {
             Atom _ -> (,) (RExc
              (badarg (VTuple ((:) (VLit (Atom "integer_to_list")) ((:) v1
                ([]))))))
              Prelude.Nothing;
             Integer z -> (,) (RValSeq ((:)
              (string_to_vcons (string_of_int (to_int z))) ([])))
              Prelude.Nothing};
           _ -> (,) (RExc
            (badarg (VTuple ((:) (VLit (Atom "integer_to_list")) ((:) v1
              ([]))))))
            Prelude.Nothing};
         (:) v2 l1 ->
          case l1 of {
           ([]) -> (,) (RExc
            (badarg (VTuple ((:) (VLit (Atom "integer_to_list")) ((:) v1 ((:)
              v2 ([])))))))
            Prelude.Nothing;
           (:) _ _ -> (,) (RExc (undef (VLit (Atom fname)))) Prelude.Nothing}};
       _ ->
        case l of {
         ([]) ->
          case v1 of {
           VLit l0 ->
            case l0 of {
             Atom _ -> (,) (RExc
              (badarg (VTuple ((:) (VLit (Atom "integer_to_list")) ((:) v1
                ([]))))))
              Prelude.Nothing;
             Integer z -> (,) (RValSeq ((:)
              (string_to_vcons (string_of_int (to_int z))) ([])))
              Prelude.Nothing};
           _ -> (,) (RExc
            (badarg (VTuple ((:) (VLit (Atom "integer_to_list")) ((:) v1
              ([]))))))
            Prelude.Nothing};
         (:) v2 l0 ->
          case l0 of {
           ([]) -> (,) (RExc
            (badarg (VTuple ((:) (VLit (Atom "integer_to_list")) ((:) v1 ((:)
              v2 ([])))))))
            Prelude.Nothing;
           (:) _ _ -> (,) (RExc (undef (VLit (Atom fname)))) Prelude.Nothing}}}};
   _ -> (,) (RExc (undef (VLit (Atom fname)))) Prelude.Nothing}

eval_cmp :: Prelude.String -> Prelude.String -> (([]) Val) -> Redex
eval_cmp mname fname params =
  case convert_string_to_code ((,) mname fname) of {
   BLt ->
    case params of {
     ([]) -> RExc (undef (VLit (Atom fname)));
     (:) v1 l ->
      case l of {
       ([]) -> RExc (undef (VLit (Atom fname)));
       (:) v2 l0 ->
        case l0 of {
         ([]) ->
          case val_ltb v1 v2 of {
           Prelude.True -> RValSeq ((:) (VLit (Atom "true")) ([]));
           Prelude.False -> RValSeq ((:) (VLit (Atom "false")) ([]))};
         (:) _ _ -> RExc (undef (VLit (Atom fname)))}}};
   BLe ->
    case params of {
     ([]) -> RExc (undef (VLit (Atom fname)));
     (:) v1 l ->
      case l of {
       ([]) -> RExc (undef (VLit (Atom fname)));
       (:) v2 l0 ->
        case l0 of {
         ([]) ->
          case (Prelude.||) (val_ltb v1 v2) (val_eqb v1 v2) of {
           Prelude.True -> RValSeq ((:) (VLit (Atom "true")) ([]));
           Prelude.False -> RValSeq ((:) (VLit (Atom "false")) ([]))};
         (:) _ _ -> RExc (undef (VLit (Atom fname)))}}};
   BGt ->
    case params of {
     ([]) -> RExc (undef (VLit (Atom fname)));
     (:) v1 l ->
      case l of {
       ([]) -> RExc (undef (VLit (Atom fname)));
       (:) v2 l0 ->
        case l0 of {
         ([]) ->
          case val_ltb v2 v1 of {
           Prelude.True -> RValSeq ((:) (VLit (Atom "true")) ([]));
           Prelude.False -> RValSeq ((:) (VLit (Atom "false")) ([]))};
         (:) _ _ -> RExc (undef (VLit (Atom fname)))}}};
   BGe ->
    case params of {
     ([]) -> RExc (undef (VLit (Atom fname)));
     (:) v1 l ->
      case l of {
       ([]) -> RExc (undef (VLit (Atom fname)));
       (:) v2 l0 ->
        case l0 of {
         ([]) ->
          case (Prelude.||) (val_ltb v2 v1) (val_eqb v1 v2) of {
           Prelude.True -> RValSeq ((:) (VLit (Atom "true")) ([]));
           Prelude.False -> RValSeq ((:) (VLit (Atom "false")) ([]))};
         (:) _ _ -> RExc (undef (VLit (Atom fname)))}}};
   BMax ->
    case params of {
     ([]) -> RExc (undef (VLit (Atom fname)));
     (:) v1 l ->
      case l of {
       ([]) -> RExc (undef (VLit (Atom fname)));
       (:) v2 l0 ->
        case l0 of {
         ([]) ->
          case val_ltb v1 v2 of {
           Prelude.True -> RValSeq ((:) v2 ([]));
           Prelude.False -> RValSeq ((:) v1 ([]))};
         (:) _ _ -> RExc (undef (VLit (Atom fname)))}}};
   BMin ->
    case params of {
     ([]) -> RExc (undef (VLit (Atom fname)));
     (:) v1 l ->
      case l of {
       ([]) -> RExc (undef (VLit (Atom fname)));
       (:) v2 l0 ->
        case l0 of {
         ([]) ->
          case val_ltb v2 v1 of {
           Prelude.True -> RValSeq ((:) v2 ([]));
           Prelude.False -> RValSeq ((:) v1 ([]))};
         (:) _ _ -> RExc (undef (VLit (Atom fname)))}}};
   _ -> RExc (undef (VLit (Atom fname)))}

len :: Val -> Prelude.Maybe Prelude.Integer
len l =
  case l of {
   VNil -> Prelude.Just 0;
   VCons _ v2 ->
    case len v2 of {
     Prelude.Just n2 -> Prelude.Just (Prelude.succ n2);
     Prelude.Nothing -> Prelude.Nothing};
   _ -> Prelude.Nothing}

eval_length :: (([]) Val) -> Redex
eval_length params =
  case params of {
   ([]) -> RExc (undef (VLit (Atom "length")));
   (:) v l ->
    case l of {
     ([]) ->
      case len v of {
       Prelude.Just n -> RValSeq ((:) (VLit (Integer (of_nat0 n))) ([]));
       Prelude.Nothing -> RExc
        (badarg (VTuple ((:) (VLit (Atom "length")) ((:) v ([])))))};
     (:) _ _ -> RExc (undef (VLit (Atom "length")))}}

eval_tuple_size :: (([]) Val) -> Redex
eval_tuple_size params =
  case params of {
   ([]) -> RExc (undef (VLit (Atom "tuple_size")));
   (:) v l0 ->
    case v of {
     VLit _ ->
      case l0 of {
       ([]) -> RExc
        (badarg (VTuple ((:) (VLit (Atom "tuple_size")) ((:) v ([])))));
       (:) _ _ -> RExc (undef (VLit (Atom "tuple_size")))};
     VTuple l ->
      case l0 of {
       ([]) -> RValSeq ((:) (VLit (Integer
        (of_nat0 ((Data.List.genericLength) l)))) ([]));
       (:) _ _ -> RExc (undef (VLit (Atom "tuple_size")))};
     VMap _ ->
      case l0 of {
       ([]) -> RExc
        (badarg (VTuple ((:) (VLit (Atom "tuple_size")) ((:) v ([])))));
       (:) _ _ -> RExc (undef (VLit (Atom "tuple_size")))};
     _ ->
      case l0 of {
       ([]) -> RExc
        (badarg (VTuple ((:) (VLit (Atom "tuple_size")) ((:) v ([])))));
       (:) _ _ -> RExc (undef (VLit (Atom "tuple_size")))}}}

eval_hd_tl :: Prelude.String -> Prelude.String -> (([]) Val) -> Redex
eval_hd_tl mname fname params =
  case convert_string_to_code ((,) mname fname) of {
   BTl ->
    case params of {
     ([]) -> RExc (undef (VLit (Atom fname)));
     (:) v l ->
      case v of {
       VLit _ ->
        case l of {
         ([]) -> RExc
          (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v ([])))));
         (:) _ _ -> RExc (undef (VLit (Atom fname)))};
       VCons _ y ->
        case l of {
         ([]) -> RValSeq ((:) y ([]));
         (:) _ _ -> RExc (undef (VLit (Atom fname)))};
       VTuple _ ->
        case l of {
         ([]) -> RExc
          (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v ([])))));
         (:) _ _ -> RExc (undef (VLit (Atom fname)))};
       VMap _ ->
        case l of {
         ([]) -> RExc
          (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v ([])))));
         (:) _ _ -> RExc (undef (VLit (Atom fname)))};
       _ ->
        case l of {
         ([]) -> RExc
          (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v ([])))));
         (:) _ _ -> RExc (undef (VLit (Atom fname)))}}};
   BHd ->
    case params of {
     ([]) -> RExc (undef (VLit (Atom fname)));
     (:) v l ->
      case v of {
       VLit _ ->
        case l of {
         ([]) -> RExc
          (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v ([])))));
         (:) _ _ -> RExc (undef (VLit (Atom fname)))};
       VCons x _ ->
        case l of {
         ([]) -> RValSeq ((:) x ([]));
         (:) _ _ -> RExc (undef (VLit (Atom fname)))};
       VTuple _ ->
        case l of {
         ([]) -> RExc
          (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v ([])))));
         (:) _ _ -> RExc (undef (VLit (Atom fname)))};
       VMap _ ->
        case l of {
         ([]) -> RExc
          (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v ([])))));
         (:) _ _ -> RExc (undef (VLit (Atom fname)))};
       _ ->
        case l of {
         ([]) -> RExc
          (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v ([])))));
         (:) _ _ -> RExc (undef (VLit (Atom fname)))}}};
   _ -> RExc (undef (VLit (Atom fname)))}

eval_elem_tuple :: Prelude.String -> Prelude.String -> (([]) Val) -> Redex
eval_elem_tuple mname fname params =
  case convert_string_to_code ((,) mname fname) of {
   BElement ->
    case params of {
     ([]) -> RExc (undef (VLit (Atom fname)));
     (:) v1 l0 ->
      case v1 of {
       VLit l1 ->
        case l1 of {
         Atom _ ->
          case l0 of {
           ([]) -> RExc (undef (VLit (Atom fname)));
           (:) v2 l ->
            case l of {
             ([]) -> RExc
              (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2
                ([]))))));
             (:) _ _ -> RExc (undef (VLit (Atom fname)))}};
         Integer i ->
          case l0 of {
           ([]) -> RExc (undef (VLit (Atom fname)));
           (:) v2 l2 ->
            case v2 of {
             VLit _ ->
              case l2 of {
               ([]) -> RExc
                (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2
                  ([]))))));
               (:) _ _ -> RExc (undef (VLit (Atom fname)))};
             VTuple l ->
              case l2 of {
               ([]) ->
                (\fO fP fN n -> if n Prelude.== 0 then fO () else
                   if n Prelude.> 0 then fP n else
                   fN (Prelude.negate n))
                  (\_ -> RExc
                  (badarg (VTuple ((:) (VLit (Atom fname)) ((:) (VLit
                    (Integer i)) ((:) (VTuple l) ([])))))))
                  (\p ->
                  case nth_error l (pred (to_nat0 p)) of {
                   Prelude.Just v -> RValSeq ((:) v ([]));
                   Prelude.Nothing -> RExc
                    (badarg (VTuple ((:) (VLit (Atom fname)) ((:) (VLit
                      (Integer i)) ((:) (VTuple l) ([]))))))})
                  (\_ -> RExc
                  (badarg (VTuple ((:) (VLit (Atom fname)) ((:) (VLit
                    (Integer i)) ((:) (VTuple l) ([])))))))
                  i;
               (:) _ _ -> RExc (undef (VLit (Atom fname)))};
             VMap _ ->
              case l2 of {
               ([]) -> RExc
                (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2
                  ([]))))));
               (:) _ _ -> RExc (undef (VLit (Atom fname)))};
             _ ->
              case l2 of {
               ([]) -> RExc
                (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2
                  ([]))))));
               (:) _ _ -> RExc (undef (VLit (Atom fname)))}}}};
       VTuple _ ->
        case l0 of {
         ([]) -> RExc (undef (VLit (Atom fname)));
         (:) v2 l1 ->
          case l1 of {
           ([]) -> RExc
            (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2
              ([]))))));
           (:) _ _ -> RExc (undef (VLit (Atom fname)))}};
       VMap _ ->
        case l0 of {
         ([]) -> RExc (undef (VLit (Atom fname)));
         (:) v2 l1 ->
          case l1 of {
           ([]) -> RExc
            (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2
              ([]))))));
           (:) _ _ -> RExc (undef (VLit (Atom fname)))}};
       _ ->
        case l0 of {
         ([]) -> RExc (undef (VLit (Atom fname)));
         (:) v2 l ->
          case l of {
           ([]) -> RExc
            (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2
              ([]))))));
           (:) _ _ -> RExc (undef (VLit (Atom fname)))}}}};
   BSetElement ->
    case params of {
     ([]) -> RExc (undef (VLit (Atom fname)));
     (:) v1 l0 ->
      case v1 of {
       VLit l1 ->
        case l1 of {
         Atom _ ->
          case l0 of {
           ([]) -> RExc (undef (VLit (Atom fname)));
           (:) v2 l ->
            case l of {
             ([]) -> RExc (undef (VLit (Atom fname)));
             (:) v3 l2 ->
              case l2 of {
               ([]) -> RExc
                (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2 ((:)
                  v3 ([])))))));
               (:) _ _ -> RExc (undef (VLit (Atom fname)))}}};
         Integer i ->
          case l0 of {
           ([]) -> RExc (undef (VLit (Atom fname)));
           (:) v2 l2 ->
            case v2 of {
             VLit _ ->
              case l2 of {
               ([]) -> RExc (undef (VLit (Atom fname)));
               (:) v3 l3 ->
                case l3 of {
                 ([]) -> RExc
                  (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2
                    ((:) v3 ([])))))));
                 (:) _ _ -> RExc (undef (VLit (Atom fname)))}};
             VTuple l ->
              case l2 of {
               ([]) -> RExc (undef (VLit (Atom fname)));
               (:) v3 l3 ->
                case l3 of {
                 ([]) ->
                  (\fO fP fN n -> if n Prelude.== 0 then fO () else
                   if n Prelude.> 0 then fP n else
                   fN (Prelude.negate n))
                    (\_ -> RExc
                    (badarg (VTuple ((:) (VLit (Atom fname)) ((:) (VLit
                      (Integer i)) ((:) (VTuple l) ((:) v3 ([]))))))))
                    (\p ->
                    case replace_nth_error l (pred (to_nat0 p)) v3 of {
                     Prelude.Just l' -> RValSeq ((:) (VTuple l') ([]));
                     Prelude.Nothing -> RExc
                      (badarg (VTuple ((:) (VLit (Atom fname)) ((:) (VLit
                        (Integer i)) ((:) (VTuple l) ((:) v3 ([])))))))})
                    (\_ -> RExc
                    (badarg (VTuple ((:) (VLit (Atom fname)) ((:) (VLit
                      (Integer i)) ((:) (VTuple l) ((:) v3 ([]))))))))
                    i;
                 (:) _ _ -> RExc (undef (VLit (Atom fname)))}};
             VMap _ ->
              case l2 of {
               ([]) -> RExc (undef (VLit (Atom fname)));
               (:) v3 l3 ->
                case l3 of {
                 ([]) -> RExc
                  (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2
                    ((:) v3 ([])))))));
                 (:) _ _ -> RExc (undef (VLit (Atom fname)))}};
             _ ->
              case l2 of {
               ([]) -> RExc (undef (VLit (Atom fname)));
               (:) v3 l ->
                case l of {
                 ([]) -> RExc
                  (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2
                    ((:) v3 ([])))))));
                 (:) _ _ -> RExc (undef (VLit (Atom fname)))}}}}};
       VTuple _ ->
        case l0 of {
         ([]) -> RExc (undef (VLit (Atom fname)));
         (:) v2 l1 ->
          case l1 of {
           ([]) -> RExc (undef (VLit (Atom fname)));
           (:) v3 l2 ->
            case l2 of {
             ([]) -> RExc
              (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2 ((:)
                v3 ([])))))));
             (:) _ _ -> RExc (undef (VLit (Atom fname)))}}};
       VMap _ ->
        case l0 of {
         ([]) -> RExc (undef (VLit (Atom fname)));
         (:) v2 l1 ->
          case l1 of {
           ([]) -> RExc (undef (VLit (Atom fname)));
           (:) v3 l2 ->
            case l2 of {
             ([]) -> RExc
              (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2 ((:)
                v3 ([])))))));
             (:) _ _ -> RExc (undef (VLit (Atom fname)))}}};
       _ ->
        case l0 of {
         ([]) -> RExc (undef (VLit (Atom fname)));
         (:) v2 l ->
          case l of {
           ([]) -> RExc (undef (VLit (Atom fname)));
           (:) v3 l1 ->
            case l1 of {
             ([]) -> RExc
              (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2 ((:)
                v3 ([])))))));
             (:) _ _ -> RExc (undef (VLit (Atom fname)))}}}}};
   _ -> RExc (undef (VLit (Atom fname)))}

eval_tuple_bifs :: Prelude.String -> Prelude.String -> (([]) Val) -> Redex
eval_tuple_bifs mname fname params =
  case convert_string_to_code ((,) mname fname) of {
   BDeleteElement ->
    case params of {
     ([]) -> RExc (undef (VLit (Atom fname)));
     (:) v1 l0 ->
      case v1 of {
       VLit l1 ->
        case l1 of {
         Atom _ ->
          case l0 of {
           ([]) -> RExc (undef (VLit (Atom fname)));
           (:) v2 l ->
            case l of {
             ([]) -> RExc
              (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2
                ([]))))));
             (:) _ _ -> RExc (undef (VLit (Atom fname)))}};
         Integer i ->
          case l0 of {
           ([]) -> RExc (undef (VLit (Atom fname)));
           (:) v2 l2 ->
            case v2 of {
             VLit _ ->
              case l2 of {
               ([]) -> RExc
                (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2
                  ([]))))));
               (:) _ _ -> RExc (undef (VLit (Atom fname)))};
             VTuple l ->
              case l2 of {
               ([]) ->
                case (Prelude.&&) (leb1 ((\x -> x) 1) i)
                       (leb1 i (of_nat0 ((Data.List.genericLength) l))) of {
                 Prelude.True -> RValSeq ((:) (VTuple
                  ((Prelude.++) (firstn (sub (to_nat2 i) (Prelude.succ 0)) l)
                    (skipn (to_nat2 i) l)))
                  ([]));
                 Prelude.False -> RExc
                  (badarg (VTuple ((:) (VLit (Atom fname)) ((:) (VLit
                    (Integer i)) ((:) (VTuple l) ([]))))))};
               (:) _ _ -> RExc (undef (VLit (Atom fname)))};
             VMap _ ->
              case l2 of {
               ([]) -> RExc
                (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2
                  ([]))))));
               (:) _ _ -> RExc (undef (VLit (Atom fname)))};
             _ ->
              case l2 of {
               ([]) -> RExc
                (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2
                  ([]))))));
               (:) _ _ -> RExc (undef (VLit (Atom fname)))}}}};
       VTuple _ ->
        case l0 of {
         ([]) -> RExc (undef (VLit (Atom fname)));
         (:) v2 l1 ->
          case l1 of {
           ([]) -> RExc
            (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2
              ([]))))));
           (:) _ _ -> RExc (undef (VLit (Atom fname)))}};
       VMap _ ->
        case l0 of {
         ([]) -> RExc (undef (VLit (Atom fname)));
         (:) v2 l1 ->
          case l1 of {
           ([]) -> RExc
            (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2
              ([]))))));
           (:) _ _ -> RExc (undef (VLit (Atom fname)))}};
       _ ->
        case l0 of {
         ([]) -> RExc (undef (VLit (Atom fname)));
         (:) v2 l ->
          case l of {
           ([]) -> RExc
            (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2
              ([]))))));
           (:) _ _ -> RExc (undef (VLit (Atom fname)))}}}};
   BInsertElement ->
    case params of {
     ([]) -> RExc (undef (VLit (Atom fname)));
     (:) v1 l0 ->
      case v1 of {
       VLit l1 ->
        case l1 of {
         Atom _ ->
          case l0 of {
           ([]) -> RExc (undef (VLit (Atom fname)));
           (:) v2 l ->
            case l of {
             ([]) -> RExc (undef (VLit (Atom fname)));
             (:) v3 l2 ->
              case l2 of {
               ([]) -> RExc
                (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2 ((:)
                  v3 ([])))))));
               (:) _ _ -> RExc (undef (VLit (Atom fname)))}}};
         Integer i ->
          case l0 of {
           ([]) -> RExc (undef (VLit (Atom fname)));
           (:) v2 l2 ->
            case v2 of {
             VLit _ ->
              case l2 of {
               ([]) -> RExc (undef (VLit (Atom fname)));
               (:) v3 l3 ->
                case l3 of {
                 ([]) -> RExc
                  (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2
                    ((:) v3 ([])))))));
                 (:) _ _ -> RExc (undef (VLit (Atom fname)))}};
             VTuple l ->
              case l2 of {
               ([]) -> RExc (undef (VLit (Atom fname)));
               (:) v3 l3 ->
                case l3 of {
                 ([]) ->
                  case (Prelude.&&) (leb1 ((\x -> x) 1) i)
                         (leb1 i
                           ((Prelude.+)
                             (of_nat0 ((Data.List.genericLength) l))
                             ((\x -> x) 1))) of {
                   Prelude.True -> RValSeq ((:) (VTuple
                    ((Prelude.++)
                      (firstn (sub (to_nat2 i) (Prelude.succ 0)) l) ((:) v3
                      (skipn (sub (to_nat2 i) (Prelude.succ 0)) l))))
                    ([]));
                   Prelude.False -> RExc
                    (badarg (VTuple ((:) (VLit (Atom fname)) ((:) (VLit
                      (Integer i)) ((:) (VTuple l) ((:) v3 ([])))))))};
                 (:) _ _ -> RExc (undef (VLit (Atom fname)))}};
             VMap _ ->
              case l2 of {
               ([]) -> RExc (undef (VLit (Atom fname)));
               (:) v3 l3 ->
                case l3 of {
                 ([]) -> RExc
                  (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2
                    ((:) v3 ([])))))));
                 (:) _ _ -> RExc (undef (VLit (Atom fname)))}};
             _ ->
              case l2 of {
               ([]) -> RExc (undef (VLit (Atom fname)));
               (:) v3 l ->
                case l of {
                 ([]) -> RExc
                  (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2
                    ((:) v3 ([])))))));
                 (:) _ _ -> RExc (undef (VLit (Atom fname)))}}}}};
       VTuple _ ->
        case l0 of {
         ([]) -> RExc (undef (VLit (Atom fname)));
         (:) v2 l1 ->
          case l1 of {
           ([]) -> RExc (undef (VLit (Atom fname)));
           (:) v3 l2 ->
            case l2 of {
             ([]) -> RExc
              (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2 ((:)
                v3 ([])))))));
             (:) _ _ -> RExc (undef (VLit (Atom fname)))}}};
       VMap _ ->
        case l0 of {
         ([]) -> RExc (undef (VLit (Atom fname)));
         (:) v2 l1 ->
          case l1 of {
           ([]) -> RExc (undef (VLit (Atom fname)));
           (:) v3 l2 ->
            case l2 of {
             ([]) -> RExc
              (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2 ((:)
                v3 ([])))))));
             (:) _ _ -> RExc (undef (VLit (Atom fname)))}}};
       _ ->
        case l0 of {
         ([]) -> RExc (undef (VLit (Atom fname)));
         (:) v2 l ->
          case l of {
           ([]) -> RExc (undef (VLit (Atom fname)));
           (:) v3 l1 ->
            case l1 of {
             ([]) -> RExc
              (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2 ((:)
                v3 ([])))))));
             (:) _ _ -> RExc (undef (VLit (Atom fname)))}}}}};
   BMakeTuple ->
    case params of {
     ([]) -> RExc (undef (VLit (Atom fname)));
     (:) v1 l ->
      case v1 of {
       VLit l0 ->
        case l0 of {
         Atom _ ->
          case l of {
           ([]) -> RExc (undef (VLit (Atom fname)));
           (:) v2 l1 ->
            case l1 of {
             ([]) -> RExc
              (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2
                ([]))))));
             (:) _ _ -> RExc (undef (VLit (Atom fname)))}};
         Integer n ->
          case l of {
           ([]) -> RExc (undef (VLit (Atom fname)));
           (:) v2 l1 ->
            case l1 of {
             ([]) ->
              case leb1 0 n of {
               Prelude.True -> RValSeq ((:) (VTuple (repeat v2 (to_nat2 n)))
                ([]));
               Prelude.False -> RExc
                (badarg (VTuple ((:) (VLit (Atom fname)) ((:) (VLit (Integer
                  n)) ((:) v2 ([]))))))};
             (:) _ _ -> RExc (undef (VLit (Atom fname)))}}};
       VTuple _ ->
        case l of {
         ([]) -> RExc (undef (VLit (Atom fname)));
         (:) v2 l1 ->
          case l1 of {
           ([]) -> RExc
            (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2
              ([]))))));
           (:) _ _ -> RExc (undef (VLit (Atom fname)))}};
       VMap _ ->
        case l of {
         ([]) -> RExc (undef (VLit (Atom fname)));
         (:) v2 l1 ->
          case l1 of {
           ([]) -> RExc
            (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2
              ([]))))));
           (:) _ _ -> RExc (undef (VLit (Atom fname)))}};
       _ ->
        case l of {
         ([]) -> RExc (undef (VLit (Atom fname)));
         (:) v2 l0 ->
          case l0 of {
           ([]) -> RExc
            (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2
              ([]))))));
           (:) _ _ -> RExc (undef (VLit (Atom fname)))}}}};
   BSize ->
    case params of {
     ([]) -> RExc (undef (VLit (Atom fname)));
     (:) v l0 ->
      case v of {
       VLit _ ->
        case l0 of {
         ([]) -> RExc
          (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v ([])))));
         (:) _ _ -> RExc (undef (VLit (Atom fname)))};
       VTuple l ->
        case l0 of {
         ([]) -> RValSeq ((:) (VLit (Integer
          (of_nat0 ((Data.List.genericLength) l)))) ([]));
         (:) _ _ -> RExc (undef (VLit (Atom fname)))};
       VMap _ ->
        case l0 of {
         ([]) -> RExc
          (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v ([])))));
         (:) _ _ -> RExc (undef (VLit (Atom fname)))};
       VBitstring b ->
        case l0 of {
         ([]) -> RValSeq ((:) (VLit (Integer
          (of_N
            (div (bvn_n b) (Npos ((\x -> 2 Prelude.* x)
              ((\x -> 2 Prelude.* x) ((\x -> 2 Prelude.* x) 1))))))))
          ([]));
         (:) _ _ -> RExc (undef (VLit (Atom fname)))};
       _ ->
        case l0 of {
         ([]) -> RExc
          (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v ([])))));
         (:) _ _ -> RExc (undef (VLit (Atom fname)))}}};
   _ -> RExc (undef (VLit (Atom fname)))}

eval_error :: Prelude.String -> Prelude.String -> (([]) Val) -> Prelude.Maybe
              Exception
eval_error mname fname params =
  case convert_string_to_code ((,) mname fname) of {
   BError ->
    case params of {
     ([]) -> Prelude.Just (undef (VLit (Atom fname)));
     (:) reason l ->
      case l of {
       ([]) -> Prelude.Just ((,) ((,) Error reason) VNil);
       (:) args l0 ->
        case l0 of {
         ([]) -> Prelude.Just ((,) ((,) Error reason) args);
         (:) _ l1 ->
          case l1 of {
           ([]) -> Prelude.Just ((,) ((,) Error reason) args);
           (:) _ _ -> Prelude.Just (undef (VLit (Atom fname)))}}}};
   BExit ->
    case params of {
     ([]) -> Prelude.Just (undef (VLit (Atom fname)));
     (:) reason l ->
      case l of {
       ([]) -> Prelude.Just ((,) ((,) Exit reason) VNil);
       (:) _ l0 ->
        case l0 of {
         ([]) -> Prelude.Nothing;
         (:) _ _ -> Prelude.Just (undef (VLit (Atom fname)))}}};
   BThrow ->
    case params of {
     ([]) -> Prelude.Just (undef (VLit (Atom fname)));
     (:) reason l ->
      case l of {
       ([]) -> Prelude.Just ((,) ((,) Throw reason) VNil);
       (:) _ _ -> Prelude.Just (undef (VLit (Atom fname)))}};
   _ -> Prelude.Just (undef (VLit (Atom fname)))}

eval_primop_error :: Prelude.String -> (([]) Val) -> Prelude.Maybe Exception
eval_primop_error fname params =
  case convert_primop_to_code fname of {
   PMatchFail ->
    case params of {
     ([]) -> Prelude.Nothing;
     (:) val l ->
      case val of {
       VLit _ ->
        case l of {
         ([]) -> Prelude.Just ((,) ((,) Error val) VNil);
         (:) _ _ -> Prelude.Nothing};
       VTuple l0 ->
        case l0 of {
         ([]) ->
          case l of {
           ([]) -> Prelude.Just ((,) ((,) Error val) VNil);
           (:) _ _ -> Prelude.Nothing};
         (:) v args ->
          case v of {
           VLit l1 ->
            case l1 of {
             Atom a ->
              case l of {
               ([]) ->
                case ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                       a "function_clause" of {
                 Prelude.True -> Prelude.Just ((,) ((,) Error (VLit (Atom
                  a))) (VTuple args));
                 Prelude.False -> Prelude.Just ((,) ((,) Error (VTuple ((:)
                  (VLit (Atom a)) args))) VNil)};
               (:) _ _ -> Prelude.Nothing};
             Integer _ ->
              case l of {
               ([]) -> Prelude.Just ((,) ((,) Error val) VNil);
               (:) _ _ -> Prelude.Nothing}};
           VTuple _ ->
            case l of {
             ([]) -> Prelude.Just ((,) ((,) Error val) VNil);
             (:) _ _ -> Prelude.Nothing};
           VMap _ ->
            case l of {
             ([]) -> Prelude.Just ((,) ((,) Error val) VNil);
             (:) _ _ -> Prelude.Nothing};
           _ ->
            case l of {
             ([]) -> Prelude.Just ((,) ((,) Error val) VNil);
             (:) _ _ -> Prelude.Nothing}}};
       VMap _ ->
        case l of {
         ([]) -> Prelude.Just ((,) ((,) Error val) VNil);
         (:) _ _ -> Prelude.Nothing};
       _ ->
        case l of {
         ([]) -> Prelude.Just ((,) ((,) Error val) VNil);
         (:) _ _ -> Prelude.Nothing}}};
   PRaise ->
    case params of {
     ([]) -> Prelude.Nothing;
     (:) stacktrace l ->
      case l of {
       ([]) -> Prelude.Nothing;
       (:) reas l0 ->
        case l0 of {
         ([]) -> Prelude.Just ((,) ((,) Error reas) stacktrace);
         (:) _ _ -> Prelude.Nothing}}};
   _ -> Prelude.Just (undef (VLit (Atom fname)))}

primop_eval :: Prelude.String -> (([]) Val) -> Prelude.Maybe
               ((,) Redex (Prelude.Maybe SideEffect))
primop_eval fname params =
  case convert_primop_to_code fname of {
   PMatchFail ->
    case eval_primop_error fname params of {
     Prelude.Just exc -> Prelude.Just ((,) (RExc exc) Prelude.Nothing);
     Prelude.Nothing -> Prelude.Nothing};
   PRaise ->
    case eval_primop_error fname params of {
     Prelude.Just exc -> Prelude.Just ((,) (RExc exc) Prelude.Nothing);
     Prelude.Nothing -> Prelude.Nothing};
   PNothing -> Prelude.Just ((,) (RExc (undef (VLit (Atom fname))))
    Prelude.Nothing);
   _ -> Prelude.Nothing}

eval_concurrent :: Prelude.String -> Prelude.String -> (([]) Val) ->
                   Prelude.Maybe Exception
eval_concurrent mname fname params =
  case convert_string_to_code ((,) mname fname) of {
   BSend ->
    case params of {
     ([]) -> Prelude.Just (undef (VLit (Atom fname)));
     (:) _ l ->
      case l of {
       ([]) -> Prelude.Just (undef (VLit (Atom fname)));
       (:) _ l0 ->
        case l0 of {
         ([]) -> Prelude.Nothing;
         (:) _ _ -> Prelude.Just (undef (VLit (Atom fname)))}}};
   BSpawn ->
    case params of {
     ([]) -> Prelude.Just (undef (VLit (Atom fname)));
     (:) _ l ->
      case l of {
       ([]) -> Prelude.Just (undef (VLit (Atom fname)));
       (:) _ l0 ->
        case l0 of {
         ([]) -> Prelude.Nothing;
         (:) _ _ -> Prelude.Just (undef (VLit (Atom fname)))}}};
   BSpawnLink ->
    case params of {
     ([]) -> Prelude.Just (undef (VLit (Atom fname)));
     (:) _ l ->
      case l of {
       ([]) -> Prelude.Just (undef (VLit (Atom fname)));
       (:) _ l0 ->
        case l0 of {
         ([]) -> Prelude.Nothing;
         (:) _ _ -> Prelude.Just (undef (VLit (Atom fname)))}}};
   BProcessFlag ->
    case params of {
     ([]) -> Prelude.Just (undef (VLit (Atom fname)));
     (:) _ l ->
      case l of {
       ([]) -> Prelude.Just (undef (VLit (Atom fname)));
       (:) _ l0 ->
        case l0 of {
         ([]) -> Prelude.Nothing;
         (:) _ _ -> Prelude.Just (undef (VLit (Atom fname)))}}};
   BSelf ->
    case params of {
     ([]) -> Prelude.Nothing;
     (:) _ _ -> Prelude.Just (undef (VLit (Atom fname)))};
   BLink ->
    case params of {
     ([]) -> Prelude.Just (undef (VLit (Atom fname)));
     (:) _ l ->
      case l of {
       ([]) -> Prelude.Nothing;
       (:) _ _ -> Prelude.Just (undef (VLit (Atom fname)))}};
   BUnLink ->
    case params of {
     ([]) -> Prelude.Just (undef (VLit (Atom fname)));
     (:) _ l ->
      case l of {
       ([]) -> Prelude.Nothing;
       (:) _ _ -> Prelude.Just (undef (VLit (Atom fname)))}};
   _ -> Prelude.Just (undef (VLit (Atom fname)))}

eval_map_bifs :: Prelude.String -> Prelude.String -> (([]) Val) -> Redex
eval_map_bifs mname fname params =
  case convert_string_to_code ((,) mname fname) of {
   BGet ->
    case params of {
     ([]) -> RExc (undef (VLit (Atom fname)));
     (:) key l ->
      case l of {
       ([]) -> RExc (undef (VLit (Atom fname)));
       (:) map l0 ->
        case l0 of {
         ([]) ->
          case map of {
           VMap contents ->
            case map_get key contents of {
             Prelude.Just v -> RValSeq ((:) v ([]));
             Prelude.Nothing -> RExc (badkey key)};
           _ -> RExc (badmap map)};
         (:) default0 l1 ->
          case l1 of {
           ([]) ->
            case map of {
             VMap contents ->
              case map_get key contents of {
               Prelude.Just v -> RValSeq ((:) v ([]));
               Prelude.Nothing -> RValSeq ((:) default0 ([]))};
             _ -> RExc (badmap map)};
           (:) _ _ -> RExc (undef (VLit (Atom fname)))}}}};
   BPut ->
    case params of {
     ([]) -> RExc (undef (VLit (Atom fname)));
     (:) key l ->
      case l of {
       ([]) -> RExc (undef (VLit (Atom fname)));
       (:) value l0 ->
        case l0 of {
         ([]) -> RExc (undef (VLit (Atom fname)));
         (:) map l1 ->
          case l1 of {
           ([]) ->
            case map of {
             VMap contents -> RValSeq ((:) (VMap
              (map_put key value contents)) ([]));
             _ -> RExc (badmap map)};
           (:) _ _ -> RExc (undef (VLit (Atom fname)))}}}};
   BMapSize ->
    case params of {
     ([]) -> RExc (undef (VLit (Atom fname)));
     (:) map l ->
      case map of {
       VLit _ ->
        case l of {
         ([]) -> RExc (badmap map);
         (:) _ _ -> RExc (undef (VLit (Atom fname)))};
       VTuple _ ->
        case l of {
         ([]) -> RExc (badmap map);
         (:) _ _ -> RExc (undef (VLit (Atom fname)))};
       VMap contents ->
        case l of {
         ([]) -> RValSeq ((:) (VLit (Integer
          (of_nat0 ((Data.List.genericLength) contents)))) ([]));
         (:) _ _ -> RExc (undef (VLit (Atom fname)))};
       _ ->
        case l of {
         ([]) -> RExc (badmap map);
         (:) _ _ -> RExc (undef (VLit (Atom fname)))}}};
   BFromKeys ->
    case params of {
     ([]) -> RExc (undef (VLit (Atom fname)));
     (:) keys l ->
      case l of {
       ([]) -> RExc (undef (VLit (Atom fname)));
       (:) value l0 ->
        case l0 of {
         ([]) ->
          case mk_list keys of {
           Prelude.Just l1 -> RValSeq ((:) (VMap
            (fold_left (\m k -> map_put k value m) l1 ([]))) ([]));
           Prelude.Nothing -> RExc
            (badarg (VTuple ((:) (VLit (Atom fname)) ((:) keys ((:) value
              ([]))))))};
         (:) _ _ -> RExc (undef (VLit (Atom fname)))}}};
   _ -> RExc (undef (VLit (Atom fname)))}

eval_bin_size :: Prelude.String -> Prelude.String -> (([]) Val) -> Redex
eval_bin_size mname fname params =
  case convert_string_to_code ((,) mname fname) of {
   BByteSize ->
    case params of {
     ([]) -> RExc (undef (VLit (Atom fname)));
     (:) v l ->
      case v of {
       VLit _ ->
        case l of {
         ([]) -> RExc
          (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v ([])))));
         (:) _ _ -> RExc (undef (VLit (Atom fname)))};
       VTuple _ ->
        case l of {
         ([]) -> RExc
          (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v ([])))));
         (:) _ _ -> RExc (undef (VLit (Atom fname)))};
       VMap _ ->
        case l of {
         ([]) -> RExc
          (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v ([])))));
         (:) _ _ -> RExc (undef (VLit (Atom fname)))};
       VBitstring b ->
        case l of {
         ([]) -> RValSeq ((:) (VLit (Integer (of_N (bvn_byte_size b)))) ([]));
         (:) _ _ -> RExc (undef (VLit (Atom fname)))};
       _ ->
        case l of {
         ([]) -> RExc
          (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v ([])))));
         (:) _ _ -> RExc (undef (VLit (Atom fname)))}}};
   BBitSize ->
    case params of {
     ([]) -> RExc (undef (VLit (Atom fname)));
     (:) v l ->
      case v of {
       VLit _ ->
        case l of {
         ([]) -> RExc
          (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v ([])))));
         (:) _ _ -> RExc (undef (VLit (Atom fname)))};
       VTuple _ ->
        case l of {
         ([]) -> RExc
          (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v ([])))));
         (:) _ _ -> RExc (undef (VLit (Atom fname)))};
       VMap _ ->
        case l of {
         ([]) -> RExc
          (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v ([])))));
         (:) _ _ -> RExc (undef (VLit (Atom fname)))};
       VBitstring b ->
        case l of {
         ([]) -> RValSeq ((:) (VLit (Integer (of_N (bvn_n b)))) ([]));
         (:) _ _ -> RExc (undef (VLit (Atom fname)))};
       _ ->
        case l of {
         ([]) -> RExc
          (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v ([])))));
         (:) _ _ -> RExc (undef (VLit (Atom fname)))}}};
   _ -> RExc (undef (VLit (Atom fname)))}

get_bin_size :: Val -> Prelude.Integer -> N -> Prelude.Maybe N
get_bin_size v unit0 default0 =
  case v of {
   VLit l ->
    case l of {
     Atom a ->
      case ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
             a "all" of {
       Prelude.True -> Prelude.Just default0;
       Prelude.False -> Prelude.Nothing};
     Integer x ->
      case ltb1 x 0 of {
       Prelude.True -> Prelude.Nothing;
       Prelude.False -> Prelude.Just (mul1 (abs_N x) (of_nat unit0))}};
   _ -> Prelude.Nothing}

segment_to_bitstring :: Val -> Val -> Prelude.Integer -> BinType -> BinEnd ->
                        Prelude.Maybe Redex
segment_to_bitstring v size0 unit0 type0 endian =
  case type0 of {
   IntType ->
    case size0 of {
     VLit l ->
      case l of {
       Atom _ -> Prelude.Just (RExc
        (badarg (VTuple ((:) (VLit (Atom "eval_bits")) ((:) (VTuple ((:) v
          ((:) size0 ([])))) ([]))))));
       Integer vsize ->
        case ltb1 vsize 0 of {
         Prelude.True -> Prelude.Just (RExc
          (badarg (VTuple ((:) (VLit (Atom "eval_bits")) ((:) (VTuple ((:) v
            ((:) size0 ([])))) ([]))))));
         Prelude.False ->
          let {fullsize = mul1 (abs_N vsize) (of_nat unit0)} in
          case v of {
           VLit l0 ->
            case l0 of {
             Atom _ -> Prelude.Just (RExc
              (badarg (VTuple ((:) (VLit (Atom "eval_bits")) ((:) (VTuple
                ((:) v ((:) size0 ([])))) ([]))))));
             Integer x ->
              case endian of {
               LittleEndian -> Prelude.Just (RValSeq ((:) (VBitstring
                (Bv_to_bvn fullsize (z_to_bv_little fullsize x))) ([])));
               _ -> Prelude.Just (RValSeq ((:) (VBitstring (Bv_to_bvn
                fullsize (z_to_bv fullsize x))) ([])))}};
           _ -> Prelude.Just (RExc
            (badarg (VTuple ((:) (VLit (Atom "eval_bits")) ((:) (VTuple ((:)
              v ((:) size0 ([])))) ([]))))))}}};
     _ -> Prelude.Just (RExc
      (badarg (VTuple ((:) (VLit (Atom "eval_bits")) ((:) (VTuple ((:) v ((:)
        size0 ([])))) ([]))))))};
   BinaryType ->
    case v of {
     VBitstring bits ->
      case get_bin_size size0 unit0 (bvn_n bits) of {
       Prelude.Just fullsize ->
        case (Prelude.&&)
               (eqb0
                 (modulo fullsize (Npos ((\x -> 2 Prelude.* x)
                   ((\x -> 2 Prelude.* x) ((\x -> 2 Prelude.* x) 1)))))
                 N0)
               ((Prelude.<=) (to_nat1 fullsize) (to_nat1 (bvn_n bits))) of {
         Prelude.True -> Prelude.Just (RValSeq ((:) (VBitstring (Bv_to_bvn
          fullsize
          (bv_extract (bvn_n bits) (sub1 (bvn_n bits) fullsize) fullsize
            (bvn_val bits))))
          ([])));
         Prelude.False -> Prelude.Just (RExc
          (badarg (VTuple ((:) (VLit (Atom "eval_bits")) ((:) (VTuple ((:) v
            ((:) size0 ([])))) ([]))))))};
       Prelude.Nothing -> Prelude.Just (RExc
        (badarg (VTuple ((:) (VLit (Atom "eval_bits")) ((:) (VTuple ((:) v
          ((:) size0 ([])))) ([]))))))};
     _ -> Prelude.Just (RExc
      (badarg (VTuple ((:) (VLit (Atom "eval_bits")) ((:) (VTuple ((:) v ((:)
        size0 ([])))) ([]))))))};
   BitstringType ->
    case (Prelude.==) unit0 (Prelude.succ 0) of {
     Prelude.True ->
      case v of {
       VBitstring bits ->
        case get_bin_size size0 unit0 (bvn_n bits) of {
         Prelude.Just fullsize ->
          case (Prelude.<=) (to_nat1 fullsize) (to_nat1 (bvn_n bits)) of {
           Prelude.True -> Prelude.Just (RValSeq ((:) (VBitstring (Bv_to_bvn
            fullsize
            (bv_extract (bvn_n bits) (sub1 (bvn_n bits) fullsize) fullsize
              (bvn_val bits))))
            ([])));
           Prelude.False -> Prelude.Just (RExc
            (badarg (VTuple ((:) (VLit (Atom "eval_bits")) ((:) (VTuple ((:)
              v ((:) size0 ([])))) ([]))))))};
         Prelude.Nothing -> Prelude.Just (RExc
          (badarg (VTuple ((:) (VLit (Atom "eval_bits")) ((:) (VTuple ((:) v
            ((:) size0 ([])))) ([]))))))};
       _ -> Prelude.Just (RExc
        (badarg (VTuple ((:) (VLit (Atom "eval_bits")) ((:) (VTuple ((:) v
          ((:) size0 ([])))) ([]))))))};
     Prelude.False -> Prelude.Just (RExc
      (badarg (VTuple ((:) (VLit (Atom "eval_bits")) ((:) (VTuple ((:) v ((:)
        size0 ([])))) ([]))))))};
   _ -> Prelude.Nothing}

eval_bin_to_list :: Prelude.String -> Prelude.String -> (([]) Val) -> Redex
eval_bin_to_list mname fname params =
  case convert_string_to_code ((,) mname fname) of {
   BBinaryToList ->
    case params of {
     ([]) -> RExc (undef (VLit (Atom fname)));
     (:) v l ->
      case v of {
       VLit _ ->
        case l of {
         ([]) -> RExc
          (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v ([])))));
         (:) _ _ -> RExc (undef (VLit (Atom fname)))};
       VTuple _ ->
        case l of {
         ([]) -> RExc
          (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v ([])))));
         (:) _ _ -> RExc (undef (VLit (Atom fname)))};
       VMap _ ->
        case l of {
         ([]) -> RExc
          (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v ([])))));
         (:) _ _ -> RExc (undef (VLit (Atom fname)))};
       VBitstring b ->
        case l of {
         ([]) ->
          case eqb0
                 (modulo (bvn_n b) (Npos ((\x -> 2 Prelude.* x)
                   ((\x -> 2 Prelude.* x) ((\x -> 2 Prelude.* x) 1)))))
                 N0 of {
           Prelude.True ->
            case bvn_to_bytes b of {
             (,) bytes _ -> RValSeq ((:)
              (meta_to_cons
                ((Prelude.map) (compose (\x -> VLit x) (\x -> Integer x))
                  bytes))
              ([]))};
           Prelude.False -> RExc
            (badarg (VTuple ((:) (VLit (Atom fname)) ((:) (VBitstring b)
              ([])))))};
         (:) _ _ -> RExc (undef (VLit (Atom fname)))};
       _ ->
        case l of {
         ([]) -> RExc
          (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v ([])))));
         (:) _ _ -> RExc (undef (VLit (Atom fname)))}}};
   BBitstringToList ->
    case params of {
     ([]) -> RExc (undef (VLit (Atom fname)));
     (:) v l ->
      case v of {
       VLit _ ->
        case l of {
         ([]) -> RExc
          (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v ([])))));
         (:) _ _ -> RExc (undef (VLit (Atom fname)))};
       VTuple _ ->
        case l of {
         ([]) -> RExc
          (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v ([])))));
         (:) _ _ -> RExc (undef (VLit (Atom fname)))};
       VMap _ ->
        case l of {
         ([]) -> RExc
          (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v ([])))));
         (:) _ _ -> RExc (undef (VLit (Atom fname)))};
       VBitstring b ->
        case l of {
         ([]) ->
          case bvn_to_bytes b of {
           (,) bytes rems -> RValSeq ((:)
            (meta_to_cons
              ((Prelude.++)
                ((Prelude.map) (compose (\x -> VLit x) (\x -> Integer x))
                  bytes)
                (case eqb0
                        (modulo (bvn_n b) (Npos ((\x -> 2 Prelude.* x)
                          ((\x -> 2 Prelude.* x) ((\x -> 2 Prelude.* x)
                          1)))))
                        N0 of {
                  Prelude.True -> ([]);
                  Prelude.False -> (:) (VBitstring rems) ([])})))
            ([]))};
         (:) _ _ -> RExc (undef (VLit (Atom fname)))};
       _ ->
        case l of {
         ([]) -> RExc
          (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v ([])))));
         (:) _ _ -> RExc (undef (VLit (Atom fname)))}}};
   _ -> RExc (undef (VLit (Atom fname)))}

iolist_bits :: Val -> Prelude.Maybe Bvn
iolist_bits v =
  case v of {
   VNil -> Prelude.Just bvn_empty;
   VCons h t ->
    case h of {
     VLit l ->
      case l of {
       Atom _ ->
        case iolist_bits h of {
         Prelude.Just a ->
          case iolist_bits t of {
           Prelude.Just b -> Prelude.Just (bvn_app a b);
           Prelude.Nothing -> Prelude.Nothing};
         Prelude.Nothing -> Prelude.Nothing};
       Integer z ->
        case (Prelude.&&) (leb1 0 z)
               (leb1 z ((\x -> x) ((\x -> 2 Prelude.* x Prelude.+ 1)
                 ((\x -> 2 Prelude.* x Prelude.+ 1)
                 ((\x -> 2 Prelude.* x Prelude.+ 1)
                 ((\x -> 2 Prelude.* x Prelude.+ 1)
                 ((\x -> 2 Prelude.* x Prelude.+ 1)
                 ((\x -> 2 Prelude.* x Prelude.+ 1)
                 ((\x -> 2 Prelude.* x Prelude.+ 1) 1))))))))) of {
         Prelude.True -> option_map (bvn_app (bvn_byte z)) (iolist_bits t);
         Prelude.False -> Prelude.Nothing}};
     _ ->
      case iolist_bits h of {
       Prelude.Just a ->
        case iolist_bits t of {
         Prelude.Just b -> Prelude.Just (bvn_app a b);
         Prelude.Nothing -> Prelude.Nothing};
       Prelude.Nothing -> Prelude.Nothing}};
   VBitstring b ->
    case bvn_aligned b of {
     Prelude.True -> Prelude.Just b;
     Prelude.False -> Prelude.Nothing};
   _ -> Prelude.Nothing}

eval_conversion :: Prelude.String -> Prelude.String -> (([]) Val) -> (,)
                   Redex (Prelude.Maybe SideEffect)
eval_conversion mname fname params =
  case convert_string_to_code ((,) mname fname) of {
   BListToInteger ->
    case params of {
     ([]) -> (,) (RExc (undef (VLit (Atom fname)))) Prelude.Nothing;
     (:) v1 l ->
      case l of {
       ([]) ->
        case mk_byte_list v1 of {
         Prelude.Just cs ->
          case parse_integer (Prelude.succ (Prelude.succ (Prelude.succ
                 (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
                 (Prelude.succ (Prelude.succ (Prelude.succ 0)))))))))) cs of {
           Prelude.Just z -> (,) (RValSeq ((:) (VLit (Integer z)) ([])))
            Prelude.Nothing;
           Prelude.Nothing -> (,) (RExc
            (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ([]))))))
            Prelude.Nothing};
         Prelude.Nothing -> (,) (RExc
          (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ([]))))))
          Prelude.Nothing};
       (:) v2 l0 ->
        case v2 of {
         VLit l1 ->
          case l1 of {
           Atom _ ->
            case l0 of {
             ([]) -> (,) (RExc
              (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2
                ([])))))))
              Prelude.Nothing;
             (:) _ _ -> (,) (RExc (undef (VLit (Atom fname))))
              Prelude.Nothing};
           Integer base ->
            case l0 of {
             ([]) ->
              case mk_byte_list v1 of {
               Prelude.Just cs ->
                case parse_integer (to_nat2 base) cs of {
                 Prelude.Just z -> (,) (RValSeq ((:) (VLit (Integer z))
                  ([]))) Prelude.Nothing;
                 Prelude.Nothing -> (,) (RExc
                  (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) (VLit
                    (Integer base)) ([])))))))
                  Prelude.Nothing};
               Prelude.Nothing -> (,) (RExc
                (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) (VLit
                  (Integer base)) ([])))))))
                Prelude.Nothing};
             (:) _ _ -> (,) (RExc (undef (VLit (Atom fname))))
              Prelude.Nothing}};
         VTuple _ ->
          case l0 of {
           ([]) -> (,) (RExc
            (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2
              ([])))))))
            Prelude.Nothing;
           (:) _ _ -> (,) (RExc (undef (VLit (Atom fname)))) Prelude.Nothing};
         VMap _ ->
          case l0 of {
           ([]) -> (,) (RExc
            (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2
              ([])))))))
            Prelude.Nothing;
           (:) _ _ -> (,) (RExc (undef (VLit (Atom fname)))) Prelude.Nothing};
         _ ->
          case l0 of {
           ([]) -> (,) (RExc
            (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2
              ([])))))))
            Prelude.Nothing;
           (:) _ _ -> (,) (RExc (undef (VLit (Atom fname)))) Prelude.Nothing}}}};
   BBinaryToInteger ->
    case params of {
     ([]) -> (,) (RExc (undef (VLit (Atom fname)))) Prelude.Nothing;
     (:) v1 l ->
      case v1 of {
       VLit _ ->
        case l of {
         ([]) -> (,) (RExc
          (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ([]))))))
          Prelude.Nothing;
         (:) v2 l1 ->
          case l1 of {
           ([]) -> (,) (RExc
            (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2
              ([])))))))
            Prelude.Nothing;
           (:) _ _ -> (,) (RExc (undef (VLit (Atom fname)))) Prelude.Nothing}};
       VTuple _ ->
        case l of {
         ([]) -> (,) (RExc
          (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ([]))))))
          Prelude.Nothing;
         (:) v2 l1 ->
          case l1 of {
           ([]) -> (,) (RExc
            (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2
              ([])))))))
            Prelude.Nothing;
           (:) _ _ -> (,) (RExc (undef (VLit (Atom fname)))) Prelude.Nothing}};
       VMap _ ->
        case l of {
         ([]) -> (,) (RExc
          (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ([]))))))
          Prelude.Nothing;
         (:) v2 l1 ->
          case l1 of {
           ([]) -> (,) (RExc
            (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2
              ([])))))))
            Prelude.Nothing;
           (:) _ _ -> (,) (RExc (undef (VLit (Atom fname)))) Prelude.Nothing}};
       VBitstring b ->
        case l of {
         ([]) ->
          case case bvn_aligned b of {
                Prelude.True ->
                 parse_integer (Prelude.succ (Prelude.succ (Prelude.succ
                   (Prelude.succ (Prelude.succ (Prelude.succ (Prelude.succ
                   (Prelude.succ (Prelude.succ (Prelude.succ 0))))))))))
                   (bvn_to_chars b);
                Prelude.False -> Prelude.Nothing} of {
           Prelude.Just z -> (,) (RValSeq ((:) (VLit (Integer z)) ([])))
            Prelude.Nothing;
           Prelude.Nothing -> (,) (RExc
            (badarg (VTuple ((:) (VLit (Atom fname)) ((:) (VBitstring b)
              ([]))))))
            Prelude.Nothing};
         (:) v2 l0 ->
          case v2 of {
           VLit l1 ->
            case l1 of {
             Atom _ ->
              case l0 of {
               ([]) -> (,) (RExc
                (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2
                  ([])))))))
                Prelude.Nothing;
               (:) _ _ -> (,) (RExc (undef (VLit (Atom fname))))
                Prelude.Nothing};
             Integer base ->
              case l0 of {
               ([]) ->
                case case bvn_aligned b of {
                      Prelude.True ->
                       parse_integer (to_nat2 base) (bvn_to_chars b);
                      Prelude.False -> Prelude.Nothing} of {
                 Prelude.Just z -> (,) (RValSeq ((:) (VLit (Integer z))
                  ([]))) Prelude.Nothing;
                 Prelude.Nothing -> (,) (RExc
                  (badarg (VTuple ((:) (VLit (Atom fname)) ((:) (VBitstring
                    b) ((:) (VLit (Integer base)) ([])))))))
                  Prelude.Nothing};
               (:) _ _ -> (,) (RExc (undef (VLit (Atom fname))))
                Prelude.Nothing}};
           VTuple _ ->
            case l0 of {
             ([]) -> (,) (RExc
              (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2
                ([])))))))
              Prelude.Nothing;
             (:) _ _ -> (,) (RExc (undef (VLit (Atom fname))))
              Prelude.Nothing};
           VMap _ ->
            case l0 of {
             ([]) -> (,) (RExc
              (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2
                ([])))))))
              Prelude.Nothing;
             (:) _ _ -> (,) (RExc (undef (VLit (Atom fname))))
              Prelude.Nothing};
           _ ->
            case l0 of {
             ([]) -> (,) (RExc
              (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2
                ([])))))))
              Prelude.Nothing;
             (:) _ _ -> (,) (RExc (undef (VLit (Atom fname))))
              Prelude.Nothing}}};
       _ ->
        case l of {
         ([]) -> (,) (RExc
          (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ([]))))))
          Prelude.Nothing;
         (:) v2 l0 ->
          case l0 of {
           ([]) -> (,) (RExc
            (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2
              ([])))))))
            Prelude.Nothing;
           (:) _ _ -> (,) (RExc (undef (VLit (Atom fname)))) Prelude.Nothing}}}};
   BAtomToList ->
    case params of {
     ([]) -> (,) (RExc (undef (VLit (Atom fname)))) Prelude.Nothing;
     (:) v l ->
      case v of {
       VLit l0 ->
        case l0 of {
         Atom a ->
          case l of {
           ([]) -> (,) (RValSeq ((:) (string_to_vcons a) ([])))
            Prelude.Nothing;
           (:) _ _ -> (,) (RExc (undef (VLit (Atom fname)))) Prelude.Nothing};
         Integer _ ->
          case l of {
           ([]) -> (,) (RExc
            (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v ([]))))))
            Prelude.Nothing;
           (:) _ _ -> (,) (RExc (undef (VLit (Atom fname)))) Prelude.Nothing}};
       VTuple _ ->
        case l of {
         ([]) -> (,) (RExc
          (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v ([]))))))
          Prelude.Nothing;
         (:) _ _ -> (,) (RExc (undef (VLit (Atom fname)))) Prelude.Nothing};
       VMap _ ->
        case l of {
         ([]) -> (,) (RExc
          (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v ([]))))))
          Prelude.Nothing;
         (:) _ _ -> (,) (RExc (undef (VLit (Atom fname)))) Prelude.Nothing};
       _ ->
        case l of {
         ([]) -> (,) (RExc
          (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v ([]))))))
          Prelude.Nothing;
         (:) _ _ -> (,) (RExc (undef (VLit (Atom fname)))) Prelude.Nothing}}};
   BBinaryToAtom ->
    case params of {
     ([]) -> (,) (RExc (undef (VLit (Atom fname)))) Prelude.Nothing;
     (:) v1 l ->
      case v1 of {
       VLit _ ->
        case l of {
         ([]) -> (,) (RExc (undef (VLit (Atom fname)))) Prelude.Nothing;
         (:) v2 l1 ->
          case l1 of {
           ([]) -> (,) (RExc
            (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2
              ([])))))))
            Prelude.Nothing;
           (:) _ _ -> (,) (RExc (undef (VLit (Atom fname)))) Prelude.Nothing}};
       VTuple _ ->
        case l of {
         ([]) -> (,) (RExc (undef (VLit (Atom fname)))) Prelude.Nothing;
         (:) v2 l1 ->
          case l1 of {
           ([]) -> (,) (RExc
            (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2
              ([])))))))
            Prelude.Nothing;
           (:) _ _ -> (,) (RExc (undef (VLit (Atom fname)))) Prelude.Nothing}};
       VMap _ ->
        case l of {
         ([]) -> (,) (RExc (undef (VLit (Atom fname)))) Prelude.Nothing;
         (:) v2 l1 ->
          case l1 of {
           ([]) -> (,) (RExc
            (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2
              ([])))))))
            Prelude.Nothing;
           (:) _ _ -> (,) (RExc (undef (VLit (Atom fname)))) Prelude.Nothing}};
       VBitstring b ->
        case l of {
         ([]) -> (,) (RExc (undef (VLit (Atom fname)))) Prelude.Nothing;
         (:) v2 l0 ->
          case v2 of {
           VLit l1 ->
            case l1 of {
             Atom enc ->
              case l0 of {
               ([]) ->
                case (Prelude.&&) (bvn_aligned b)
                       ((Prelude.||)
                         ((Prelude.||)
                           (((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                             enc "utf8")
                           (((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                             enc "latin1"))
                         (((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                           enc "unicode")) of {
                 Prelude.True ->
                  let {a = string_of_list_ascii (bvn_to_chars b)} in
                  (,) (RValSeq ((:) (VLit (Atom a)) ([]))) (Prelude.Just ((,)
                  AtomCreation ((:) (VLit (Atom a)) ([]))));
                 Prelude.False -> (,) (RExc
                  (badarg (VTuple ((:) (VLit (Atom fname)) ((:) (VBitstring
                    b) ((:) (VLit (Atom enc)) ([])))))))
                  Prelude.Nothing};
               (:) _ _ -> (,) (RExc (undef (VLit (Atom fname))))
                Prelude.Nothing};
             Integer _ ->
              case l0 of {
               ([]) -> (,) (RExc
                (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2
                  ([])))))))
                Prelude.Nothing;
               (:) _ _ -> (,) (RExc (undef (VLit (Atom fname))))
                Prelude.Nothing}};
           VTuple _ ->
            case l0 of {
             ([]) -> (,) (RExc
              (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2
                ([])))))))
              Prelude.Nothing;
             (:) _ _ -> (,) (RExc (undef (VLit (Atom fname))))
              Prelude.Nothing};
           VMap _ ->
            case l0 of {
             ([]) -> (,) (RExc
              (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2
                ([])))))))
              Prelude.Nothing;
             (:) _ _ -> (,) (RExc (undef (VLit (Atom fname))))
              Prelude.Nothing};
           _ ->
            case l0 of {
             ([]) -> (,) (RExc
              (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2
                ([])))))))
              Prelude.Nothing;
             (:) _ _ -> (,) (RExc (undef (VLit (Atom fname))))
              Prelude.Nothing}}};
       _ ->
        case l of {
         ([]) -> (,) (RExc (undef (VLit (Atom fname)))) Prelude.Nothing;
         (:) v2 l0 ->
          case l0 of {
           ([]) -> (,) (RExc
            (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2
              ([])))))))
            Prelude.Nothing;
           (:) _ _ -> (,) (RExc (undef (VLit (Atom fname)))) Prelude.Nothing}}}};
   BListToBinary ->
    case params of {
     ([]) -> (,) (RExc (undef (VLit (Atom fname)))) Prelude.Nothing;
     (:) v l ->
      case v of {
       VLit _ ->
        case l of {
         ([]) ->
          case iolist_bits v of {
           Prelude.Just b -> (,) (RValSeq ((:) (VBitstring b) ([])))
            Prelude.Nothing;
           Prelude.Nothing -> (,) (RExc
            (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v ([]))))))
            Prelude.Nothing};
         (:) _ _ -> (,) (RExc (undef (VLit (Atom fname)))) Prelude.Nothing};
       VTuple _ ->
        case l of {
         ([]) ->
          case iolist_bits v of {
           Prelude.Just b -> (,) (RValSeq ((:) (VBitstring b) ([])))
            Prelude.Nothing;
           Prelude.Nothing -> (,) (RExc
            (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v ([]))))))
            Prelude.Nothing};
         (:) _ _ -> (,) (RExc (undef (VLit (Atom fname)))) Prelude.Nothing};
       VMap _ ->
        case l of {
         ([]) ->
          case iolist_bits v of {
           Prelude.Just b -> (,) (RValSeq ((:) (VBitstring b) ([])))
            Prelude.Nothing;
           Prelude.Nothing -> (,) (RExc
            (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v ([]))))))
            Prelude.Nothing};
         (:) _ _ -> (,) (RExc (undef (VLit (Atom fname)))) Prelude.Nothing};
       VBitstring b ->
        case l of {
         ([]) -> (,) (RExc
          (badarg (VTuple ((:) (VLit (Atom fname)) ((:) (VBitstring b)
            ([]))))))
          Prelude.Nothing;
         (:) _ _ -> (,) (RExc (undef (VLit (Atom fname)))) Prelude.Nothing};
       _ ->
        case l of {
         ([]) ->
          case iolist_bits v of {
           Prelude.Just b -> (,) (RValSeq ((:) (VBitstring b) ([])))
            Prelude.Nothing;
           Prelude.Nothing -> (,) (RExc
            (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v ([]))))))
            Prelude.Nothing};
         (:) _ _ -> (,) (RExc (undef (VLit (Atom fname)))) Prelude.Nothing}}};
   BIolistToBinary ->
    case params of {
     ([]) -> (,) (RExc (undef (VLit (Atom fname)))) Prelude.Nothing;
     (:) v l ->
      case l of {
       ([]) ->
        case iolist_bits v of {
         Prelude.Just b -> (,) (RValSeq ((:) (VBitstring b) ([])))
          Prelude.Nothing;
         Prelude.Nothing -> (,) (RExc
          (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v ([]))))))
          Prelude.Nothing};
       (:) _ _ -> (,) (RExc (undef (VLit (Atom fname)))) Prelude.Nothing}};
   BIolistSize ->
    case params of {
     ([]) -> (,) (RExc (undef (VLit (Atom fname)))) Prelude.Nothing;
     (:) v l ->
      case l of {
       ([]) ->
        case iolist_bits v of {
         Prelude.Just b -> (,) (RValSeq ((:) (VLit (Integer
          (of_N
            (div (bvn_n b) (Npos ((\x -> 2 Prelude.* x)
              ((\x -> 2 Prelude.* x) ((\x -> 2 Prelude.* x) 1))))))))
          ([]))) Prelude.Nothing;
         Prelude.Nothing -> (,) (RExc
          (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v ([]))))))
          Prelude.Nothing};
       (:) _ _ -> (,) (RExc (undef (VLit (Atom fname)))) Prelude.Nothing}};
   _ -> (,) (RExc (undef (VLit (Atom fname)))) Prelude.Nothing}

eval_split_binary :: Prelude.String -> Prelude.String -> (([]) Val) -> Redex
eval_split_binary mname fname params =
  case convert_string_to_code ((,) mname fname) of {
   BSplitBinary ->
    case params of {
     ([]) -> RExc (undef (VLit (Atom fname)));
     (:) v1 l ->
      case v1 of {
       VLit _ ->
        case l of {
         ([]) -> RExc (undef (VLit (Atom fname)));
         (:) v2 l1 ->
          case l1 of {
           ([]) -> RExc
            (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2
              ([]))))));
           (:) _ _ -> RExc (undef (VLit (Atom fname)))}};
       VTuple _ ->
        case l of {
         ([]) -> RExc (undef (VLit (Atom fname)));
         (:) v2 l1 ->
          case l1 of {
           ([]) -> RExc
            (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2
              ([]))))));
           (:) _ _ -> RExc (undef (VLit (Atom fname)))}};
       VMap _ ->
        case l of {
         ([]) -> RExc (undef (VLit (Atom fname)));
         (:) v2 l1 ->
          case l1 of {
           ([]) -> RExc
            (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2
              ([]))))));
           (:) _ _ -> RExc (undef (VLit (Atom fname)))}};
       VBitstring b ->
        case l of {
         ([]) -> RExc (undef (VLit (Atom fname)));
         (:) v2 l0 ->
          case v2 of {
           VLit l1 ->
            case l1 of {
             Atom _ ->
              case l0 of {
               ([]) -> RExc
                (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2
                  ([]))))));
               (:) _ _ -> RExc (undef (VLit (Atom fname)))};
             Integer p ->
              case l0 of {
               ([]) ->
                case (Prelude.&&) ((Prelude.&&) (bvn_aligned b) (leb1 0 p))
                       (leb1
                         ((Prelude.*) p ((\x -> x) ((\x -> 2 Prelude.* x)
                           ((\x -> 2 Prelude.* x) ((\x -> 2 Prelude.* x)
                           1)))))
                         (of_N (bvn_n b))) of {
                 Prelude.True ->
                  let {
                   k = to_N
                         ((Prelude.*) p ((\x -> x) ((\x -> 2 Prelude.* x)
                           ((\x -> 2 Prelude.* x) ((\x -> 2 Prelude.* x)
                           1)))))}
                  in
                  RValSeq ((:) (VTuple ((:) (VBitstring (Bv_to_bvn k
                  (bv_extract (bvn_n b) (sub1 (bvn_n b) k) k (bvn_val b))))
                  ((:) (VBitstring (Bv_to_bvn (sub1 (bvn_n b) k)
                  (bv_extract (bvn_n b) N0 (sub1 (bvn_n b) k) (bvn_val b))))
                  ([])))) ([]));
                 Prelude.False -> RExc
                  (badarg (VTuple ((:) (VLit (Atom fname)) ((:) (VBitstring
                    b) ((:) (VLit (Integer p)) ([]))))))};
               (:) _ _ -> RExc (undef (VLit (Atom fname)))}};
           VTuple _ ->
            case l0 of {
             ([]) -> RExc
              (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2
                ([]))))));
             (:) _ _ -> RExc (undef (VLit (Atom fname)))};
           VMap _ ->
            case l0 of {
             ([]) -> RExc
              (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2
                ([]))))));
             (:) _ _ -> RExc (undef (VLit (Atom fname)))};
           _ ->
            case l0 of {
             ([]) -> RExc
              (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2
                ([]))))));
             (:) _ _ -> RExc (undef (VLit (Atom fname)))}}};
       _ ->
        case l of {
         ([]) -> RExc (undef (VLit (Atom fname)));
         (:) v2 l0 ->
          case l0 of {
           ([]) -> RExc
            (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2
              ([]))))));
           (:) _ _ -> RExc (undef (VLit (Atom fname)))}}}};
   _ -> RExc (undef (VLit (Atom fname)))}

find_key :: Val -> Prelude.Integer -> (([]) Val) -> Prelude.Maybe Val
find_key key n items =
  find (\e ->
    case e of {
     VTuple t ->
      case nth_error t (sub (to_nat2 n) (Prelude.succ 0)) of {
       Prelude.Just k -> val_eqb key k;
       Prelude.Nothing -> Prelude.False};
     _ -> Prelude.False}) items

eval_lists_bifs :: Prelude.String -> Prelude.String -> (([]) Val) -> Redex
eval_lists_bifs mname fname params =
  case convert_string_to_code ((,) mname fname) of {
   BMember ->
    case params of {
     ([]) -> RExc (undef (VLit (Atom fname)));
     (:) x l0 ->
      case l0 of {
       ([]) -> RExc (undef (VLit (Atom fname)));
       (:) l l1 ->
        case l1 of {
         ([]) ->
          case mk_list l of {
           Prelude.Just items ->
            case existsb (val_eqb x) items of {
             Prelude.True -> RValSeq ((:) (VLit (Atom "true")) ([]));
             Prelude.False -> RValSeq ((:) (VLit (Atom "false")) ([]))};
           Prelude.Nothing -> RExc
            (badarg (VTuple ((:) (VLit (Atom fname)) ((:) x ((:) l ([]))))))};
         (:) _ _ -> RExc (undef (VLit (Atom fname)))}}};
   BKeyfind ->
    case params of {
     ([]) -> RExc (undef (VLit (Atom fname)));
     (:) key l0 ->
      case l0 of {
       ([]) -> RExc (undef (VLit (Atom fname)));
       (:) pos l1 ->
        case l1 of {
         ([]) -> RExc (undef (VLit (Atom fname)));
         (:) l l2 ->
          case l2 of {
           ([]) ->
            case pos of {
             VLit l3 ->
              case l3 of {
               Atom _ -> RExc
                (badarg (VTuple ((:) (VLit (Atom fname)) ((:) key ((:) pos
                  ((:) l ([])))))));
               Integer n ->
                case mk_list l of {
                 Prelude.Just items ->
                  case leb1 ((\x -> x) 1) n of {
                   Prelude.True ->
                    case find_key key n items of {
                     Prelude.Just e -> RValSeq ((:) e ([]));
                     Prelude.Nothing -> RValSeq ((:) (VLit (Atom "false"))
                      ([]))};
                   Prelude.False -> RExc
                    (badarg (VTuple ((:) (VLit (Atom fname)) ((:) key ((:)
                      pos ((:) l ([])))))))};
                 Prelude.Nothing -> RExc
                  (badarg (VTuple ((:) (VLit (Atom fname)) ((:) key ((:) pos
                    ((:) l ([])))))))}};
             _ -> RExc
              (badarg (VTuple ((:) (VLit (Atom fname)) ((:) key ((:) pos ((:)
                l ([])))))))};
           (:) _ _ -> RExc (undef (VLit (Atom fname)))}}}};
   BKeymember ->
    case params of {
     ([]) -> RExc (undef (VLit (Atom fname)));
     (:) key l0 ->
      case l0 of {
       ([]) -> RExc (undef (VLit (Atom fname)));
       (:) pos l1 ->
        case l1 of {
         ([]) -> RExc (undef (VLit (Atom fname)));
         (:) l l2 ->
          case l2 of {
           ([]) ->
            case pos of {
             VLit l3 ->
              case l3 of {
               Atom _ -> RExc
                (badarg (VTuple ((:) (VLit (Atom fname)) ((:) key ((:) pos
                  ((:) l ([])))))));
               Integer n ->
                case mk_list l of {
                 Prelude.Just items ->
                  case leb1 ((\x -> x) 1) n of {
                   Prelude.True ->
                    case find_key key n items of {
                     Prelude.Just _ -> RValSeq ((:) (VLit (Atom "true"))
                      ([]));
                     Prelude.Nothing -> RValSeq ((:) (VLit (Atom "false"))
                      ([]))};
                   Prelude.False -> RExc
                    (badarg (VTuple ((:) (VLit (Atom fname)) ((:) key ((:)
                      pos ((:) l ([])))))))};
                 Prelude.Nothing -> RExc
                  (badarg (VTuple ((:) (VLit (Atom fname)) ((:) key ((:) pos
                    ((:) l ([])))))))}};
             _ -> RExc
              (badarg (VTuple ((:) (VLit (Atom fname)) ((:) key ((:) pos ((:)
                l ([])))))))};
           (:) _ _ -> RExc (undef (VLit (Atom fname)))}}}};
   BReverse ->
    case params of {
     ([]) -> RExc (undef (VLit (Atom fname)));
     (:) l l0 ->
      case l0 of {
       ([]) ->
        case mk_list l of {
         Prelude.Just items -> RValSeq ((:) (meta_to_cons (rev0 items)) ([]));
         Prelude.Nothing -> RExc
          (badarg (VTuple ((:) (VLit (Atom fname)) ((:) l ([])))))};
       (:) tail l1 ->
        case l1 of {
         ([]) ->
          case mk_list l of {
           Prelude.Just items -> RValSeq ((:)
            (fold_left (\acc x -> VCons x acc) items tail) ([]));
           Prelude.Nothing -> RExc
            (badarg (VTuple ((:) (VLit (Atom fname)) ((:) l ((:) tail
              ([]))))))};
         (:) _ _ -> RExc (undef (VLit (Atom fname)))}}};
   _ -> RExc (undef (VLit (Atom fname)))}

data FrameIdent =
   IValues
 | ITuple
 | IMap
 | IBin
 | ICall Val Val
 | IPrimOp Prelude.String
 | IApp Val

data Frame =
   FCons1 Exp
 | FCons2 Val
 | FParams FrameIdent (([]) Val) (([]) Exp)
 | FApp1 (([]) Exp)
 | FCallMod Exp (([]) Exp)
 | FCallFun Val (([]) Exp)
 | FCase1 (([]) ((,) ((,) (([]) Pat) Exp) Exp))
 | FCase2 (([]) Val) Exp (([]) ((,) ((,) (([]) Pat) Exp) Exp))
 | FLet Prelude.Integer Exp
 | FSeq Exp
 | FTry Prelude.Integer Exp Prelude.Integer Exp
 | FSeg1 Exp Prelude.Integer BinType BinSign BinEnd
 | FSeg2 Val Prelude.Integer BinType BinSign BinEnd

type FrameStack = ([]) Frame

construct_bitstring :: (([]) Val) -> Prelude.Maybe Bvn
construct_bitstring l =
  case l of {
   ([]) -> Prelude.Just bvn_empty;
   (:) v rest ->
    case v of {
     VBitstring bits ->
      case construct_bitstring rest of {
       Prelude.Just restbits -> Prelude.Just (bvn_app bits restbits);
       Prelude.Nothing -> Prelude.Nothing};
     _ -> Prelude.Nothing}}

isPropagatable :: Frame -> Prelude.Bool
isPropagatable f =
  case f of {
   FTry _ _ _ _ -> Prelude.False;
   _ -> Prelude.True}

max_infinite :: (a1 -> a1 -> a1) -> a1 -> Infinite a1
max_infinite =
  Prelude.foldr

nat_infinite :: Infinite Prelude.Integer
nat_infinite =
  max_infinite (compose Prelude.max (\x -> Prelude.succ x)) 0

set_fresh :: (Elements a1 a2) -> (Fresh a1 (([]) a1)) -> Fresh a1 a2
set_fresh h h0 =
  compose (fresh h0) (elements h)

type MapFold k a m = () -> (k -> a -> Any -> Any) -> Any -> m -> Any

map_fold :: (MapFold a1 a2 a3) -> (a1 -> a2 -> a4 -> a4) -> a4 -> a3 -> a4
map_fold mapFold x x0 x1 =
  unsafeCoerce mapFold __ x x0 x1

map_insert0 :: (PartialAlter a1 a2 a3) -> Insert a1 a2 a3
map_insert0 h i x =
  partial_alter h (\_ -> Prelude.Just x) i

map_delete :: (PartialAlter a1 a2 a3) -> Delete a1 a3
map_delete h =
  partial_alter h (\_ -> Prelude.Nothing)

map_singleton :: (PartialAlter a1 a2 a3) -> (Empty a3) -> SingletonM a1 a2 a3
map_singleton h h0 i x =
  insert (map_insert0 h) i x (empty h0)

list_to_map :: (Insert a1 a2 a3) -> (Empty a3) -> (([]) ((,) a1 a2)) -> a3
list_to_map h h0 =
  Prelude.foldr (\p -> insert h (Prelude.fst p) (Prelude.snd p)) (empty h0)

map_size :: (MapFold a1 a2 a3) -> Size a3
map_size h =
  map_fold h (\_ _ x -> Prelude.succ x) 0

map_to_list :: (MapFold a1 a2 a3) -> a3 -> ([]) ((,) a1 a2)
map_to_list h =
  map_fold h (\i x x0 -> (:) ((,) i x) x0) ([])

map_to_set :: (MapFold a1 a2 a3) -> (Singleton a4 a5) -> (Empty a5) -> (Union
              a5) -> (a1 -> a2 -> a4) -> a3 -> a5
map_to_set h h0 h1 h2 f m =
  list_to_set (unsafeCoerce h0) h1 h2
    (fmap (unsafeCoerce (\_ _ -> list_fmap)) (Prelude.uncurry f)
      (map_to_list h m))

map_union_with :: (Merge a1) -> UnionWith a2 a1
map_union_with h f =
  merge h (union_with option_union_with f)

map_difference_with :: (Merge a1) -> DifferenceWith a2 a1
map_difference_with h f =
  merge h (difference_with option_difference_with f)

map_union :: (Merge a1) -> Union a1
map_union h =
  union_with (map_union_with h) (\x _ -> Prelude.Just x)

map_difference :: (Merge a1) -> Difference a1
map_difference h =
  difference_with (map_difference_with h) (\_ _ -> Prelude.Nothing)

type Mapset' munit =
  munit
  -- singleton inductive, whose constructor was Mapset
  
mapset_car :: (Mapset' a1) -> a1
mapset_car m =
  m

mapset_empty :: (() -> Empty a1) -> Empty (Mapset' a1)
mapset_empty h1 =
  empty (h1 __)

mapset_singleton :: (() -> Empty a2) -> (() -> PartialAlter a1 Any a2) ->
                    Singleton a1 (Mapset' a2)
mapset_singleton h1 h2 x =
  singletonM (map_singleton (unsafeCoerce h2 __) (h1 __)) x ()

mapset_union :: (Merge a1) -> Union (Mapset' a1)
mapset_union h4 x1 x2 =
  union (map_union h4) x1 x2

mapset_difference :: (Merge a1) -> Difference (Mapset' a1)
mapset_difference h4 x1 x2 =
  difference (map_difference h4) x1 x2

mapset_elements :: (() -> MapFold a1 Any a2) -> Elements a1 (Mapset' a2)
mapset_elements h5 x =
  fmap (unsafeCoerce (\_ _ -> list_fmap)) Prelude.fst
    (unsafeCoerce map_to_list (h5 __) x)

mapset_eq_dec :: (RelDecision a1 a1) -> RelDecision (Mapset' a1) (Mapset' a1)
mapset_eq_dec eqDecision1 x1 x2 =
  decide (decide_rel eqDecision1 x1 x2)

mapset_countable :: (RelDecision a1 a1) -> (RelDecision a1 a1) -> (Countable
                    a1) -> Countable (Mapset' a1)
mapset_countable eqDecision1 eqDecision2 h7 =
  inj_countable eqDecision2 h7 (mapset_eq_dec eqDecision1) mapset_car
    (compose (\x -> Prelude.Just x) (\x -> x))

mapset_elem_of_dec :: (() -> Lookup a1 Any a2) -> RelDecision a1 (Mapset' a2)
mapset_elem_of_dec h0 x x0 =
  decide
    (decide_rel (unsafeCoerce option_eq_dec unit_eq_dec)
      (lookup (h0 __) x (mapset_car x0)) (Prelude.Just ()))

mapset_dom :: (FMap a1) -> Dom a1 (Mapset' a1)
mapset_dom h m =
  fmap h (\_ -> ()) m

data Gmap_dep_ne a =
   GNode001 (Gmap_dep_ne a)
 | GNode010 a
 | GNode011 a (Gmap_dep_ne a)
 | GNode100 (Gmap_dep_ne a)
 | GNode101 (Gmap_dep_ne a) (Gmap_dep_ne a)
 | GNode110 (Gmap_dep_ne a) a
 | GNode111 (Gmap_dep_ne a) a (Gmap_dep_ne a)

data Gmap_dep a =
   GEmpty
 | GNodes (Gmap_dep_ne a)

type Gmap k a = Gmap_dep a
  -- singleton inductive, whose constructor was GMap
  
gmap_car :: (RelDecision a1 a1) -> (Countable a1) -> (Gmap a1 a2) -> Gmap_dep
            a2
gmap_car _ _ g =
  g

gmap_dep_ne_eq_dec :: (RelDecision a1 a1) -> RelDecision (Gmap_dep_ne a1)
                      (Gmap_dep_ne a1)
gmap_dep_ne_eq_dec x t1 t2 =
  case t1 of {
   GNode001 r1 ->
    case t2 of {
     GNode001 r2 -> gmap_dep_ne_eq_dec x r1 r2;
     _ -> Prelude.False};
   GNode010 x1 ->
    case t2 of {
     GNode010 x2 -> decide (decide_rel x x1 x2);
     _ -> Prelude.False};
   GNode011 x1 r1 ->
    case t2 of {
     GNode011 x2 r2 ->
      case decide (decide_rel x x1 x2) of {
       Prelude.True -> gmap_dep_ne_eq_dec x r1 r2;
       Prelude.False -> Prelude.False};
     _ -> Prelude.False};
   GNode100 l1 ->
    case t2 of {
     GNode100 l2 -> gmap_dep_ne_eq_dec x l1 l2;
     _ -> Prelude.False};
   GNode101 l1 r1 ->
    case t2 of {
     GNode101 l2 r2 ->
      case gmap_dep_ne_eq_dec x l1 l2 of {
       Prelude.True -> gmap_dep_ne_eq_dec x r1 r2;
       Prelude.False -> Prelude.False};
     _ -> Prelude.False};
   GNode110 l1 x1 ->
    case t2 of {
     GNode110 l2 x2 ->
      case gmap_dep_ne_eq_dec x l1 l2 of {
       Prelude.True -> decide (decide_rel x x1 x2);
       Prelude.False -> Prelude.False};
     _ -> Prelude.False};
   GNode111 l1 x1 r1 ->
    case t2 of {
     GNode111 l2 x2 r2 ->
      case gmap_dep_ne_eq_dec x l1 l2 of {
       Prelude.True ->
        case decide (decide_rel x x1 x2) of {
         Prelude.True -> gmap_dep_ne_eq_dec x r1 r2;
         Prelude.False -> Prelude.False};
       Prelude.False -> Prelude.False};
     _ -> Prelude.False}}

gmap_dep_eq_dec :: (RelDecision a1 a1) -> RelDecision (Gmap_dep a1)
                   (Gmap_dep a1)
gmap_dep_eq_dec x x0 y =
  case x0 of {
   GEmpty -> case y of {
              GEmpty -> Prelude.True;
              GNodes _ -> Prelude.False};
   GNodes g ->
    case y of {
     GEmpty -> Prelude.False;
     GNodes g0 ->
      sumbool_rec (\_ -> Prelude.True) (\_ -> Prelude.False)
        (decide_rel (gmap_dep_ne_eq_dec x) g g0)}}

gmap_eq_dec :: (RelDecision a1 a1) -> (Countable a1) -> (RelDecision 
               a2 a2) -> RelDecision (Gmap a1 a2) (Gmap a1 a2)
gmap_eq_dec _ _ x x0 y =
  sumbool_rec (\_ -> Prelude.True) (\_ -> Prelude.False)
    (decide_rel (gmap_dep_eq_dec x) x0 y)

gNode :: (Gmap_dep a1) -> (Prelude.Maybe ((,) () a1)) -> (Gmap_dep a1) ->
         Gmap_dep a1
gNode ml mx mr =
  case ml of {
   GEmpty ->
    case mx of {
     Prelude.Just p0 ->
      case p0 of {
       (,) _ x ->
        case mr of {
         GEmpty -> GNodes (GNode010 x);
         GNodes r -> GNodes (GNode011 x r)}};
     Prelude.Nothing ->
      case mr of {
       GEmpty -> GEmpty;
       GNodes r -> GNodes (GNode001 r)}};
   GNodes l ->
    case mx of {
     Prelude.Just p0 ->
      case p0 of {
       (,) _ x ->
        case mr of {
         GEmpty -> GNodes (GNode110 l x);
         GNodes r -> GNodes (GNode111 l x r)}};
     Prelude.Nothing ->
      case mr of {
       GEmpty -> GNodes (GNode100 l);
       GNodes r -> GNodes (GNode101 l r)}}}

gmap_dep_ne_case :: (Gmap_dep_ne a1) -> ((Gmap_dep a1) -> (Prelude.Maybe
                    ((,) () a1)) -> (Gmap_dep a1) -> a2) -> a2
gmap_dep_ne_case t f =
  case t of {
   GNode001 r -> f GEmpty Prelude.Nothing (GNodes r);
   GNode010 x -> f GEmpty (Prelude.Just ((,) __ x)) GEmpty;
   GNode011 x r -> f GEmpty (Prelude.Just ((,) __ x)) (GNodes r);
   GNode100 l -> f (GNodes l) Prelude.Nothing GEmpty;
   GNode101 l r -> f (GNodes l) Prelude.Nothing (GNodes r);
   GNode110 l x -> f (GNodes l) (Prelude.Just ((,) __ x)) GEmpty;
   GNode111 l x r -> f (GNodes l) (Prelude.Just ((,) __ x)) (GNodes r)}

gmap_dep_ne_lookup :: Prelude.Integer -> (Gmap_dep_ne a1) -> Prelude.Maybe a1
gmap_dep_ne_lookup i t =
  case t of {
   GNode001 r ->
    (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
      (\i0 -> gmap_dep_ne_lookup i0 r)
      (\_ -> Prelude.Nothing)
      (\_ -> Prelude.Nothing)
      i;
   GNode010 x ->
    (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
      (\_ -> Prelude.Nothing)
      (\_ -> Prelude.Nothing)
      (\_ -> Prelude.Just x)
      i;
   GNode011 x r ->
    (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
      (\i0 -> gmap_dep_ne_lookup i0 r)
      (\_ -> Prelude.Nothing)
      (\_ -> Prelude.Just x)
      i;
   GNode100 l ->
    (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
      (\_ -> Prelude.Nothing)
      (\i0 -> gmap_dep_ne_lookup i0 l)
      (\_ -> Prelude.Nothing)
      i;
   GNode101 l r ->
    (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
      (\i0 -> gmap_dep_ne_lookup i0 r)
      (\i0 -> gmap_dep_ne_lookup i0 l)
      (\_ -> Prelude.Nothing)
      i;
   GNode110 l x ->
    (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
      (\_ -> Prelude.Nothing)
      (\i0 -> gmap_dep_ne_lookup i0 l)
      (\_ -> Prelude.Just x)
      i;
   GNode111 l x r ->
    (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
      (\i0 -> gmap_dep_ne_lookup i0 r)
      (\i0 -> gmap_dep_ne_lookup i0 l)
      (\_ -> Prelude.Just x)
      i}

gmap_dep_lookup :: Prelude.Integer -> (Gmap_dep a1) -> Prelude.Maybe a1
gmap_dep_lookup i mt =
  case mt of {
   GEmpty -> Prelude.Nothing;
   GNodes t -> gmap_dep_ne_lookup i t}

gmap_lookup :: (RelDecision a1 a1) -> (Countable a1) -> Lookup a1 a2
               (Gmap a1 a2)
gmap_lookup eqDecision0 h k mt =
  gmap_dep_lookup (encode eqDecision0 h k) (gmap_car eqDecision0 h mt)

gmap_empty :: (RelDecision a1 a1) -> (Countable a1) -> Empty (Gmap a1 a2)
gmap_empty _ _ =
  GEmpty

gmap_dep_ne_singleton :: Prelude.Integer -> a1 -> Gmap_dep_ne a1
gmap_dep_ne_singleton i x =
  (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
    (\i0 -> GNode001 (gmap_dep_ne_singleton i0 x))
    (\i0 -> GNode100 (gmap_dep_ne_singleton i0 x))
    (\_ -> GNode010 x)
    i

gmap_partial_alter_aux :: (Prelude.Integer -> () -> (Gmap_dep_ne a1) ->
                          Gmap_dep a1) -> ((Prelude.Maybe a1) ->
                          Prelude.Maybe a1) -> Prelude.Integer -> (Gmap_dep
                          a1) -> Gmap_dep a1
gmap_partial_alter_aux go f i mt =
  case mt of {
   GEmpty ->
    case f Prelude.Nothing of {
     Prelude.Just x -> GNodes (gmap_dep_ne_singleton i x);
     Prelude.Nothing -> GEmpty};
   GNodes t -> go i __ t}

gmap_dep_ne_partial_alter :: ((Prelude.Maybe a1) -> Prelude.Maybe a1) ->
                             Prelude.Integer -> (Gmap_dep_ne a1) -> Gmap_dep
                             a1
gmap_dep_ne_partial_alter f i x =
  case x of {
   GNode001 r ->
    (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
      (\i0 ->
      case gmap_dep_ne_partial_alter f i0 r of {
       GEmpty -> GEmpty;
       GNodes r0 -> GNodes (GNode001 r0)})
      (\i0 ->
      case f Prelude.Nothing of {
       Prelude.Just x0 ->
        let {l = gmap_dep_ne_singleton i0 x0} in GNodes (GNode101 l r);
       Prelude.Nothing -> GNodes (GNode001 r)})
      (\_ ->
      case f Prelude.Nothing of {
       Prelude.Just a ->
        let {p0 = (,) __ a} in
        case p0 of {
         (,) _ x0 -> GNodes (GNode011 x0 r)};
       Prelude.Nothing -> GNodes (GNode001 r)})
      i;
   GNode010 x0 ->
    (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
      (\i0 ->
      case f Prelude.Nothing of {
       Prelude.Just x1 ->
        let {r = gmap_dep_ne_singleton i0 x1} in GNodes (GNode011 x0 r);
       Prelude.Nothing -> GNodes (GNode010 x0)})
      (\i0 ->
      case f Prelude.Nothing of {
       Prelude.Just x1 ->
        let {l = gmap_dep_ne_singleton i0 x1} in GNodes (GNode110 l x0);
       Prelude.Nothing -> GNodes (GNode010 x0)})
      (\_ ->
      case f (Prelude.Just x0) of {
       Prelude.Just a ->
        let {p0 = (,) __ a} in case p0 of {
                                (,) _ x1 -> GNodes (GNode010 x1)};
       Prelude.Nothing -> GEmpty})
      i;
   GNode011 x0 r ->
    (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
      (\i0 ->
      case gmap_dep_ne_partial_alter f i0 r of {
       GEmpty -> GNodes (GNode010 x0);
       GNodes r0 -> GNodes (GNode011 x0 r0)})
      (\i0 ->
      case f Prelude.Nothing of {
       Prelude.Just x1 ->
        let {l = gmap_dep_ne_singleton i0 x1} in GNodes (GNode111 l x0 r);
       Prelude.Nothing -> GNodes (GNode011 x0 r)})
      (\_ ->
      case f (Prelude.Just x0) of {
       Prelude.Just a ->
        let {p0 = (,) __ a} in
        case p0 of {
         (,) _ x1 -> GNodes (GNode011 x1 r)};
       Prelude.Nothing -> GNodes (GNode001 r)})
      i;
   GNode100 l ->
    (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
      (\i0 ->
      case f Prelude.Nothing of {
       Prelude.Just x0 ->
        let {r = gmap_dep_ne_singleton i0 x0} in GNodes (GNode101 l r);
       Prelude.Nothing -> GNodes (GNode100 l)})
      (\i0 ->
      case gmap_dep_ne_partial_alter f i0 l of {
       GEmpty -> GEmpty;
       GNodes l0 -> GNodes (GNode100 l0)})
      (\_ ->
      case f Prelude.Nothing of {
       Prelude.Just a ->
        let {p0 = (,) __ a} in
        case p0 of {
         (,) _ x0 -> GNodes (GNode110 l x0)};
       Prelude.Nothing -> GNodes (GNode100 l)})
      i;
   GNode101 l r ->
    (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
      (\i0 ->
      case gmap_dep_ne_partial_alter f i0 r of {
       GEmpty -> GNodes (GNode100 l);
       GNodes r0 -> GNodes (GNode101 l r0)})
      (\i0 ->
      case gmap_dep_ne_partial_alter f i0 l of {
       GEmpty -> GNodes (GNode001 r);
       GNodes l0 -> GNodes (GNode101 l0 r)})
      (\_ ->
      case f Prelude.Nothing of {
       Prelude.Just a ->
        let {p0 = (,) __ a} in
        case p0 of {
         (,) _ x0 -> GNodes (GNode111 l x0 r)};
       Prelude.Nothing -> GNodes (GNode101 l r)})
      i;
   GNode110 l x0 ->
    (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
      (\i0 ->
      case f Prelude.Nothing of {
       Prelude.Just x1 ->
        let {r = gmap_dep_ne_singleton i0 x1} in GNodes (GNode111 l x0 r);
       Prelude.Nothing -> GNodes (GNode110 l x0)})
      (\i0 ->
      case gmap_dep_ne_partial_alter f i0 l of {
       GEmpty -> GNodes (GNode010 x0);
       GNodes l0 -> GNodes (GNode110 l0 x0)})
      (\_ ->
      case f (Prelude.Just x0) of {
       Prelude.Just a ->
        let {p0 = (,) __ a} in
        case p0 of {
         (,) _ x1 -> GNodes (GNode110 l x1)};
       Prelude.Nothing -> GNodes (GNode100 l)})
      i;
   GNode111 l x0 r ->
    (\fI fO fH n -> if n Prelude.== 1 then fH () else
                   if Prelude.odd n
                   then fI (n `Prelude.div` 2)
                   else fO (n `Prelude.div` 2))
      (\i0 ->
      case gmap_dep_ne_partial_alter f i0 r of {
       GEmpty -> GNodes (GNode110 l x0);
       GNodes r0 -> GNodes (GNode111 l x0 r0)})
      (\i0 ->
      case gmap_dep_ne_partial_alter f i0 l of {
       GEmpty -> GNodes (GNode011 x0 r);
       GNodes l0 -> GNodes (GNode111 l0 x0 r)})
      (\_ ->
      case f (Prelude.Just x0) of {
       Prelude.Just a ->
        let {p0 = (,) __ a} in
        case p0 of {
         (,) _ x1 -> GNodes (GNode111 l x1 r)};
       Prelude.Nothing -> GNodes (GNode101 l r)})
      i}

gmap_dep_partial_alter :: ((Prelude.Maybe a1) -> Prelude.Maybe a1) ->
                          Prelude.Integer -> (Gmap_dep a1) -> Gmap_dep 
                          a1
gmap_dep_partial_alter f i x =
  gmap_partial_alter_aux (\x0 _ -> gmap_dep_ne_partial_alter f x0) f i x

gmap_partial_alter :: (RelDecision a1 a1) -> (Countable a1) -> PartialAlter
                      a1 a2 (Gmap a1 a2)
gmap_partial_alter eqDecision0 h f k pat =
  gmap_dep_partial_alter f (encode eqDecision0 h k) pat

gmap_dep_ne_fmap :: (a1 -> a2) -> (Gmap_dep_ne a1) -> Gmap_dep_ne a2
gmap_dep_ne_fmap f x =
  case x of {
   GNode001 r -> GNode001 (gmap_dep_ne_fmap f r);
   GNode010 x0 -> GNode010 (f x0);
   GNode011 x0 r -> GNode011 (f x0) (gmap_dep_ne_fmap f r);
   GNode100 l -> GNode100 (gmap_dep_ne_fmap f l);
   GNode101 l r -> GNode101 (gmap_dep_ne_fmap f l) (gmap_dep_ne_fmap f r);
   GNode110 l x0 -> GNode110 (gmap_dep_ne_fmap f l) (f x0);
   GNode111 l x0 r -> GNode111 (gmap_dep_ne_fmap f l) (f x0)
    (gmap_dep_ne_fmap f r)}

gmap_dep_fmap :: (a1 -> a2) -> (Gmap_dep a1) -> Gmap_dep a2
gmap_dep_fmap f mt =
  case mt of {
   GEmpty -> GEmpty;
   GNodes t -> GNodes (gmap_dep_ne_fmap f t)}

gmap_fmap :: (RelDecision a1 a1) -> (Countable a1) -> (Any -> Any) -> (Gmap
             a1 Any) -> Gmap a1 Any
gmap_fmap _ _ =
  gmap_dep_fmap

gmap_dep_omap_aux :: ((Gmap_dep_ne a1) -> Gmap_dep a2) -> (Gmap_dep a1) ->
                     Gmap_dep a2
gmap_dep_omap_aux go tm =
  case tm of {
   GEmpty -> GEmpty;
   GNodes t' -> go t'}

gmap_dep_ne_omap :: (a1 -> Prelude.Maybe a2) -> (Gmap_dep_ne a1) -> Gmap_dep
                    a2
gmap_dep_ne_omap f x =
  gmap_dep_ne_case x (\ml mx mr ->
    gNode (gmap_dep_omap_aux (\x0 -> gmap_dep_ne_omap f x0) ml)
      (mbind (unsafeCoerce (\_ _ -> option_bind)) (\pat ->
        case pat of {
         (,) _ x0 ->
          fmap (unsafeCoerce (\_ _ -> option_fmap)) (\x1 -> (,) __ x1)
            (unsafeCoerce f x0)})
        (unsafeCoerce mx))
      (gmap_dep_omap_aux (\x0 -> gmap_dep_ne_omap f x0) mr))

gmap_merge_aux :: ((Gmap_dep_ne a1) -> (Gmap_dep_ne a2) -> Gmap_dep a3) ->
                  ((Prelude.Maybe a1) -> (Prelude.Maybe a2) -> Prelude.Maybe
                  a3) -> (Gmap_dep a1) -> (Gmap_dep a2) -> Gmap_dep a3
gmap_merge_aux go f mt1 mt2 =
  case mt1 of {
   GEmpty ->
    case mt2 of {
     GEmpty -> GEmpty;
     GNodes t2' ->
      gmap_dep_ne_omap (\x -> f Prelude.Nothing (Prelude.Just x)) t2'};
   GNodes t1' ->
    case mt2 of {
     GEmpty ->
      gmap_dep_ne_omap (\x -> f (Prelude.Just x) Prelude.Nothing) t1';
     GNodes t2' -> go t1' t2'}}

diag_None' :: ((Prelude.Maybe a1) -> (Prelude.Maybe a2) -> Prelude.Maybe 
              a3) -> (Prelude.Maybe ((,) () a1)) -> (Prelude.Maybe
              ((,) () a2)) -> Prelude.Maybe ((,) () a3)
diag_None' f mx my =
  case mx of {
   Prelude.Just p0 ->
    case p0 of {
     (,) _ x ->
      case my of {
       Prelude.Just p1 ->
        case p1 of {
         (,) _ y ->
          fmap (unsafeCoerce (\_ _ -> option_fmap)) (\x0 -> (,) __ x0)
            (unsafeCoerce f (Prelude.Just x) (Prelude.Just y))};
       Prelude.Nothing ->
        fmap (unsafeCoerce (\_ _ -> option_fmap)) (\x0 -> (,) __ x0)
          (unsafeCoerce f (Prelude.Just x) Prelude.Nothing)}};
   Prelude.Nothing ->
    case my of {
     Prelude.Just p0 ->
      case p0 of {
       (,) _ y ->
        fmap (unsafeCoerce (\_ _ -> option_fmap)) (\x -> (,) __ x)
          (unsafeCoerce f Prelude.Nothing (Prelude.Just y))};
     Prelude.Nothing -> Prelude.Nothing}}

gmap_dep_ne_merge :: ((Prelude.Maybe a1) -> (Prelude.Maybe a2) ->
                     Prelude.Maybe a3) -> (Gmap_dep_ne a1) -> (Gmap_dep_ne
                     a2) -> Gmap_dep a3
gmap_dep_ne_merge f x x0 =
  gmap_dep_ne_case x (\ml1 mx1 mr1 ->
    gmap_dep_ne_case x0 (\ml2 mx2 mr2 ->
      gNode (gmap_merge_aux (\x1 x2 -> gmap_dep_ne_merge f x1 x2) f ml1 ml2)
        (diag_None' f mx1 mx2)
        (gmap_merge_aux (\x1 x2 -> gmap_dep_ne_merge f x1 x2) f mr1 mr2)))

gmap_dep_merge :: ((Prelude.Maybe a1) -> (Prelude.Maybe a2) -> Prelude.Maybe
                  a3) -> (Gmap_dep a1) -> (Gmap_dep a2) -> Gmap_dep a3
gmap_dep_merge f =
  gmap_merge_aux (gmap_dep_ne_merge f) f

gmap_merge :: (RelDecision a1 a1) -> (Countable a1) -> ((Prelude.Maybe 
              Any) -> (Prelude.Maybe Any) -> Prelude.Maybe Any) -> (Gmap 
              a1 Any) -> (Gmap a1 Any) -> Gmap a1 Any
gmap_merge _ _ =
  gmap_dep_merge

gmap_fold_aux :: (Prelude.Integer -> a2 -> (Gmap_dep_ne a1) -> a2) ->
                 Prelude.Integer -> a2 -> (Gmap_dep a1) -> a2
gmap_fold_aux go i y mt =
  case mt of {
   GEmpty -> y;
   GNodes t -> go i y t}

gmap_dep_ne_fold :: (Prelude.Integer -> a1 -> a2 -> a2) -> Prelude.Integer ->
                    a2 -> (Gmap_dep_ne a1) -> a2
gmap_dep_ne_fold f x x0 x1 =
  gmap_dep_ne_case x1 (\ml mx mr ->
    gmap_fold_aux (\x2 x3 x4 -> gmap_dep_ne_fold f x2 x3 x4)
      ((\x -> 2 Prelude.* x Prelude.+ 1) x)
      (gmap_fold_aux (\x2 x3 x4 -> gmap_dep_ne_fold f x2 x3 x4)
        ((\x -> 2 Prelude.* x) x)
        (case mx of {
          Prelude.Just p0 -> case p0 of {
                              (,) _ x2 -> f (reverse x) x2 x0};
          Prelude.Nothing -> x0})
        ml)
      mr)

gmap_dep_fold :: (Prelude.Integer -> a1 -> a2 -> a2) -> Prelude.Integer -> a2
                 -> (Gmap_dep a1) -> a2
gmap_dep_fold f =
  gmap_fold_aux (gmap_dep_ne_fold f)

gmap_fold :: (RelDecision a1 a1) -> (Countable a1) -> (a1 -> a2 -> Any ->
             Any) -> Any -> (Gmap a1 a2) -> Any
gmap_fold eqDecision0 h f y pat =
  gmap_dep_fold (\i x ->
    case decode eqDecision0 h i of {
     Prelude.Just k -> f k x;
     Prelude.Nothing -> id}) 1 y pat

gmap_countable :: (RelDecision a1 a1) -> (Countable a1) -> (RelDecision 
                  a2 a2) -> (Countable a2) -> Countable (Gmap a1 a2)
gmap_countable eqDecision0 h eqDecision1 h0 =
  Build_Countable (\m ->
    encode (list_eq_dec0 (prod_eq_dec eqDecision0 eqDecision1))
      (list_countable (prod_eq_dec eqDecision0 eqDecision1)
        (prod_countable eqDecision0 h eqDecision1 h0))
      (map_to_list (\_ -> gmap_fold eqDecision0 h) m))
    (\p ->
    fmap (unsafeCoerce (\_ _ -> option_fmap))
      (list_to_map (map_insert0 (gmap_partial_alter eqDecision0 h))
        (gmap_empty eqDecision0 h))
      (decode
        (unsafeCoerce list_eq_dec0 (prod_eq_dec eqDecision0 eqDecision1))
        (unsafeCoerce list_countable (prod_eq_dec eqDecision0 eqDecision1)
          (prod_countable eqDecision0 h eqDecision1 h0))
        p))

type Gset k = Mapset' (Gmap k ())

gset_empty :: (RelDecision a1 a1) -> (Countable a1) -> Empty (Gset a1)
gset_empty eqDecision0 h =
  mapset_empty (\_ -> gmap_empty eqDecision0 h)

gset_singleton :: (RelDecision a1 a1) -> (Countable a1) -> Singleton 
                  a1 (Gset a1)
gset_singleton eqDecision0 h =
  mapset_singleton (\_ -> gmap_empty eqDecision0 h)
    (unsafeCoerce (\_ -> gmap_partial_alter eqDecision0 h))

gset_union :: (RelDecision a1 a1) -> (Countable a1) -> Union (Gset a1)
gset_union eqDecision0 h =
  mapset_union (unsafeCoerce (\_ _ _ -> gmap_merge eqDecision0 h))

gset_difference :: (RelDecision a1 a1) -> (Countable a1) -> Difference
                   (Gset a1)
gset_difference eqDecision0 h =
  mapset_difference (unsafeCoerce (\_ _ _ -> gmap_merge eqDecision0 h))

gset_elements :: (RelDecision a1 a1) -> (Countable a1) -> Elements a1
                 (Gset a1)
gset_elements eqDecision0 h =
  mapset_elements (unsafeCoerce (\_ _ -> gmap_fold eqDecision0 h))

gset_eq_dec :: (RelDecision a1 a1) -> (Countable a1) -> RelDecision (Gset a1)
               (Gset a1)
gset_eq_dec eqDecision0 h =
  mapset_eq_dec (gmap_eq_dec eqDecision0 h unit_eq_dec)

gset_countable :: (RelDecision a1 a1) -> (Countable a1) -> Countable
                  (Gset a1)
gset_countable eqDecision0 h =
  mapset_countable (gmap_eq_dec eqDecision0 h unit_eq_dec)
    (gmap_eq_dec eqDecision0 h unit_eq_dec)
    (gmap_countable eqDecision0 h unit_eq_dec unit_countable)

gset_elem_of_dec :: (RelDecision a1 a1) -> (Countable a1) -> RelDecision 
                    a1 (Gset a1)
gset_elem_of_dec eqDecision0 h =
  mapset_elem_of_dec (unsafeCoerce (\_ -> gmap_lookup eqDecision0 h))

gset_dom :: (RelDecision a1 a1) -> (Countable a1) -> Dom (Gmap a1 a2)
            (Gset a1)
gset_dom eqDecision0 h m =
  mapset_dom (unsafeCoerce (\_ _ -> gmap_fmap eqDecision0 h))
    (unsafeCoerce m)

gset_to_gmap :: (RelDecision a1 a1) -> (Countable a1) -> a2 -> (Gset 
                a1) -> Gmap a1 a2
gset_to_gmap eqDecision0 h x x0 =
  fmap (unsafeCoerce (\_ _ -> gmap_fmap eqDecision0 h)) (\_ -> x)
    (mapset_car (unsafeCoerce x0))

union_set :: (Union a2) -> (Elements a2 a1) -> (Empty a2) -> a1 -> a2
union_set h h0 h1 s =
  union_list h1 h (elements h0 s)

gsetPID_elem_of :: Elements (Gset PID) (Gset (Gset PID))
gsetPID_elem_of =
  elements
    (gset_elements (gset_eq_dec eq_dec1 nat_countable)
      (gset_countable eq_dec1 nat_countable))

type Mailbox = (,) (([]) Val) (([]) Val)

emptyBox :: Mailbox
emptyBox =
  (,) ([]) ([])

type ProcessFlag = Prelude.Bool

type LiveProcess =
  (,) ((,) ((,) ((,) FrameStack Redex) Mailbox) (Gset PID)) ProcessFlag

type DeadProcess = Gmap PID Val

type Process = Prelude.Either LiveProcess DeadProcess

data Signal =
   SMessage Val
 | SExit Val Prelude.Bool
 | SLink
 | SUnlink

data Action =
   ASend PID PID Signal
 | AArrive PID PID Signal
 | ASelf PID
 | ASpawn PID Val Val Prelude.Bool
 | Coq__UU03c4_
 | Coq__UU03b5_

removeMessage :: Mailbox -> Prelude.Maybe Mailbox
removeMessage m =
  case m of {
   (,) m1 l ->
    case l of {
     ([]) -> Prelude.Nothing;
     (:) _ m2 -> Prelude.Just ((,) ([]) ((Prelude.++) m1 m2))}}

peekMessage :: Mailbox -> Prelude.Maybe Val
peekMessage m =
  case m of {
   (,) _ l ->
    case l of {
     ([]) -> Prelude.Nothing;
     (:) msg _ -> Prelude.Just msg}}

recvNext :: Mailbox -> Prelude.Maybe Mailbox
recvNext m =
  case m of {
   (,) m1 l ->
    case l of {
     ([]) -> Prelude.Nothing;
     (:) msg m2 -> Prelude.Just ((,) ((Prelude.++) m1 ((:) msg ([]))) m2)}}

mailboxPush :: Mailbox -> Val -> Mailbox
mailboxPush m msg =
  (,) (Prelude.fst m) ((Prelude.++) (Prelude.snd m) ((:) msg ([])))

lit_from_bool :: Prelude.Bool -> Val
lit_from_bool b =
  case b of {
   Prelude.True -> VLit (Atom "true");
   Prelude.False -> VLit (Atom "false")}

bool_from_lit :: Val -> Prelude.Maybe Prelude.Bool
bool_from_lit e =
  case e of {
   VLit l ->
    case l of {
     Atom x ->
      case ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
             x "true" of {
       Prelude.True -> Prelude.Just Prelude.True;
       Prelude.False ->
        case ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
               x "false" of {
         Prelude.True -> Prelude.Just Prelude.False;
         Prelude.False -> Prelude.Nothing}};
     Integer _ -> Prelude.Nothing};
   _ -> Prelude.Nothing}

make_exit_signal :: Exception -> Val
make_exit_signal exc =
  case exc of {
   (,) p details ->
    case p of {
     (,) e reason ->
      case e of {
       Error -> VTuple ((:) reason ((:) details ([])));
       Throw -> VTuple ((:) (VTuple ((:) (VLit (Atom "nocatch")) ((:) reason
        ([])))) ((:) details ([])));
       Exit -> reason}}}

type Ether = Gmap ((,) PID PID) (([]) Signal)

type ProcessPool = Gmap PID Process

type Node = (,) Ether ProcessPool

dead_lookup :: PID -> (Gmap PID Val) -> Prelude.Maybe Val
dead_lookup pid links =
  lookup (gmap_lookup eq_dec1 nat_countable) pid links

dead_delete :: PID -> (Gmap PID Val) -> Gmap PID Val
dead_delete pid links =
  delete (map_delete (gmap_partial_alter eq_dec1 nat_countable)) pid links

dead_domain :: (Gmap PID Val) -> Gset PID
dead_domain links =
  dom (gset_dom eq_dec1 nat_countable) links

dead_size :: (Gmap PID Val) -> Prelude.Integer
dead_size links =
  map_size (\_ -> gmap_fold eq_dec1 nat_countable) links

pids_set_to_map :: Val -> (Gset PID) -> Gmap PID Val
pids_set_to_map reason links =
  gset_to_gmap eq_dec1 nat_countable reason links

pids_insert :: PID -> (Gset PID) -> Gset PID
pids_insert new links =
  union (gset_union eq_dec1 nat_countable) links
    (singleton (gset_singleton eq_dec1 nat_countable) new)

pids_delete :: PID -> (Gset PID) -> Gset PID
pids_delete to_del links =
  difference (gset_difference eq_dec1 nat_countable) links
    (singleton (gset_singleton eq_dec1 nat_countable) to_del)

pids_empty :: Gset PID
pids_empty =
  empty (gset_empty eq_dec1 nat_countable)

pids_member :: PID -> (Gset PID) -> Prelude.Bool
pids_member pid pids =
  case gset_elem_of_dec eq_dec1 nat_countable pid pids of {
   Prelude.True -> Prelude.True;
   Prelude.False -> Prelude.False}

pids_union :: (Gset PID) -> (Gset PID) -> Gset PID
pids_union pids1 pids2 =
  union (gset_union eq_dec1 nat_countable) pids1 pids2

pids_singleton :: PID -> Gset PID
pids_singleton pid =
  singleton (gset_singleton eq_dec1 nat_countable) pid

pids_toList :: (Gset PID) -> ([]) PID
pids_toList pids =
  elements (gset_elements eq_dec1 nat_countable) pids

pids_fresh :: (Gset PID) -> PID
pids_fresh pids =
  fresh
    (set_fresh (gset_elements eq_dec1 nat_countable)
      (infinite_fresh nat_infinite))
    pids

pids_map_set_union :: (PID -> Val -> Gset PID) -> (Gmap PID Val) -> Gset PID
pids_map_set_union f m =
  union_set (gset_union eq_dec1 nat_countable) gsetPID_elem_of
    (gset_empty eq_dec1 nat_countable)
    (map_to_set (\_ -> gmap_fold eq_dec1 nat_countable)
      (gset_singleton (gset_eq_dec eq_dec1 nat_countable)
        (gset_countable eq_dec1 nat_countable))
      (gset_empty (gset_eq_dec eq_dec1 nat_countable)
        (gset_countable eq_dec1 nat_countable))
      (gset_union (gset_eq_dec eq_dec1 nat_countable)
        (gset_countable eq_dec1 nat_countable))
      f m)

pool_singleton :: PID -> Process -> ProcessPool
pool_singleton pid proc0 =
  singletonM
    (map_singleton (gmap_partial_alter eq_dec1 nat_countable)
      (gmap_empty eq_dec1 nat_countable))
    pid proc0

pool_lookup :: PID -> ProcessPool -> Prelude.Maybe Process
pool_lookup pid prs =
  lookup (gmap_lookup eq_dec1 nat_countable) pid prs

pool_insert :: PID -> Process -> ProcessPool -> ProcessPool
pool_insert pid proc0 pool =
  insert (map_insert0 (gmap_partial_alter eq_dec1 nat_countable)) pid proc0
    pool

pool_toList :: ProcessPool -> ([]) ((,) PID Process)
pool_toList pool =
  map_to_list (\_ -> gmap_fold eq_dec1 nat_countable) pool

pool_domain :: (Gmap PID Process) -> Gset PID
pool_domain prs =
  dom (gset_dom eq_dec1 nat_countable) prs

ether_empty :: Ether
ether_empty =
  empty
    (gmap_empty (prod_eq_dec eq_dec1 eq_dec1)
      (prod_countable eq_dec1 nat_countable eq_dec1 nat_countable))

ether_lookup :: ((,) PID PID) -> Ether -> Prelude.Maybe (([]) Signal)
ether_lookup pids eth =
  lookup
    (gmap_lookup (prod_eq_dec eq_dec1 eq_dec1)
      (prod_countable eq_dec1 nat_countable eq_dec1 nat_countable))
    pids eth

ether_insert :: ((,) PID PID) -> (([]) Signal) -> Ether -> Ether
ether_insert pids sigs eth =
  insert
    (map_insert0
      (gmap_partial_alter (prod_eq_dec eq_dec1 eq_dec1)
        (prod_countable eq_dec1 nat_countable eq_dec1 nat_countable)))
    pids sigs eth

ether_toList :: Ether -> ([]) ((,) ((,) PID PID) (([]) Signal))
ether_toList eth =
  map_to_list (\_ ->
    gmap_fold (prod_eq_dec eq_dec1 eq_dec1)
      (prod_countable eq_dec1 nat_countable eq_dec1 nat_countable))
    eth

ether_domain_toList :: Ether -> ([]) ((,) PID PID)
ether_domain_toList eth =
  elements
    (gset_elements (prod_eq_dec eq_dec1 eq_dec1)
      (prod_countable eq_dec1 nat_countable eq_dec1 nat_countable))
    (dom
      (gset_dom (prod_eq_dec eq_dec1 eq_dec1)
        (prod_countable eq_dec1 nat_countable eq_dec1 nat_countable))
      eth)

etherAdd_Interp :: PID -> PID -> Signal -> Ether -> Ether
etherAdd_Interp source dest m n =
  case ether_lookup ((,) source dest) n of {
   Prelude.Just l ->
    ether_insert ((,) source dest) ((Prelude.++) l ((:) m ([]))) n;
   Prelude.Nothing -> ether_insert ((,) source dest) ((:) m ([])) n}

etherPop_Interp :: PID -> PID -> Ether -> Prelude.Maybe ((,) Signal Ether)
etherPop_Interp source dest n =
  case ether_lookup ((,) source dest) n of {
   Prelude.Just l ->
    case l of {
     ([]) -> Prelude.Nothing;
     (:) x xs -> Prelude.Just ((,) x (ether_insert ((,) source dest) xs n))};
   Prelude.Nothing -> Prelude.Nothing}

flat_union_Interp :: (a1 -> Gset PID) -> (([]) a1) -> Gset PID
flat_union_Interp f l =
  Prelude.foldr (\x acc -> pids_union (f x) acc) pids_empty l

usedPIDsExp_Interp :: Exp -> Gset PID
usedPIDsExp_Interp e =
  case e of {
   VVal e0 -> usedPIDsVal_Interp e0;
   EExp e0 -> usedPIDsNVal_Interp e0}

usedPIDsVal_Interp :: Val -> Gset PID
usedPIDsVal_Interp v =
  case v of {
   VPid p -> pids_singleton p;
   VCons hd tl -> pids_union (usedPIDsVal_Interp hd) (usedPIDsVal_Interp tl);
   VTuple l -> flat_union_Interp usedPIDsVal_Interp l;
   VMap l ->
    flat_union_Interp (\x ->
      pids_union (usedPIDsVal_Interp (Prelude.fst x))
        (usedPIDsVal_Interp (Prelude.snd x)))
      l;
   VClos ext _ _ e ->
    pids_union (usedPIDsExp_Interp e)
      (flat_union_Interp (\x -> usedPIDsExp_Interp (Prelude.snd x)) ext);
   _ -> pids_empty}

usedPIDsNVal_Interp :: NonVal -> Gset PID
usedPIDsNVal_Interp n =
  case n of {
   EFun _ e -> usedPIDsExp_Interp e;
   EValues el -> flat_union_Interp usedPIDsExp_Interp el;
   ECons hd tl -> pids_union (usedPIDsExp_Interp hd) (usedPIDsExp_Interp tl);
   ETuple l -> flat_union_Interp usedPIDsExp_Interp l;
   EMap l ->
    flat_union_Interp (\x ->
      pids_union (usedPIDsExp_Interp (Prelude.fst x))
        (usedPIDsExp_Interp (Prelude.snd x)))
      l;
   ECall m f l ->
    pids_union (usedPIDsExp_Interp m)
      (pids_union (usedPIDsExp_Interp f)
        (flat_union_Interp usedPIDsExp_Interp l));
   EPrimOp _ l -> flat_union_Interp usedPIDsExp_Interp l;
   EApp exp l ->
    pids_union (usedPIDsExp_Interp exp)
      (flat_union_Interp usedPIDsExp_Interp l);
   ECase e l ->
    pids_union (usedPIDsExp_Interp e)
      (flat_union_Interp (\x ->
        pids_union
          (pids_union
            (flat_union_Interp usedPIDsPat_Interp
              (Prelude.fst (Prelude.fst x)))
            (usedPIDsExp_Interp (Prelude.snd (Prelude.fst x))))
          (usedPIDsExp_Interp (Prelude.snd x)))
        l);
   ELet _ e1 e2 -> pids_union (usedPIDsExp_Interp e1) (usedPIDsExp_Interp e2);
   ESeq e1 e2 -> pids_union (usedPIDsExp_Interp e1) (usedPIDsExp_Interp e2);
   ELetRec l e ->
    pids_union (usedPIDsExp_Interp e)
      (flat_union_Interp (\x -> usedPIDsExp_Interp (Prelude.snd x)) l);
   ETry e1 _ e2 _ e3 ->
    pids_union (usedPIDsExp_Interp e1)
      (pids_union (usedPIDsExp_Interp e2) (usedPIDsExp_Interp e3));
   EBin l -> flat_union_Interp usedPIDsExp_Interp l;
   ESeg seg ->
    pids_union (usedPIDsExp_Interp (seg_val seg))
      (usedPIDsExp_Interp (seg_size seg))}

usedPIDsPat_Interp :: Pat -> Gset PID
usedPIDsPat_Interp p =
  case p of {
   PCons hd tl -> pids_union (usedPIDsPat_Interp hd) (usedPIDsPat_Interp tl);
   PTuple l -> flat_union_Interp usedPIDsPat_Interp l;
   PMap l ->
    flat_union_Interp (\x ->
      pids_union (usedPIDsPat_Interp (Prelude.fst x))
        (usedPIDsPat_Interp (Prelude.snd x)))
      l;
   PBin segments ->
    flat_union_Interp (\x ->
      pids_union (usedPIDsPat_Interp (seg_val x))
        (usedPIDsVal_Interp (seg_size x)))
      segments;
   _ -> pids_empty}

usedPIDsRed_Interp :: Redex -> Gset PID
usedPIDsRed_Interp r =
  case r of {
   RExp e -> usedPIDsExp_Interp e;
   RValSeq vs -> flat_union_Interp usedPIDsVal_Interp vs;
   RExc e ->
    pids_union (usedPIDsVal_Interp (Prelude.snd (Prelude.fst e)))
      (usedPIDsVal_Interp (Prelude.snd e));
   RBox -> pids_empty}

usedPIDsFrameId_Interp :: FrameIdent -> Gset PID
usedPIDsFrameId_Interp i =
  case i of {
   ICall m f -> pids_union (usedPIDsVal_Interp m) (usedPIDsVal_Interp f);
   IApp v -> usedPIDsVal_Interp v;
   _ -> pids_empty}

usedPIDsFrame_Interp :: Frame -> Gset PID
usedPIDsFrame_Interp f =
  case f of {
   FCons1 hd -> usedPIDsExp_Interp hd;
   FCons2 tl -> usedPIDsVal_Interp tl;
   FParams ident vl el ->
    pids_union (usedPIDsFrameId_Interp ident)
      (pids_union (flat_union_Interp usedPIDsVal_Interp vl)
        (flat_union_Interp usedPIDsExp_Interp el));
   FApp1 l -> flat_union_Interp usedPIDsExp_Interp l;
   FCallMod f0 l ->
    pids_union (usedPIDsExp_Interp f0)
      (flat_union_Interp usedPIDsExp_Interp l);
   FCallFun m l ->
    pids_union (usedPIDsVal_Interp m)
      (flat_union_Interp usedPIDsExp_Interp l);
   FCase1 l ->
    flat_union_Interp (\x ->
      pids_union
        (pids_union
          (flat_union_Interp usedPIDsPat_Interp
            (Prelude.fst (Prelude.fst x)))
          (usedPIDsExp_Interp (Prelude.snd (Prelude.fst x))))
        (usedPIDsExp_Interp (Prelude.snd x)))
      l;
   FCase2 lv ex le ->
    pids_union (usedPIDsExp_Interp ex)
      (pids_union (flat_union_Interp usedPIDsVal_Interp lv)
        (flat_union_Interp (\x ->
          pids_union
            (pids_union
              (flat_union_Interp usedPIDsPat_Interp
                (Prelude.fst (Prelude.fst x)))
              (usedPIDsExp_Interp (Prelude.snd (Prelude.fst x))))
            (usedPIDsExp_Interp (Prelude.snd x)))
          le));
   FLet _ e -> usedPIDsExp_Interp e;
   FSeq e -> usedPIDsExp_Interp e;
   FTry _ e2 _ e3 ->
    pids_union (usedPIDsExp_Interp e2) (usedPIDsExp_Interp e3);
   FSeg1 s _ _ _ _ -> usedPIDsExp_Interp s;
   FSeg2 v _ _ _ _ -> usedPIDsVal_Interp v}

usedPIDsStack_Interp :: FrameStack -> Gset PID
usedPIDsStack_Interp fs =
  flat_union_Interp usedPIDsFrame_Interp fs

usedPIDsProc_Interp :: Process -> Gset PID
usedPIDsProc_Interp p =
  case p of {
   Prelude.Left l ->
    case l of {
     (,) p0 _ ->
      case p0 of {
       (,) p1 links ->
        case p1 of {
         (,) p2 mb ->
          case p2 of {
           (,) fs r ->
            pids_union (usedPIDsStack_Interp fs)
              (pids_union (usedPIDsRed_Interp r)
                (pids_union links
                  (pids_union
                    (flat_union_Interp usedPIDsVal_Interp (Prelude.fst mb))
                    (flat_union_Interp usedPIDsVal_Interp (Prelude.snd mb)))))}}}};
   Prelude.Right links ->
    pids_map_set_union (\k x -> pids_insert k (usedPIDsVal_Interp x)) links}

allPIDsPool_Interp :: ProcessPool -> Gset PID
allPIDsPool_Interp _UU03a0_ =
  flat_union_Interp (\pat ->
    case pat of {
     (,) _UU03b9_ proc0 -> pids_insert _UU03b9_ (usedPIDsProc_Interp proc0)})
    (pool_toList _UU03a0_)

usedPIDsSignal_Interp :: Signal -> Gset PID
usedPIDsSignal_Interp s =
  case s of {
   SMessage e -> usedPIDsVal_Interp e;
   SExit r _ -> usedPIDsVal_Interp r;
   _ -> pids_empty}

allPIDsEther_Interp :: Ether -> Gset PID
allPIDsEther_Interp eth =
  flat_union_Interp (\pat ->
    case pat of {
     (,) y sigs ->
      case y of {
       (,) _UU03b9_s _UU03b9_d ->
        pids_union (pids_insert _UU03b9_s (pids_singleton _UU03b9_d))
          (flat_union_Interp usedPIDsSignal_Interp sigs)}})
    (ether_toList eth)

usedInPool_Interp :: PID -> ProcessPool -> Prelude.Bool
usedInPool_Interp pid prs =
  pids_member pid (allPIDsPool_Interp prs)

usedInEther_Interp :: PID -> Ether -> Prelude.Bool
usedInEther_Interp pid eth =
  pids_member pid (allPIDsEther_Interp eth)

eval_logical_Interp :: Prelude.String -> Prelude.String -> (([]) Val) ->
                       Redex
eval_logical_Interp mname fname params =
  case convert_string_to_code ((,) mname fname) of {
   BAnd ->
    case params of {
     ([]) -> RExc (undef (VLit (Atom fname)));
     (:) a l ->
      case l of {
       ([]) -> RExc (undef (VLit (Atom fname)));
       (:) b l0 ->
        case l0 of {
         ([]) ->
          case (Prelude.==) a (VLit (Atom "true")) of {
           Prelude.True ->
            case (Prelude.==) b (VLit (Atom "true")) of {
             Prelude.True -> RValSeq ((:) (VLit (Atom "true")) ([]));
             Prelude.False ->
              case (Prelude.==) b (VLit (Atom "false")) of {
               Prelude.True -> RValSeq ((:) (VLit (Atom "false")) ([]));
               Prelude.False -> RExc
                (badarg (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
                  ([]))))))}};
           Prelude.False ->
            case (Prelude.==) a (VLit (Atom "false")) of {
             Prelude.True ->
              case (Prelude.==) b (VLit (Atom "true")) of {
               Prelude.True -> RValSeq ((:) (VLit (Atom "false")) ([]));
               Prelude.False ->
                case (Prelude.==) b (VLit (Atom "false")) of {
                 Prelude.True -> RValSeq ((:) (VLit (Atom "false")) ([]));
                 Prelude.False -> RExc
                  (badarg (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
                    ([]))))))}};
             Prelude.False -> RExc
              (badarg (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
                ([]))))))}};
         (:) _ _ -> RExc (undef (VLit (Atom fname)))}}};
   BOr ->
    case params of {
     ([]) -> RExc (undef (VLit (Atom fname)));
     (:) a l ->
      case l of {
       ([]) -> RExc (undef (VLit (Atom fname)));
       (:) b l0 ->
        case l0 of {
         ([]) ->
          case (Prelude.==) a (VLit (Atom "true")) of {
           Prelude.True ->
            case (Prelude.==) b (VLit (Atom "true")) of {
             Prelude.True -> RValSeq ((:) (VLit (Atom "true")) ([]));
             Prelude.False ->
              case (Prelude.==) b (VLit (Atom "false")) of {
               Prelude.True -> RValSeq ((:) (VLit (Atom "true")) ([]));
               Prelude.False -> RExc
                (badarg (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
                  ([]))))))}};
           Prelude.False ->
            case (Prelude.==) a (VLit (Atom "false")) of {
             Prelude.True ->
              case (Prelude.==) b (VLit (Atom "true")) of {
               Prelude.True -> RValSeq ((:) (VLit (Atom "true")) ([]));
               Prelude.False ->
                case (Prelude.==) b (VLit (Atom "false")) of {
                 Prelude.True -> RValSeq ((:) (VLit (Atom "false")) ([]));
                 Prelude.False -> RExc
                  (badarg (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
                    ([]))))))}};
             Prelude.False -> RExc
              (badarg (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
                ([]))))))}};
         (:) _ _ -> RExc (undef (VLit (Atom fname)))}}};
   BNot ->
    case params of {
     ([]) -> RExc (undef (VLit (Atom fname)));
     (:) a l ->
      case l of {
       ([]) ->
        case (Prelude.==) a (VLit (Atom "true")) of {
         Prelude.True -> RValSeq ((:) (VLit (Atom "false")) ([]));
         Prelude.False ->
          case (Prelude.==) a (VLit (Atom "false")) of {
           Prelude.True -> RValSeq ((:) (VLit (Atom "true")) ([]));
           Prelude.False -> RExc
            (badarg (VTuple ((:) (VLit (Atom fname)) ((:) a ([])))))}};
       (:) _ _ -> RExc (undef (VLit (Atom fname)))}};
   BXor ->
    case params of {
     ([]) -> RExc (undef (VLit (Atom fname)));
     (:) a l ->
      case l of {
       ([]) -> RExc (undef (VLit (Atom fname)));
       (:) b l0 ->
        case l0 of {
         ([]) ->
          case (Prelude.==) a (VLit (Atom "true")) of {
           Prelude.True ->
            case (Prelude.==) b (VLit (Atom "true")) of {
             Prelude.True -> RValSeq ((:) (VLit (Atom "false")) ([]));
             Prelude.False ->
              case (Prelude.==) b (VLit (Atom "false")) of {
               Prelude.True -> RValSeq ((:) (VLit (Atom "true")) ([]));
               Prelude.False -> RExc
                (badarg (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
                  ([]))))))}};
           Prelude.False ->
            case (Prelude.==) a (VLit (Atom "false")) of {
             Prelude.True ->
              case (Prelude.==) b (VLit (Atom "true")) of {
               Prelude.True -> RValSeq ((:) (VLit (Atom "true")) ([]));
               Prelude.False ->
                case (Prelude.==) b (VLit (Atom "false")) of {
                 Prelude.True -> RValSeq ((:) (VLit (Atom "false")) ([]));
                 Prelude.False -> RExc
                  (badarg (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
                    ([]))))))}};
             Prelude.False -> RExc
              (badarg (VTuple ((:) (VLit (Atom fname)) ((:) a ((:) b
                ([]))))))}};
         (:) _ _ -> RExc (undef (VLit (Atom fname)))}}};
   _ -> RExc (undef (VLit (Atom fname)))}

eval_check_Interp :: Prelude.String -> Prelude.String -> (([]) Val) -> Redex
eval_check_Interp mname fname params =
  case convert_string_to_code ((,) mname fname) of {
   BIsNumber ->
    case params of {
     ([]) -> RExc (undef (VLit (Atom fname)));
     (:) v l ->
      case v of {
       VLit l0 ->
        case l0 of {
         Atom _ ->
          case l of {
           ([]) -> RValSeq ((:) (VLit (Atom "false")) ([]));
           (:) _ _ -> RExc (undef (VLit (Atom fname)))};
         Integer _ ->
          case l of {
           ([]) -> RValSeq ((:) (VLit (Atom "true")) ([]));
           (:) _ _ -> RExc (undef (VLit (Atom fname)))}};
       VTuple _ ->
        case l of {
         ([]) -> RValSeq ((:) (VLit (Atom "false")) ([]));
         (:) _ _ -> RExc (undef (VLit (Atom fname)))};
       VMap _ ->
        case l of {
         ([]) -> RValSeq ((:) (VLit (Atom "false")) ([]));
         (:) _ _ -> RExc (undef (VLit (Atom fname)))};
       _ ->
        case l of {
         ([]) -> RValSeq ((:) (VLit (Atom "false")) ([]));
         (:) _ _ -> RExc (undef (VLit (Atom fname)))}}};
   BIsInteger ->
    case params of {
     ([]) -> RExc (undef (VLit (Atom fname)));
     (:) v l ->
      case v of {
       VLit l0 ->
        case l0 of {
         Atom _ ->
          case l of {
           ([]) -> RValSeq ((:) (VLit (Atom "false")) ([]));
           (:) _ _ -> RExc (undef (VLit (Atom fname)))};
         Integer _ ->
          case l of {
           ([]) -> RValSeq ((:) (VLit (Atom "true")) ([]));
           (:) _ _ -> RExc (undef (VLit (Atom fname)))}};
       VTuple _ ->
        case l of {
         ([]) -> RValSeq ((:) (VLit (Atom "false")) ([]));
         (:) _ _ -> RExc (undef (VLit (Atom fname)))};
       VMap _ ->
        case l of {
         ([]) -> RValSeq ((:) (VLit (Atom "false")) ([]));
         (:) _ _ -> RExc (undef (VLit (Atom fname)))};
       _ ->
        case l of {
         ([]) -> RValSeq ((:) (VLit (Atom "false")) ([]));
         (:) _ _ -> RExc (undef (VLit (Atom fname)))}}};
   BIsAtom ->
    case params of {
     ([]) -> RExc (undef (VLit (Atom fname)));
     (:) v l ->
      case v of {
       VLit l0 ->
        case l0 of {
         Atom _ ->
          case l of {
           ([]) -> RValSeq ((:) (VLit (Atom "true")) ([]));
           (:) _ _ -> RExc (undef (VLit (Atom fname)))};
         Integer _ ->
          case l of {
           ([]) -> RValSeq ((:) (VLit (Atom "false")) ([]));
           (:) _ _ -> RExc (undef (VLit (Atom fname)))}};
       VTuple _ ->
        case l of {
         ([]) -> RValSeq ((:) (VLit (Atom "false")) ([]));
         (:) _ _ -> RExc (undef (VLit (Atom fname)))};
       VMap _ ->
        case l of {
         ([]) -> RValSeq ((:) (VLit (Atom "false")) ([]));
         (:) _ _ -> RExc (undef (VLit (Atom fname)))};
       _ ->
        case l of {
         ([]) -> RValSeq ((:) (VLit (Atom "false")) ([]));
         (:) _ _ -> RExc (undef (VLit (Atom fname)))}}};
   BIsBoolean ->
    case params of {
     ([]) -> RExc (undef (VLit (Atom fname)));
     (:) v l ->
      case l of {
       ([]) ->
        case (Prelude.||) ((Prelude.==) v (VLit (Atom "true")))
               ((Prelude.==) v (VLit (Atom "false"))) of {
         Prelude.True -> RValSeq ((:) (VLit (Atom "true")) ([]));
         Prelude.False -> RValSeq ((:) (VLit (Atom "false")) ([]))};
       (:) _ _ -> RExc (undef (VLit (Atom fname)))}};
   BIsBinary ->
    case params of {
     ([]) -> RExc (undef (VLit (Atom fname)));
     (:) v l ->
      case v of {
       VLit _ ->
        case l of {
         ([]) -> RValSeq ((:) (VLit (Atom "false")) ([]));
         (:) _ _ -> RExc (undef (VLit (Atom fname)))};
       VTuple _ ->
        case l of {
         ([]) -> RValSeq ((:) (VLit (Atom "false")) ([]));
         (:) _ _ -> RExc (undef (VLit (Atom fname)))};
       VMap _ ->
        case l of {
         ([]) -> RValSeq ((:) (VLit (Atom "false")) ([]));
         (:) _ _ -> RExc (undef (VLit (Atom fname)))};
       VBitstring b ->
        case l of {
         ([]) ->
          case eqb0
                 (modulo (bvn_n b) (Npos ((\x -> 2 Prelude.* x)
                   ((\x -> 2 Prelude.* x) ((\x -> 2 Prelude.* x) 1)))))
                 N0 of {
           Prelude.True -> RValSeq ((:) (VLit (Atom "true")) ([]));
           Prelude.False -> RValSeq ((:) (VLit (Atom "false")) ([]))};
         (:) _ _ -> RExc (undef (VLit (Atom fname)))};
       _ ->
        case l of {
         ([]) -> RValSeq ((:) (VLit (Atom "false")) ([]));
         (:) _ _ -> RExc (undef (VLit (Atom fname)))}}};
   BIsBitstring ->
    case params of {
     ([]) -> RExc (undef (VLit (Atom fname)));
     (:) v l ->
      case v of {
       VLit _ ->
        case l of {
         ([]) -> RValSeq ((:) (VLit (Atom "false")) ([]));
         (:) _ _ -> RExc (undef (VLit (Atom fname)))};
       VTuple _ ->
        case l of {
         ([]) -> RValSeq ((:) (VLit (Atom "false")) ([]));
         (:) _ _ -> RExc (undef (VLit (Atom fname)))};
       VMap _ ->
        case l of {
         ([]) -> RValSeq ((:) (VLit (Atom "false")) ([]));
         (:) _ _ -> RExc (undef (VLit (Atom fname)))};
       VBitstring _ ->
        case l of {
         ([]) -> RValSeq ((:) (VLit (Atom "true")) ([]));
         (:) _ _ -> RExc (undef (VLit (Atom fname)))};
       _ ->
        case l of {
         ([]) -> RValSeq ((:) (VLit (Atom "false")) ([]));
         (:) _ _ -> RExc (undef (VLit (Atom fname)))}}};
   BIsList ->
    case params of {
     ([]) -> RExc (undef (VLit (Atom fname)));
     (:) v l ->
      case v of {
       VNil ->
        case l of {
         ([]) -> RValSeq ((:) (VLit (Atom "true")) ([]));
         (:) _ _ -> RExc (undef (VLit (Atom fname)))};
       VLit _ ->
        case l of {
         ([]) -> RValSeq ((:) (VLit (Atom "false")) ([]));
         (:) _ _ -> RExc (undef (VLit (Atom fname)))};
       VCons _ _ ->
        case l of {
         ([]) -> RValSeq ((:) (VLit (Atom "true")) ([]));
         (:) _ _ -> RExc (undef (VLit (Atom fname)))};
       VTuple _ ->
        case l of {
         ([]) -> RValSeq ((:) (VLit (Atom "false")) ([]));
         (:) _ _ -> RExc (undef (VLit (Atom fname)))};
       VMap _ ->
        case l of {
         ([]) -> RValSeq ((:) (VLit (Atom "false")) ([]));
         (:) _ _ -> RExc (undef (VLit (Atom fname)))};
       _ ->
        case l of {
         ([]) -> RValSeq ((:) (VLit (Atom "false")) ([]));
         (:) _ _ -> RExc (undef (VLit (Atom fname)))}}};
   BIsTuple ->
    case params of {
     ([]) -> RExc (undef (VLit (Atom fname)));
     (:) v l ->
      case v of {
       VLit _ ->
        case l of {
         ([]) -> RValSeq ((:) (VLit (Atom "false")) ([]));
         (:) _ _ -> RExc (undef (VLit (Atom fname)))};
       VTuple _ ->
        case l of {
         ([]) -> RValSeq ((:) (VLit (Atom "true")) ([]));
         (:) _ _ -> RExc (undef (VLit (Atom fname)))};
       VMap _ ->
        case l of {
         ([]) -> RValSeq ((:) (VLit (Atom "false")) ([]));
         (:) _ _ -> RExc (undef (VLit (Atom fname)))};
       _ ->
        case l of {
         ([]) -> RValSeq ((:) (VLit (Atom "false")) ([]));
         (:) _ _ -> RExc (undef (VLit (Atom fname)))}}};
   BIsFunction ->
    case params of {
     ([]) -> RExc (undef (VLit (Atom fname)));
     (:) v1 l ->
      case v1 of {
       VLit _ ->
        case l of {
         ([]) -> RValSeq ((:) (VLit (Atom "false")) ([]));
         (:) v2 l1 ->
          case v2 of {
           VLit l2 ->
            case l2 of {
             Atom _ ->
              case l1 of {
               ([]) -> RExc
                (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2
                  ([]))))));
               (:) _ _ -> RExc (undef (VLit (Atom fname)))};
             Integer n ->
              case l1 of {
               ([]) ->
                case ltb1 n 0 of {
                 Prelude.True -> RExc
                  (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) (VLit
                    (Integer n)) ([]))))));
                 Prelude.False -> RValSeq ((:) (VLit (Atom "false")) ([]))};
               (:) _ _ -> RExc (undef (VLit (Atom fname)))}};
           VTuple _ ->
            case l1 of {
             ([]) -> RExc
              (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2
                ([]))))));
             (:) _ _ -> RExc (undef (VLit (Atom fname)))};
           VMap _ ->
            case l1 of {
             ([]) -> RExc
              (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2
                ([]))))));
             (:) _ _ -> RExc (undef (VLit (Atom fname)))};
           _ ->
            case l1 of {
             ([]) -> RExc
              (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2
                ([]))))));
             (:) _ _ -> RExc (undef (VLit (Atom fname)))}}};
       VTuple _ ->
        case l of {
         ([]) -> RValSeq ((:) (VLit (Atom "false")) ([]));
         (:) v2 l1 ->
          case v2 of {
           VLit l2 ->
            case l2 of {
             Atom _ ->
              case l1 of {
               ([]) -> RExc
                (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2
                  ([]))))));
               (:) _ _ -> RExc (undef (VLit (Atom fname)))};
             Integer n ->
              case l1 of {
               ([]) ->
                case ltb1 n 0 of {
                 Prelude.True -> RExc
                  (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) (VLit
                    (Integer n)) ([]))))));
                 Prelude.False -> RValSeq ((:) (VLit (Atom "false")) ([]))};
               (:) _ _ -> RExc (undef (VLit (Atom fname)))}};
           VTuple _ ->
            case l1 of {
             ([]) -> RExc
              (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2
                ([]))))));
             (:) _ _ -> RExc (undef (VLit (Atom fname)))};
           VMap _ ->
            case l1 of {
             ([]) -> RExc
              (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2
                ([]))))));
             (:) _ _ -> RExc (undef (VLit (Atom fname)))};
           _ ->
            case l1 of {
             ([]) -> RExc
              (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2
                ([]))))));
             (:) _ _ -> RExc (undef (VLit (Atom fname)))}}};
       VMap _ ->
        case l of {
         ([]) -> RValSeq ((:) (VLit (Atom "false")) ([]));
         (:) v2 l1 ->
          case v2 of {
           VLit l2 ->
            case l2 of {
             Atom _ ->
              case l1 of {
               ([]) -> RExc
                (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2
                  ([]))))));
               (:) _ _ -> RExc (undef (VLit (Atom fname)))};
             Integer n ->
              case l1 of {
               ([]) ->
                case ltb1 n 0 of {
                 Prelude.True -> RExc
                  (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) (VLit
                    (Integer n)) ([]))))));
                 Prelude.False -> RValSeq ((:) (VLit (Atom "false")) ([]))};
               (:) _ _ -> RExc (undef (VLit (Atom fname)))}};
           VTuple _ ->
            case l1 of {
             ([]) -> RExc
              (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2
                ([]))))));
             (:) _ _ -> RExc (undef (VLit (Atom fname)))};
           VMap _ ->
            case l1 of {
             ([]) -> RExc
              (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2
                ([]))))));
             (:) _ _ -> RExc (undef (VLit (Atom fname)))};
           _ ->
            case l1 of {
             ([]) -> RExc
              (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2
                ([]))))));
             (:) _ _ -> RExc (undef (VLit (Atom fname)))}}};
       VClos ext id0 params0 e ->
        case l of {
         ([]) -> RValSeq ((:) (VLit (Atom "true")) ([]));
         (:) v2 l0 ->
          case v2 of {
           VLit l1 ->
            case l1 of {
             Atom _ ->
              case l0 of {
               ([]) -> RExc
                (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2
                  ([]))))));
               (:) _ _ -> RExc (undef (VLit (Atom fname)))};
             Integer n ->
              case l0 of {
               ([]) ->
                case ltb1 n 0 of {
                 Prelude.True -> RExc
                  (badarg (VTuple ((:) (VLit (Atom fname)) ((:) (VClos ext
                    id0 params0 e) ((:) (VLit (Integer n)) ([]))))));
                 Prelude.False ->
                  case eqb1 (of_nat0 params0) n of {
                   Prelude.True -> RValSeq ((:) (VLit (Atom "true")) ([]));
                   Prelude.False -> RValSeq ((:) (VLit (Atom "false")) ([]))}};
               (:) _ _ -> RExc (undef (VLit (Atom fname)))}};
           VTuple _ ->
            case l0 of {
             ([]) -> RExc
              (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2
                ([]))))));
             (:) _ _ -> RExc (undef (VLit (Atom fname)))};
           VMap _ ->
            case l0 of {
             ([]) -> RExc
              (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2
                ([]))))));
             (:) _ _ -> RExc (undef (VLit (Atom fname)))};
           _ ->
            case l0 of {
             ([]) -> RExc
              (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2
                ([]))))));
             (:) _ _ -> RExc (undef (VLit (Atom fname)))}}};
       _ ->
        case l of {
         ([]) -> RValSeq ((:) (VLit (Atom "false")) ([]));
         (:) v2 l0 ->
          case v2 of {
           VLit l1 ->
            case l1 of {
             Atom _ ->
              case l0 of {
               ([]) -> RExc
                (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2
                  ([]))))));
               (:) _ _ -> RExc (undef (VLit (Atom fname)))};
             Integer n ->
              case l0 of {
               ([]) ->
                case ltb1 n 0 of {
                 Prelude.True -> RExc
                  (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) (VLit
                    (Integer n)) ([]))))));
                 Prelude.False -> RValSeq ((:) (VLit (Atom "false")) ([]))};
               (:) _ _ -> RExc (undef (VLit (Atom fname)))}};
           VTuple _ ->
            case l0 of {
             ([]) -> RExc
              (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2
                ([]))))));
             (:) _ _ -> RExc (undef (VLit (Atom fname)))};
           VMap _ ->
            case l0 of {
             ([]) -> RExc
              (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2
                ([]))))));
             (:) _ _ -> RExc (undef (VLit (Atom fname)))};
           _ ->
            case l0 of {
             ([]) -> RExc
              (badarg (VTuple ((:) (VLit (Atom fname)) ((:) v1 ((:) v2
                ([]))))));
             (:) _ _ -> RExc (undef (VLit (Atom fname)))}}}}};
   BIsMap ->
    case params of {
     ([]) -> RExc (undef (VLit (Atom fname)));
     (:) v l ->
      case v of {
       VLit _ ->
        case l of {
         ([]) -> RValSeq ((:) (VLit (Atom "false")) ([]));
         (:) _ _ -> RExc (undef (VLit (Atom fname)))};
       VTuple _ ->
        case l of {
         ([]) -> RValSeq ((:) (VLit (Atom "false")) ([]));
         (:) _ _ -> RExc (undef (VLit (Atom fname)))};
       VMap _ ->
        case l of {
         ([]) -> RValSeq ((:) (VLit (Atom "true")) ([]));
         (:) _ _ -> RExc (undef (VLit (Atom fname)))};
       _ ->
        case l of {
         ([]) -> RValSeq ((:) (VLit (Atom "false")) ([]));
         (:) _ _ -> RExc (undef (VLit (Atom fname)))}}};
   BIsPid ->
    case params of {
     ([]) -> RExc (undef (VLit (Atom fname)));
     (:) v l ->
      case v of {
       VLit _ ->
        case l of {
         ([]) -> RValSeq ((:) (VLit (Atom "false")) ([]));
         (:) _ _ -> RExc (undef (VLit (Atom fname)))};
       VPid _ ->
        case l of {
         ([]) -> RValSeq ((:) (VLit (Atom "true")) ([]));
         (:) _ _ -> RExc (undef (VLit (Atom fname)))};
       VTuple _ ->
        case l of {
         ([]) -> RValSeq ((:) (VLit (Atom "false")) ([]));
         (:) _ _ -> RExc (undef (VLit (Atom fname)))};
       VMap _ ->
        case l of {
         ([]) -> RValSeq ((:) (VLit (Atom "false")) ([]));
         (:) _ _ -> RExc (undef (VLit (Atom fname)))};
       _ ->
        case l of {
         ([]) -> RValSeq ((:) (VLit (Atom "false")) ([]));
         (:) _ _ -> RExc (undef (VLit (Atom fname)))}}};
   BIsPort ->
    case params of {
     ([]) -> RExc (undef (VLit (Atom fname)));
     (:) _ l ->
      case l of {
       ([]) -> RValSeq ((:) (VLit (Atom "false")) ([]));
       (:) _ _ -> RExc (undef (VLit (Atom fname)))}};
   _ -> RExc (undef (VLit (Atom fname)))}

eval_funinfo_Interp :: (([]) Val) -> Redex
eval_funinfo_Interp params =
  case params of {
   ([]) -> RExc (undef (VLit (Atom "fun_info")));
   (:) v1 l ->
    case v1 of {
     VLit _ ->
      case l of {
       ([]) -> RExc (undef (VLit (Atom "fun_info")));
       (:) v2 l1 ->
        case l1 of {
         ([]) -> RExc
          (badarg (VTuple ((:) (VLit (Atom "fun_info")) ((:) v1 ((:) v2
            ([]))))));
         (:) _ _ -> RExc (undef (VLit (Atom "fun_info")))}};
     VTuple _ ->
      case l of {
       ([]) -> RExc (undef (VLit (Atom "fun_info")));
       (:) v2 l1 ->
        case l1 of {
         ([]) -> RExc
          (badarg (VTuple ((:) (VLit (Atom "fun_info")) ((:) v1 ((:) v2
            ([]))))));
         (:) _ _ -> RExc (undef (VLit (Atom "fun_info")))}};
     VMap _ ->
      case l of {
       ([]) -> RExc (undef (VLit (Atom "fun_info")));
       (:) v2 l1 ->
        case l1 of {
         ([]) -> RExc
          (badarg (VTuple ((:) (VLit (Atom "fun_info")) ((:) v1 ((:) v2
            ([]))))));
         (:) _ _ -> RExc (undef (VLit (Atom "fun_info")))}};
     VClos ext id0 arity e ->
      case l of {
       ([]) -> RExc (undef (VLit (Atom "fun_info")));
       (:) v2 l0 ->
        case l0 of {
         ([]) ->
          case (Prelude.==) v2 (VLit (Atom "arity")) of {
           Prelude.True -> RValSeq ((:) (VLit (Integer (of_nat0 arity)))
            ([]));
           Prelude.False -> RExc
            (badarg (VTuple ((:) (VLit (Atom "fun_info")) ((:) (VClos ext id0
              arity e) ((:) v2 ([]))))))};
         (:) _ _ -> RExc (undef (VLit (Atom "fun_info")))}};
     _ ->
      case l of {
       ([]) -> RExc (undef (VLit (Atom "fun_info")));
       (:) v2 l0 ->
        case l0 of {
         ([]) -> RExc
          (badarg (VTuple ((:) (VLit (Atom "fun_info")) ((:) v1 ((:) v2
            ([]))))));
         (:) _ _ -> RExc (undef (VLit (Atom "fun_info")))}}}}

eval_Interp :: Prelude.String -> Prelude.String -> (([]) Val) ->
               Prelude.Maybe ((,) Redex (Prelude.Maybe SideEffect))
eval_Interp mname fname params =
  case convert_string_to_code ((,) mname fname) of {
   BFwrite -> Prelude.Just (eval_io mname fname params);
   BFread -> Prelude.Just (eval_io mname fname params);
   BAnd -> Prelude.Just ((,) (eval_logical_Interp mname fname params)
    Prelude.Nothing);
   BOr -> Prelude.Just ((,) (eval_logical_Interp mname fname params)
    Prelude.Nothing);
   BNot -> Prelude.Just ((,) (eval_logical_Interp mname fname params)
    Prelude.Nothing);
   BXor -> Prelude.Just ((,) (eval_logical_Interp mname fname params)
    Prelude.Nothing);
   BEq -> Prelude.Just ((,) (eval_equality mname fname params)
    Prelude.Nothing);
   BTypeEq -> Prelude.Just ((,) (eval_equality mname fname params)
    Prelude.Nothing);
   BNeq -> Prelude.Just ((,) (eval_equality mname fname params)
    Prelude.Nothing);
   BTypeNeq -> Prelude.Just ((,) (eval_equality mname fname params)
    Prelude.Nothing);
   BApp -> Prelude.Just ((,) (eval_transform_list mname fname params)
    Prelude.Nothing);
   BMinusMinus -> Prelude.Just ((,) (eval_transform_list mname fname params)
    Prelude.Nothing);
   BSplit -> Prelude.Just ((,) (eval_transform_list mname fname params)
    Prelude.Nothing);
   BMember -> Prelude.Just ((,) (eval_lists_bifs mname fname params)
    Prelude.Nothing);
   BKeyfind -> Prelude.Just ((,) (eval_lists_bifs mname fname params)
    Prelude.Nothing);
   BKeymember -> Prelude.Just ((,) (eval_lists_bifs mname fname params)
    Prelude.Nothing);
   BReverse -> Prelude.Just ((,) (eval_lists_bifs mname fname params)
    Prelude.Nothing);
   BTupleToList -> Prelude.Just ((,) (eval_list_tuple mname fname params)
    Prelude.Nothing);
   BListToTuple -> Prelude.Just ((,) (eval_list_tuple mname fname params)
    Prelude.Nothing);
   BListToAtom -> Prelude.Just (eval_convert mname fname params);
   BIntegerToList -> Prelude.Just (eval_convert mname fname params);
   BListToInteger -> Prelude.Just (eval_conversion mname fname params);
   BBinaryToInteger -> Prelude.Just (eval_conversion mname fname params);
   BAtomToList -> Prelude.Just (eval_conversion mname fname params);
   BBinaryToAtom -> Prelude.Just (eval_conversion mname fname params);
   BListToBinary -> Prelude.Just (eval_conversion mname fname params);
   BIolistToBinary -> Prelude.Just (eval_conversion mname fname params);
   BIolistSize -> Prelude.Just (eval_conversion mname fname params);
   BLt -> Prelude.Just ((,) (eval_cmp mname fname params) Prelude.Nothing);
   BLe -> Prelude.Just ((,) (eval_cmp mname fname params) Prelude.Nothing);
   BGt -> Prelude.Just ((,) (eval_cmp mname fname params) Prelude.Nothing);
   BGe -> Prelude.Just ((,) (eval_cmp mname fname params) Prelude.Nothing);
   BLength -> Prelude.Just ((,) (eval_length params) Prelude.Nothing);
   BTupleSize -> Prelude.Just ((,) (eval_tuple_size params) Prelude.Nothing);
   BTl -> Prelude.Just ((,) (eval_hd_tl mname fname params) Prelude.Nothing);
   BHd -> Prelude.Just ((,) (eval_hd_tl mname fname params) Prelude.Nothing);
   BElement -> Prelude.Just ((,) (eval_elem_tuple mname fname params)
    Prelude.Nothing);
   BSetElement -> Prelude.Just ((,) (eval_elem_tuple mname fname params)
    Prelude.Nothing);
   BIsNumber -> Prelude.Just ((,) (eval_check_Interp mname fname params)
    Prelude.Nothing);
   BIsInteger -> Prelude.Just ((,) (eval_check_Interp mname fname params)
    Prelude.Nothing);
   BIsAtom -> Prelude.Just ((,) (eval_check_Interp mname fname params)
    Prelude.Nothing);
   BIsBoolean -> Prelude.Just ((,) (eval_check_Interp mname fname params)
    Prelude.Nothing);
   BIsBinary -> Prelude.Just ((,) (eval_check_Interp mname fname params)
    Prelude.Nothing);
   BIsBitstring -> Prelude.Just ((,) (eval_check_Interp mname fname params)
    Prelude.Nothing);
   BIsList -> Prelude.Just ((,) (eval_check_Interp mname fname params)
    Prelude.Nothing);
   BIsTuple -> Prelude.Just ((,) (eval_check_Interp mname fname params)
    Prelude.Nothing);
   BIsFunction -> Prelude.Just ((,) (eval_check_Interp mname fname params)
    Prelude.Nothing);
   BIsMap -> Prelude.Just ((,) (eval_check_Interp mname fname params)
    Prelude.Nothing);
   BIsPid -> Prelude.Just ((,) (eval_check_Interp mname fname params)
    Prelude.Nothing);
   BIsPort -> Prelude.Just ((,) (eval_check_Interp mname fname params)
    Prelude.Nothing);
   BError ->
    case eval_error mname fname params of {
     Prelude.Just exc -> Prelude.Just ((,) (RExc exc) Prelude.Nothing);
     Prelude.Nothing -> Prelude.Nothing};
   BExit ->
    case eval_error mname fname params of {
     Prelude.Just exc -> Prelude.Just ((,) (RExc exc) Prelude.Nothing);
     Prelude.Nothing -> Prelude.Nothing};
   BThrow ->
    case eval_error mname fname params of {
     Prelude.Just exc -> Prelude.Just ((,) (RExc exc) Prelude.Nothing);
     Prelude.Nothing -> Prelude.Nothing};
   BSend ->
    case eval_concurrent mname fname params of {
     Prelude.Just exc -> Prelude.Just ((,) (RExc exc) Prelude.Nothing);
     Prelude.Nothing -> Prelude.Nothing};
   BSpawn ->
    case eval_concurrent mname fname params of {
     Prelude.Just exc -> Prelude.Just ((,) (RExc exc) Prelude.Nothing);
     Prelude.Nothing -> Prelude.Nothing};
   BSpawnLink ->
    case eval_concurrent mname fname params of {
     Prelude.Just exc -> Prelude.Just ((,) (RExc exc) Prelude.Nothing);
     Prelude.Nothing -> Prelude.Nothing};
   BProcessFlag ->
    case eval_concurrent mname fname params of {
     Prelude.Just exc -> Prelude.Just ((,) (RExc exc) Prelude.Nothing);
     Prelude.Nothing -> Prelude.Nothing};
   BSelf ->
    case eval_concurrent mname fname params of {
     Prelude.Just exc -> Prelude.Just ((,) (RExc exc) Prelude.Nothing);
     Prelude.Nothing -> Prelude.Nothing};
   BLink ->
    case eval_concurrent mname fname params of {
     Prelude.Just exc -> Prelude.Just ((,) (RExc exc) Prelude.Nothing);
     Prelude.Nothing -> Prelude.Nothing};
   BUnLink ->
    case eval_concurrent mname fname params of {
     Prelude.Just exc -> Prelude.Just ((,) (RExc exc) Prelude.Nothing);
     Prelude.Nothing -> Prelude.Nothing};
   BNothing -> Prelude.Just ((,) (RExc (undef (VLit (Atom fname))))
    Prelude.Nothing);
   BFunInfo -> Prelude.Just ((,) (eval_funinfo_Interp params)
    Prelude.Nothing);
   BGet -> Prelude.Just ((,) (eval_map_bifs mname fname params)
    Prelude.Nothing);
   BPut -> Prelude.Just ((,) (eval_map_bifs mname fname params)
    Prelude.Nothing);
   BByteSize -> Prelude.Just ((,) (eval_bin_size mname fname params)
    Prelude.Nothing);
   BBitSize -> Prelude.Just ((,) (eval_bin_size mname fname params)
    Prelude.Nothing);
   BBinaryToList -> Prelude.Just ((,) (eval_bin_to_list mname fname params)
    Prelude.Nothing);
   BBitstringToList -> Prelude.Just ((,)
    (eval_bin_to_list mname fname params) Prelude.Nothing);
   BDeleteElement -> Prelude.Just ((,) (eval_tuple_bifs mname fname params)
    Prelude.Nothing);
   BInsertElement -> Prelude.Just ((,) (eval_tuple_bifs mname fname params)
    Prelude.Nothing);
   BMakeTuple -> Prelude.Just ((,) (eval_tuple_bifs mname fname params)
    Prelude.Nothing);
   BSize -> Prelude.Just ((,) (eval_tuple_bifs mname fname params)
    Prelude.Nothing);
   BMapSize -> Prelude.Just ((,) (eval_map_bifs mname fname params)
    Prelude.Nothing);
   BFromKeys -> Prelude.Just ((,) (eval_map_bifs mname fname params)
    Prelude.Nothing);
   BMax -> Prelude.Just ((,) (eval_cmp mname fname params) Prelude.Nothing);
   BMin -> Prelude.Just ((,) (eval_cmp mname fname params) Prelude.Nothing);
   BSplitBinary -> Prelude.Just ((,) (eval_split_binary mname fname params)
    Prelude.Nothing);
   _ -> Prelude.Just ((,) (eval_arith mname fname params) Prelude.Nothing)}

create_result_Interp :: FrameIdent -> (([]) Val) -> Prelude.Maybe
                        ((,) Redex (Prelude.Maybe SideEffect))
create_result_Interp ident vl =
  case ident of {
   IValues -> Prelude.Just ((,) (RValSeq vl) Prelude.Nothing);
   ITuple -> Prelude.Just ((,) (RValSeq ((:) (VTuple vl) ([])))
    Prelude.Nothing);
   IMap -> Prelude.Just ((,) (RValSeq ((:) (VMap
    (make_val_map (deflatten_list vl))) ([]))) Prelude.Nothing);
   IBin ->
    case construct_bitstring vl of {
     Prelude.Just val -> Prelude.Just ((,) (RValSeq ((:) (VBitstring val)
      ([]))) Prelude.Nothing);
     Prelude.Nothing -> Prelude.Just ((,) (RExc
      (badarg (VTuple ((:) (VLit (Atom "eval_bits")) ((:) (VTuple vl)
        ([]))))))
      Prelude.Nothing)};
   ICall m f ->
    case m of {
     VLit l ->
      case l of {
       Atom module0 ->
        case f of {
         VLit l0 ->
          case l0 of {
           Atom func -> eval_Interp module0 func vl;
           Integer _ -> Prelude.Just ((,) (RExc
            (badarg (VTuple ((:) (VLit (Atom "apply")) ((:) m ((:) f ((:)
              (meta_to_cons vl) ([]))))))))
            Prelude.Nothing)};
         _ -> Prelude.Just ((,) (RExc
          (badarg (VTuple ((:) (VLit (Atom "apply")) ((:) m ((:) f ((:)
            (meta_to_cons vl) ([]))))))))
          Prelude.Nothing)};
       Integer _ -> Prelude.Just ((,) (RExc
        (badarg (VTuple ((:) (VLit (Atom "apply")) ((:) m ((:) f ((:)
          (meta_to_cons vl) ([]))))))))
        Prelude.Nothing)};
     _ -> Prelude.Just ((,) (RExc
      (badarg (VTuple ((:) (VLit (Atom "apply")) ((:) m ((:) f ((:)
        (meta_to_cons vl) ([]))))))))
      Prelude.Nothing)};
   IPrimOp f -> primop_eval f vl;
   IApp v ->
    case v of {
     VClos ext id0 vars e ->
      case (Prelude.==) vars ((Data.List.genericLength) vl) of {
       Prelude.True -> Prelude.Just ((,) (RExp
        (subst
          (list_subst ((Prelude.++) (convert_to_closlist ext) vl) idsubst) e))
        Prelude.Nothing);
       Prelude.False -> Prelude.Just ((,) (RExc
        (badarity (VClos ext id0 vars e) (meta_to_cons vl))) Prelude.Nothing)};
     _ -> Prelude.Just ((,) (RExc (badfun v)) Prelude.Nothing)}}

sequentialStepFunc :: FrameStack -> Redex -> Prelude.Maybe
                      ((,) FrameStack Redex)
sequentialStepFunc fs r =
  case r of {
   RExp e0 ->
    case e0 of {
     VVal v -> Prelude.Just ((,) fs (RValSeq ((:) v ([]))));
     EExp e4 ->
      case e4 of {
       EFun vl e -> Prelude.Just ((,) fs (RValSeq ((:) (VClos ([]) 0 vl e)
        ([]))));
       EValues el -> Prelude.Just ((,) ((:) (FParams IValues ([]) el) fs)
        RBox);
       ECons hd tl -> Prelude.Just ((,) ((:) (FCons1 hd) fs) (RExp tl));
       ETuple el -> Prelude.Just ((,) ((:) (FParams ITuple ([]) el) fs) RBox);
       EMap l ->
        case l of {
         ([]) -> Prelude.Just ((,) fs (RValSeq ((:) (VMap ([])) ([]))));
         (:) p el ->
          case p of {
           (,) e1 e2 -> Prelude.Just ((,) ((:) (FParams IMap ([]) ((:) e2
            (flatten_list el))) fs) (RExp e1))}};
       ECall m f el -> Prelude.Just ((,) ((:) (FCallMod f el) fs) (RExp m));
       EPrimOp f el -> Prelude.Just ((,) ((:) (FParams (IPrimOp f) ([]) el)
        fs) RBox);
       EApp e l -> Prelude.Just ((,) ((:) (FApp1 l) fs) (RExp e));
       ECase e l -> Prelude.Just ((,) ((:) (FCase1 l) fs) (RExp e));
       ELet l e1 e2 -> Prelude.Just ((,) ((:) (FLet l e2) fs) (RExp e1));
       ESeq e1 e2 -> Prelude.Just ((,) ((:) (FSeq e2) fs) (RExp e1));
       ELetRec l e ->
        let {
         lc = convert_to_closlist
                ((Prelude.map) (\pat ->
                  case pat of {
                   (,) x y -> (,) ((,) 0 x) y}) l)}
        in
        Prelude.Just ((,) fs (RExp (subst (list_subst lc idsubst) e)));
       ETry e1 vl1 e2 vl2 e3 -> Prelude.Just ((,) ((:) (FTry vl1 e2 vl2 e3)
        fs) (RExp e1));
       EBin el -> Prelude.Just ((,) ((:) (FParams IBin ([]) el) fs) RBox);
       ESeg seg -> Prelude.Just ((,) ((:) (FSeg1 (seg_size seg)
        (seg_unit seg) (seg_type seg) (seg_sign seg) (seg_endian seg)) fs)
        (RExp (seg_val seg)))}};
   RValSeq vs ->
    case fs of {
     ([]) -> Prelude.Nothing;
     (:) f0 xs ->
      case f0 of {
       FCons1 hd ->
        case vs of {
         ([]) -> Prelude.Nothing;
         (:) v l ->
          case l of {
           ([]) -> Prelude.Just ((,) ((:) (FCons2 v) xs) (RExp hd));
           (:) _ _ -> Prelude.Nothing}};
       FCons2 tl ->
        case vs of {
         ([]) -> Prelude.Nothing;
         (:) v l ->
          case l of {
           ([]) -> Prelude.Just ((,) xs (RValSeq ((:) (VCons v tl) ([]))));
           (:) _ _ -> Prelude.Nothing}};
       FParams ident vl el0 ->
        case el0 of {
         ([]) ->
          case vs of {
           ([]) -> Prelude.Nothing;
           (:) v l ->
            case l of {
             ([]) ->
              case create_result_Interp ident ((Prelude.++) vl ((:) v ([]))) of {
               Prelude.Just p ->
                case p of {
                 (,) res _ -> Prelude.Just ((,) xs res)};
               Prelude.Nothing -> Prelude.Nothing};
             (:) _ _ -> Prelude.Nothing}};
         (:) e el ->
          case vs of {
           ([]) -> Prelude.Nothing;
           (:) v l ->
            case l of {
             ([]) -> Prelude.Just ((,) ((:) (FParams ident
              ((Prelude.++) vl ((:) v ([]))) el) xs) (RExp e));
             (:) _ _ -> Prelude.Nothing}}};
       FApp1 el ->
        case vs of {
         ([]) -> Prelude.Nothing;
         (:) v l ->
          case l of {
           ([]) -> Prelude.Just ((,) ((:) (FParams (IApp v) ([]) el) xs)
            RBox);
           (:) _ _ -> Prelude.Nothing}};
       FCallMod f el ->
        case vs of {
         ([]) -> Prelude.Nothing;
         (:) v l ->
          case l of {
           ([]) -> Prelude.Just ((,) ((:) (FCallFun v el) xs) (RExp f));
           (:) _ _ -> Prelude.Nothing}};
       FCallFun m el ->
        case vs of {
         ([]) -> Prelude.Nothing;
         (:) v l ->
          case l of {
           ([]) -> Prelude.Just ((,) ((:) (FParams (ICall m v) ([]) el) xs)
            RBox);
           (:) _ _ -> Prelude.Nothing}};
       FCase1 l0 ->
        case l0 of {
         ([]) -> Prelude.Just ((,) xs (RExc if_clause));
         (:) p l ->
          case p of {
           (,) p0 e2 ->
            case p0 of {
             (,) lp e1 ->
              case match_pattern_list lp vs of {
               Matches vs' -> Prelude.Just ((,) ((:) (FCase2 vs
                (subst (list_subst vs' idsubst) e2) l) xs) (RExp
                (subst (list_subst vs' idsubst) e1)));
               NotMatches -> Prelude.Just ((,) ((:) (FCase1 l) xs) (RValSeq
                vs));
               NotSupported -> Prelude.Nothing}}}};
       FCase2 vs' e' l ->
        case vs of {
         ([]) -> Prelude.Nothing;
         (:) v l0 ->
          case v of {
           VLit l1 ->
            case l1 of {
             Atom str ->
              case l0 of {
               ([]) ->
                case ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                       str "true" of {
                 Prelude.True -> Prelude.Just ((,) xs (RExp e'));
                 Prelude.False -> Prelude.Just ((,) ((:) (FCase1 l) xs)
                  (RValSeq vs'))};
               (:) _ _ -> Prelude.Nothing};
             Integer _ ->
              case l0 of {
               ([]) -> Prelude.Just ((,) ((:) (FCase1 l) xs) (RValSeq vs'));
               (:) _ _ -> Prelude.Nothing}};
           VTuple _ ->
            case l0 of {
             ([]) -> Prelude.Just ((,) ((:) (FCase1 l) xs) (RValSeq vs'));
             (:) _ _ -> Prelude.Nothing};
           VMap _ ->
            case l0 of {
             ([]) -> Prelude.Just ((,) ((:) (FCase1 l) xs) (RValSeq vs'));
             (:) _ _ -> Prelude.Nothing};
           _ ->
            case l0 of {
             ([]) -> Prelude.Just ((,) ((:) (FCase1 l) xs) (RValSeq vs'));
             (:) _ _ -> Prelude.Nothing}}};
       FLet l e2 ->
        case (Prelude.==) ((Data.List.genericLength) vs) l of {
         Prelude.True -> Prelude.Just ((,) xs (RExp
          (subst (list_subst vs idsubst) e2)));
         Prelude.False -> Prelude.Nothing};
       FSeq e2 ->
        case vs of {
         ([]) -> Prelude.Nothing;
         (:) _ l ->
          case l of {
           ([]) -> Prelude.Just ((,) xs (RExp e2));
           (:) _ _ -> Prelude.Nothing}};
       FTry vl1 e2 _ _ ->
        case (Prelude.==) vl1 ((Data.List.genericLength) vs) of {
         Prelude.True -> Prelude.Just ((,) xs (RExp
          (subst (list_subst vs idsubst) e2)));
         Prelude.False -> Prelude.Nothing};
       FSeg1 size0 unit0 type0 sign endian ->
        case vs of {
         ([]) -> Prelude.Nothing;
         (:) v l ->
          case l of {
           ([]) -> Prelude.Just ((,) ((:) (FSeg2 v unit0 type0 sign endian)
            xs) (RExp size0));
           (:) _ _ -> Prelude.Nothing}};
       FSeg2 v unit0 type0 _ endian ->
        case vs of {
         ([]) -> Prelude.Nothing;
         (:) vsize l ->
          case l of {
           ([]) ->
            case segment_to_bitstring v vsize unit0 type0 endian of {
             Prelude.Just r0 -> Prelude.Just ((,) xs r0);
             Prelude.Nothing -> Prelude.Nothing};
           (:) _ _ -> Prelude.Nothing}}}};
   RExc e ->
    case e of {
     (,) p details ->
      case p of {
       (,) class0 reason ->
        case fs of {
         ([]) -> Prelude.Nothing;
         (:) f xs ->
          case f of {
           FTry _ _ vl2 e3 ->
            (\fO fS n -> if n Prelude.== 0 then fO () else fS (n Prelude.- 1))
              (\_ ->
              case isPropagatable f of {
               Prelude.True -> Prelude.Just ((,) xs (RExc ((,) ((,) class0
                reason) details)));
               Prelude.False -> Prelude.Nothing})
              (\n ->
              (\fO fS n -> if n Prelude.== 0 then fO () else fS (n Prelude.- 1))
                (\_ ->
                case isPropagatable f of {
                 Prelude.True -> Prelude.Just ((,) xs (RExc ((,) ((,) class0
                  reason) details)));
                 Prelude.False -> Prelude.Nothing})
                (\n0 ->
                (\fO fS n -> if n Prelude.== 0 then fO () else fS (n Prelude.- 1))
                  (\_ ->
                  case isPropagatable f of {
                   Prelude.True -> Prelude.Just ((,) xs (RExc ((,) ((,)
                    class0 reason) details)));
                   Prelude.False -> Prelude.Nothing})
                  (\n1 ->
                  (\fO fS n -> if n Prelude.== 0 then fO () else fS (n Prelude.- 1))
                    (\_ -> Prelude.Just ((,) xs (RExp
                    (subst
                      (list_subst ((:) (exclass_to_value class0) ((:) reason
                        ((:) details ([])))) idsubst)
                      e3))))
                    (\_ ->
                    case isPropagatable f of {
                     Prelude.True -> Prelude.Just ((,) xs (RExc ((,) ((,)
                      class0 reason) details)));
                     Prelude.False -> Prelude.Nothing})
                    n1)
                  n0)
                n)
              vl2;
           _ ->
            case isPropagatable f of {
             Prelude.True -> Prelude.Just ((,) xs (RExc ((,) ((,) class0
              reason) details)));
             Prelude.False -> Prelude.Nothing}}}}};
   RBox ->
    case fs of {
     ([]) -> Prelude.Nothing;
     (:) f xs ->
      case f of {
       FParams ident vl el0 ->
        case el0 of {
         ([]) ->
          case ident of {
           IMap -> Prelude.Nothing;
           _ ->
            case create_result_Interp ident vl of {
             Prelude.Just p ->
              case p of {
               (,) res _ -> Prelude.Just ((,) xs res)};
             Prelude.Nothing -> Prelude.Nothing}};
         (:) e el ->
          case ident of {
           IMap -> Prelude.Nothing;
           _ -> Prelude.Just ((,) ((:) (FParams ident vl el) xs) (RExp e))}};
       _ -> Prelude.Nothing}}}

plsASendSExit :: PID -> Val -> Prelude.Bool -> Process -> Prelude.Maybe
                 Process
plsASendSExit _UU03b9_ v is_dead p =
  case is_dead of {
   Prelude.True ->
    case p of {
     Prelude.Left _ -> Prelude.Nothing;
     Prelude.Right links ->
      case dead_lookup _UU03b9_ links of {
       Prelude.Just reason ->
        case (Prelude.==) reason v of {
         Prelude.True -> Prelude.Just (Prelude.Right
          (dead_delete _UU03b9_ links));
         Prelude.False -> Prelude.Nothing};
       Prelude.Nothing -> Prelude.Nothing}};
   Prelude.False ->
    case p of {
     Prelude.Left l ->
      case l of {
       (,) p0 flag ->
        case p0 of {
         (,) p1 links ->
          case p1 of {
           (,) p2 mb ->
            case p2 of {
             (,) f r ->
              case f of {
               ([]) -> Prelude.Nothing;
               (:) f0 fs ->
                case f0 of {
                 FParams ident vl el ->
                  case ident of {
                   ICall m f1 ->
                    case m of {
                     VLit l0 ->
                      case l0 of {
                       Atom str_erlang ->
                        case f1 of {
                         VLit l1 ->
                          case l1 of {
                           Atom str_exit ->
                            case vl of {
                             ([]) -> Prelude.Nothing;
                             (:) v0 l2 ->
                              case v0 of {
                               VPid _UU03b9_' ->
                                case l2 of {
                                 ([]) ->
                                  case el of {
                                   ([]) ->
                                    case r of {
                                     RValSeq vs ->
                                      case vs of {
                                       ([]) -> Prelude.Nothing;
                                       (:) v' l3 ->
                                        case l3 of {
                                         ([]) ->
                                          case (Prelude.&&)
                                                 ((Prelude.&&)
                                                   ((Prelude.&&)
                                                     (((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                                       str_erlang "erlang")
                                                     (((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                                       str_exit "exit"))
                                                   ((Prelude.==) v' v))
                                                 ((Prelude.==) _UU03b9_'
                                                   _UU03b9_) of {
                                           Prelude.True -> Prelude.Just
                                            (Prelude.Left ((,) ((,) ((,) ((,)
                                            fs (RValSeq ((:) (VLit (Atom
                                            "true")) ([])))) mb) links)
                                            flag));
                                           Prelude.False -> Prelude.Nothing};
                                         (:) _ _ -> Prelude.Nothing}};
                                     _ -> Prelude.Nothing};
                                   (:) _ _ -> Prelude.Nothing};
                                 (:) _ _ -> Prelude.Nothing};
                               _ -> Prelude.Nothing}};
                           Integer _ -> Prelude.Nothing};
                         _ -> Prelude.Nothing};
                       Integer _ -> Prelude.Nothing};
                     _ -> Prelude.Nothing};
                   _ -> Prelude.Nothing};
                 _ -> Prelude.Nothing}}}}}};
     Prelude.Right _ -> Prelude.Nothing}}

processLocalStepASend :: PID -> Signal -> Process -> Prelude.Maybe Process
processLocalStepASend _UU03b9_ msg p =
  case msg of {
   SMessage v ->
    case p of {
     Prelude.Left l ->
      case l of {
       (,) p0 flag ->
        case p0 of {
         (,) p1 links ->
          case p1 of {
           (,) p2 mb ->
            case p2 of {
             (,) f r ->
              case f of {
               ([]) -> Prelude.Nothing;
               (:) f0 fs ->
                case f0 of {
                 FParams ident vl el ->
                  case ident of {
                   ICall m f1 ->
                    case m of {
                     VLit l0 ->
                      case l0 of {
                       Atom str_erlang ->
                        case f1 of {
                         VLit l1 ->
                          case l1 of {
                           Atom str_send ->
                            case vl of {
                             ([]) -> Prelude.Nothing;
                             (:) v0 l2 ->
                              case v0 of {
                               VPid _UU03b9_' ->
                                case l2 of {
                                 ([]) ->
                                  case el of {
                                   ([]) ->
                                    case r of {
                                     RValSeq vs ->
                                      case vs of {
                                       ([]) -> Prelude.Nothing;
                                       (:) v' l3 ->
                                        case l3 of {
                                         ([]) ->
                                          case (Prelude.&&)
                                                 (((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                                   str_erlang "erlang")
                                                 (((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                                   str_send "!") of {
                                           Prelude.True ->
                                            case (Prelude.&&)
                                                   ((Prelude.==) v' v)
                                                   ((Prelude.==) _UU03b9_'
                                                     _UU03b9_) of {
                                             Prelude.True -> Prelude.Just
                                              (Prelude.Left ((,) ((,) ((,)
                                              ((,) fs (RValSeq ((:) v ([]))))
                                              mb) links) flag));
                                             Prelude.False -> Prelude.Nothing};
                                           Prelude.False -> Prelude.Nothing};
                                         (:) _ _ -> Prelude.Nothing}};
                                     _ -> Prelude.Nothing};
                                   (:) _ _ -> Prelude.Nothing};
                                 (:) _ _ -> Prelude.Nothing};
                               _ -> Prelude.Nothing}};
                           Integer _ -> Prelude.Nothing};
                         _ -> Prelude.Nothing};
                       Integer _ -> Prelude.Nothing};
                     _ -> Prelude.Nothing};
                   _ -> Prelude.Nothing};
                 _ -> Prelude.Nothing}}}}}};
     Prelude.Right _ -> Prelude.Nothing};
   SExit v is_dead -> plsASendSExit _UU03b9_ v is_dead p;
   SLink ->
    case p of {
     Prelude.Left l ->
      case l of {
       (,) p0 flag ->
        case p0 of {
         (,) p1 links ->
          case p1 of {
           (,) p2 mb ->
            case p2 of {
             (,) f r ->
              case f of {
               ([]) -> Prelude.Nothing;
               (:) f0 fs ->
                case f0 of {
                 FParams ident vl el ->
                  case ident of {
                   ICall m f1 ->
                    case m of {
                     VLit l0 ->
                      case l0 of {
                       Atom str_erlang ->
                        case f1 of {
                         VLit l1 ->
                          case l1 of {
                           Atom str_link ->
                            case vl of {
                             ([]) ->
                              case el of {
                               ([]) ->
                                case r of {
                                 RValSeq vs ->
                                  case vs of {
                                   ([]) -> Prelude.Nothing;
                                   (:) v l2 ->
                                    case v of {
                                     VPid _UU03b9_' ->
                                      case l2 of {
                                       ([]) ->
                                        case (Prelude.&&)
                                               (((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                                 str_erlang "erlang")
                                               (((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                                 str_link "link") of {
                                         Prelude.True ->
                                          case (Prelude.==) _UU03b9_'
                                                 _UU03b9_ of {
                                           Prelude.True -> Prelude.Just
                                            (Prelude.Left ((,) ((,) ((,) ((,)
                                            fs (RValSeq ((:) (VLit (Atom
                                            "true")) ([])))) mb)
                                            (pids_insert _UU03b9_ links))
                                            flag));
                                           Prelude.False -> Prelude.Nothing};
                                         Prelude.False -> Prelude.Nothing};
                                       (:) _ _ -> Prelude.Nothing};
                                     _ -> Prelude.Nothing}};
                                 _ -> Prelude.Nothing};
                               (:) _ _ -> Prelude.Nothing};
                             (:) _ _ -> Prelude.Nothing};
                           Integer _ -> Prelude.Nothing};
                         _ -> Prelude.Nothing};
                       Integer _ -> Prelude.Nothing};
                     _ -> Prelude.Nothing};
                   _ -> Prelude.Nothing};
                 _ -> Prelude.Nothing}}}}}};
     Prelude.Right _ -> Prelude.Nothing};
   SUnlink ->
    case p of {
     Prelude.Left l ->
      case l of {
       (,) p0 flag ->
        case p0 of {
         (,) p1 links ->
          case p1 of {
           (,) p2 mb ->
            case p2 of {
             (,) f r ->
              case f of {
               ([]) -> Prelude.Nothing;
               (:) f0 fs ->
                case f0 of {
                 FParams ident vl el ->
                  case ident of {
                   ICall m f1 ->
                    case m of {
                     VLit l0 ->
                      case l0 of {
                       Atom str_erlang ->
                        case f1 of {
                         VLit l1 ->
                          case l1 of {
                           Atom str_unlink ->
                            case vl of {
                             ([]) ->
                              case el of {
                               ([]) ->
                                case r of {
                                 RValSeq vs ->
                                  case vs of {
                                   ([]) -> Prelude.Nothing;
                                   (:) v l2 ->
                                    case v of {
                                     VPid _UU03b9_' ->
                                      case l2 of {
                                       ([]) ->
                                        case (Prelude.&&)
                                               (((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                                 str_erlang "erlang")
                                               (((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                                 str_unlink "unlink") of {
                                         Prelude.True ->
                                          case (Prelude.==) _UU03b9_'
                                                 _UU03b9_ of {
                                           Prelude.True -> Prelude.Just
                                            (Prelude.Left ((,) ((,) ((,) ((,)
                                            fs (RValSeq ((:) (VLit (Atom
                                            "true")) ([])))) mb)
                                            (pids_delete _UU03b9_ links))
                                            flag));
                                           Prelude.False -> Prelude.Nothing};
                                         Prelude.False -> Prelude.Nothing};
                                       (:) _ _ -> Prelude.Nothing};
                                     _ -> Prelude.Nothing}};
                                 _ -> Prelude.Nothing};
                               (:) _ _ -> Prelude.Nothing};
                             (:) _ _ -> Prelude.Nothing};
                           Integer _ -> Prelude.Nothing};
                         _ -> Prelude.Nothing};
                       Integer _ -> Prelude.Nothing};
                     _ -> Prelude.Nothing};
                   _ -> Prelude.Nothing};
                 _ -> Prelude.Nothing}}}}}};
     Prelude.Right _ -> Prelude.Nothing}}

plsAArriveSExit :: PID -> PID -> Val -> Prelude.Bool -> Process ->
                   Prelude.Maybe Process
plsAArriveSExit source dest reason b p =
  case p of {
   Prelude.Left l ->
    case l of {
     (,) p0 flag ->
      case p0 of {
       (,) p1 links ->
        case p1 of {
         (,) p2 mb ->
          case flag of {
           Prelude.True ->
            case b of {
             Prelude.True ->
              case pids_member source links of {
               Prelude.True -> Prelude.Just (Prelude.Left ((,) ((,) ((,) p2
                (mailboxPush mb (VTuple ((:) (VLit (Atom "EXIT")) ((:) (VPid
                  source) ((:) reason ([])))))))
                links) Prelude.True));
               Prelude.False ->
                case (Prelude.==) dest source of {
                 Prelude.True -> Prelude.Nothing;
                 Prelude.False -> Prelude.Just p}};
             Prelude.False ->
              case (Prelude.==) reason (VLit (Atom "kill")) of {
               Prelude.True -> Prelude.Just (Prelude.Right
                (pids_set_to_map (VLit (Atom "killed")) links));
               Prelude.False -> Prelude.Just (Prelude.Left ((,) ((,) ((,) p2
                (mailboxPush mb (VTuple ((:) (VLit (Atom "EXIT")) ((:) (VPid
                  source) ((:) reason ([])))))))
                links) Prelude.True))}};
           Prelude.False ->
            case (Prelude.==) dest source of {
             Prelude.True ->
              case b of {
               Prelude.True ->
                case (Prelude.==) reason (VLit (Atom "normal")) of {
                 Prelude.True -> Prelude.Just (Prelude.Right
                  (pids_set_to_map (VLit (Atom "normal")) links));
                 Prelude.False ->
                  case pids_member source links of {
                   Prelude.True -> Prelude.Just (Prelude.Right
                    (pids_set_to_map reason links));
                   Prelude.False -> Prelude.Nothing}};
               Prelude.False ->
                case (Prelude.==) reason (VLit (Atom "kill")) of {
                 Prelude.True -> Prelude.Just (Prelude.Right
                  (pids_set_to_map (VLit (Atom "killed")) links));
                 Prelude.False -> Prelude.Just (Prelude.Right
                  (pids_set_to_map reason links))}};
             Prelude.False ->
              case b of {
               Prelude.True ->
                case (Prelude.==) reason (VLit (Atom "normal")) of {
                 Prelude.True -> Prelude.Just p;
                 Prelude.False ->
                  case pids_member source links of {
                   Prelude.True -> Prelude.Just (Prelude.Right
                    (pids_set_to_map reason links));
                   Prelude.False -> Prelude.Just p}};
               Prelude.False ->
                case (Prelude.==) reason (VLit (Atom "normal")) of {
                 Prelude.True -> Prelude.Just p;
                 Prelude.False ->
                  case (Prelude.==) reason (VLit (Atom "kill")) of {
                   Prelude.True -> Prelude.Just (Prelude.Right
                    (pids_set_to_map (VLit (Atom "killed")) links));
                   Prelude.False -> Prelude.Just (Prelude.Right
                    (pids_set_to_map reason links))}}}}}}}};
   Prelude.Right _ -> Prelude.Nothing}

processLocalStepAArrive :: PID -> PID -> Signal -> Process -> Prelude.Maybe
                           Process
processLocalStepAArrive source dest msg p =
  case msg of {
   SMessage v ->
    case p of {
     Prelude.Left l ->
      case l of {
       (,) p0 flag ->
        case p0 of {
         (,) p1 links ->
          case p1 of {
           (,) p2 mb -> Prelude.Just (Prelude.Left ((,) ((,) ((,) p2
            (mailboxPush mb v)) links) flag))}}};
     Prelude.Right _ -> Prelude.Nothing};
   SExit reason b -> plsAArriveSExit source dest reason b p;
   SLink ->
    case p of {
     Prelude.Left l ->
      case l of {
       (,) p0 flag ->
        case p0 of {
         (,) p1 links -> Prelude.Just (Prelude.Left ((,) ((,) p1
          (pids_insert source links)) flag))}};
     Prelude.Right _ -> Prelude.Nothing};
   SUnlink ->
    case p of {
     Prelude.Left l ->
      case l of {
       (,) p0 flag ->
        case p0 of {
         (,) p1 links -> Prelude.Just (Prelude.Left ((,) ((,) p1
          (pids_delete source links)) flag))}};
     Prelude.Right _ -> Prelude.Nothing}}

processLocalStepASelf :: PID -> Process -> Prelude.Maybe Process
processLocalStepASelf _UU03b9_ p =
  case p of {
   Prelude.Left l ->
    case l of {
     (,) p0 flag ->
      case p0 of {
       (,) p1 links ->
        case p1 of {
         (,) p2 mb ->
          case p2 of {
           (,) f r ->
            case f of {
             ([]) -> Prelude.Nothing;
             (:) f0 fs ->
              case f0 of {
               FParams ident vl el ->
                case ident of {
                 ICall m f1 ->
                  case m of {
                   VLit l0 ->
                    case l0 of {
                     Atom str_erlang ->
                      case f1 of {
                       VLit l1 ->
                        case l1 of {
                         Atom str_self ->
                          case vl of {
                           ([]) ->
                            case el of {
                             ([]) ->
                              case r of {
                               RBox ->
                                case (Prelude.&&)
                                       (((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                         str_erlang "erlang")
                                       (((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                         str_self "self") of {
                                 Prelude.True -> Prelude.Just (Prelude.Left
                                  ((,) ((,) ((,) ((,) fs (RValSeq ((:) (VPid
                                  _UU03b9_) ([])))) mb) links) flag));
                                 Prelude.False -> Prelude.Nothing};
                               _ -> Prelude.Nothing};
                             (:) _ _ -> Prelude.Nothing};
                           (:) _ _ -> Prelude.Nothing};
                         Integer _ -> Prelude.Nothing};
                       _ -> Prelude.Nothing};
                     Integer _ -> Prelude.Nothing};
                   _ -> Prelude.Nothing};
                 _ -> Prelude.Nothing};
               _ -> Prelude.Nothing}}}}}};
   Prelude.Right _ -> Prelude.Nothing}

plsASpawnSpawn :: PID -> (([])
                  ((,) ((,) Prelude.Integer Prelude.Integer) Exp)) ->
                  Prelude.Integer -> Prelude.Integer -> Exp -> Val -> Process
                  -> Prelude.Maybe Process
plsASpawnSpawn _UU03b9_ ext id0 vars e l p =
  case p of {
   Prelude.Left l0 ->
    case l0 of {
     (,) p0 flag ->
      case p0 of {
       (,) p1 links ->
        case p1 of {
         (,) p2 mb ->
          case p2 of {
           (,) f r ->
            case f of {
             ([]) -> Prelude.Nothing;
             (:) f0 fs ->
              case f0 of {
               FParams ident vl el ->
                case ident of {
                 ICall m f1 ->
                  case m of {
                   VLit l1 ->
                    case l1 of {
                     Atom str_erlang ->
                      case f1 of {
                       VLit l2 ->
                        case l2 of {
                         Atom str_spawn ->
                          case vl of {
                           ([]) -> Prelude.Nothing;
                           (:) lv l3 ->
                            case l3 of {
                             ([]) ->
                              case el of {
                               ([]) ->
                                case r of {
                                 RValSeq vs ->
                                  case vs of {
                                   ([]) -> Prelude.Nothing;
                                   (:) l' l4 ->
                                    case l4 of {
                                     ([]) ->
                                      case (Prelude.&&)
                                             (((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                               str_erlang "erlang")
                                             (((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                               str_spawn "spawn") of {
                                       Prelude.True ->
                                        case (Prelude.&&)
                                               ((Prelude.==) lv (VClos ext
                                                 id0 vars e))
                                               ((Prelude.==) l' l) of {
                                         Prelude.True -> Prelude.Just
                                          (Prelude.Left ((,) ((,) ((,) ((,)
                                          fs (RValSeq ((:) (VPid _UU03b9_)
                                          ([])))) mb) links) flag));
                                         Prelude.False -> Prelude.Nothing};
                                       Prelude.False -> Prelude.Nothing};
                                     (:) _ _ -> Prelude.Nothing}};
                                 _ -> Prelude.Nothing};
                               (:) _ _ -> Prelude.Nothing};
                             (:) _ _ -> Prelude.Nothing}};
                         Integer _ -> Prelude.Nothing};
                       _ -> Prelude.Nothing};
                     Integer _ -> Prelude.Nothing};
                   _ -> Prelude.Nothing};
                 _ -> Prelude.Nothing};
               _ -> Prelude.Nothing}}}}}};
   Prelude.Right _ -> Prelude.Nothing}

plsASpawnSpawnLink :: PID -> (([])
                      ((,) ((,) Prelude.Integer Prelude.Integer) Exp)) ->
                      Prelude.Integer -> Prelude.Integer -> Exp -> Val ->
                      Process -> Prelude.Maybe Process
plsASpawnSpawnLink _UU03b9_ ext id0 vars e l p =
  case p of {
   Prelude.Left l0 ->
    case l0 of {
     (,) p0 flag ->
      case p0 of {
       (,) p1 links ->
        case p1 of {
         (,) p2 mb ->
          case p2 of {
           (,) f r ->
            case f of {
             ([]) -> Prelude.Nothing;
             (:) f0 fs ->
              case f0 of {
               FParams ident vl el ->
                case ident of {
                 ICall m f1 ->
                  case m of {
                   VLit l1 ->
                    case l1 of {
                     Atom str_erlang ->
                      case f1 of {
                       VLit l2 ->
                        case l2 of {
                         Atom str_spawn_link ->
                          case vl of {
                           ([]) -> Prelude.Nothing;
                           (:) lv l3 ->
                            case l3 of {
                             ([]) ->
                              case el of {
                               ([]) ->
                                case r of {
                                 RValSeq vs ->
                                  case vs of {
                                   ([]) -> Prelude.Nothing;
                                   (:) l' l4 ->
                                    case l4 of {
                                     ([]) ->
                                      case (Prelude.&&)
                                             (((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                               str_erlang "erlang")
                                             (((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                               str_spawn_link "spawn_link") of {
                                       Prelude.True ->
                                        case (Prelude.&&)
                                               ((Prelude.==) lv (VClos ext
                                                 id0 vars e))
                                               ((Prelude.==) l' l) of {
                                         Prelude.True -> Prelude.Just
                                          (Prelude.Left ((,) ((,) ((,) ((,)
                                          fs (RValSeq ((:) (VPid _UU03b9_)
                                          ([])))) mb)
                                          (pids_insert _UU03b9_ links))
                                          flag));
                                         Prelude.False -> Prelude.Nothing};
                                       Prelude.False -> Prelude.Nothing};
                                     (:) _ _ -> Prelude.Nothing}};
                                 _ -> Prelude.Nothing};
                               (:) _ _ -> Prelude.Nothing};
                             (:) _ _ -> Prelude.Nothing}};
                         Integer _ -> Prelude.Nothing};
                       _ -> Prelude.Nothing};
                     Integer _ -> Prelude.Nothing};
                   _ -> Prelude.Nothing};
                 _ -> Prelude.Nothing};
               _ -> Prelude.Nothing}}}}}};
   Prelude.Right _ -> Prelude.Nothing}

processLocalStepASpawn :: PID -> (([])
                          ((,) ((,) Prelude.Integer Prelude.Integer) Exp)) ->
                          Prelude.Integer -> Prelude.Integer -> Exp -> Val ->
                          Prelude.Bool -> Process -> Prelude.Maybe Process
processLocalStepASpawn _UU03b9_ ext id0 vars e l l_flag p =
  case len l of {
   Prelude.Just vars' ->
    case (Prelude.==) vars' vars of {
     Prelude.True ->
      case l_flag of {
       Prelude.True -> plsASpawnSpawnLink _UU03b9_ ext id0 vars e l p;
       Prelude.False -> plsASpawnSpawn _UU03b9_ ext id0 vars e l p};
     Prelude.False -> Prelude.Nothing};
   Prelude.Nothing -> Prelude.Nothing}

processLocalStepTau :: Process -> Prelude.Maybe Process
processLocalStepTau p =
  case p of {
   Prelude.Left l ->
    case l of {
     (,) p0 flag ->
      case p0 of {
       (,) p1 links ->
        case p1 of {
         (,) p2 mb ->
          case p2 of {
           (,) fs e ->
            case sequentialStepFunc fs e of {
             Prelude.Just p3 -> Prelude.Just (Prelude.Left ((,) ((,) ((,) p3
              mb) links) flag));
             Prelude.Nothing ->
              case fs of {
               ([]) -> Prelude.Nothing;
               (:) f fs' ->
                case f of {
                 FParams ident vl el ->
                  case ident of {
                   ICall m f0 ->
                    case m of {
                     VLit l0 ->
                      case l0 of {
                       Atom str_erlang ->
                        case f0 of {
                         VLit l1 ->
                          case l1 of {
                           Atom str_process_flag ->
                            case vl of {
                             ([]) -> Prelude.Nothing;
                             (:) v l2 ->
                              case v of {
                               VLit l3 ->
                                case l3 of {
                                 Atom str_trap_exit ->
                                  case l2 of {
                                   ([]) ->
                                    case el of {
                                     ([]) ->
                                      case (Prelude.&&)
                                             ((Prelude.&&)
                                               (((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                                 str_erlang "erlang")
                                               (((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                                 str_process_flag
                                                 "process_flag"))
                                             (((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                               str_trap_exit "trap_exit") of {
                                       Prelude.True ->
                                        case e of {
                                         RValSeq vs ->
                                          case vs of {
                                           ([]) -> Prelude.Nothing;
                                           (:) v0 l4 ->
                                            case l4 of {
                                             ([]) ->
                                              case bool_from_lit v0 of {
                                               Prelude.Just _ ->
                                                Prelude.Nothing;
                                               Prelude.Nothing ->
                                                Prelude.Just (Prelude.Left
                                                ((,) ((,) ((,) ((,) fs' (RExc
                                                (badarg v0))) mb) links)
                                                flag))};
                                             (:) _ _ -> Prelude.Nothing}};
                                         _ -> Prelude.Nothing};
                                       Prelude.False -> Prelude.Nothing};
                                     (:) _ _ -> Prelude.Nothing};
                                   (:) _ _ -> Prelude.Nothing};
                                 Integer _ -> Prelude.Nothing};
                               _ -> Prelude.Nothing}};
                           Integer _ -> Prelude.Nothing};
                         _ -> Prelude.Nothing};
                       Integer _ -> Prelude.Nothing};
                     _ -> Prelude.Nothing};
                   IPrimOp str_primop ->
                    case vl of {
                     ([]) ->
                      case el of {
                       ([]) ->
                        case ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                               str_primop "recv_peek_message" of {
                         Prelude.True ->
                          case e of {
                           RBox ->
                            case peekMessage mb of {
                             Prelude.Just msg -> Prelude.Just (Prelude.Left
                              ((,) ((,) ((,) ((,) fs' (RValSeq ((:) (VLit
                              (Atom "true")) ((:) msg ([]))))) mb) links)
                              flag));
                             Prelude.Nothing -> Prelude.Nothing};
                           _ -> Prelude.Nothing};
                         Prelude.False ->
                          case ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                 str_primop "recv_next" of {
                           Prelude.True ->
                            case e of {
                             RBox ->
                              case recvNext mb of {
                               Prelude.Just mb' -> Prelude.Just (Prelude.Left
                                ((,) ((,) ((,) ((,) fs' (RValSeq ((:) (VLit
                                (Atom "ok")) ([])))) mb') links) flag));
                               Prelude.Nothing -> Prelude.Nothing};
                             _ -> Prelude.Nothing};
                           Prelude.False ->
                            case ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                   str_primop "remove_message" of {
                             Prelude.True ->
                              case e of {
                               RBox ->
                                case removeMessage mb of {
                                 Prelude.Just mb' -> Prelude.Just
                                  (Prelude.Left ((,) ((,) ((,) ((,) fs'
                                  (RValSeq ((:) (VLit (Atom "ok")) ([]))))
                                  mb') links) flag));
                                 Prelude.Nothing -> Prelude.Nothing};
                               _ -> Prelude.Nothing};
                             Prelude.False ->
                              case ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                     str_primop "recv_wait_timeout" of {
                               Prelude.True ->
                                case e of {
                                 RValSeq vs ->
                                  case vs of {
                                   ([]) -> Prelude.Nothing;
                                   (:) v l0 ->
                                    case l0 of {
                                     ([]) ->
                                      case v of {
                                       VLit l1 ->
                                        case l1 of {
                                         Atom str_infinity ->
                                          case ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                                 str_infinity "infinity" of {
                                           Prelude.True ->
                                            case mb of {
                                             (,) oldmb l2 ->
                                              case l2 of {
                                               ([]) -> Prelude.Nothing;
                                               (:) msg newmb -> Prelude.Just
                                                (Prelude.Left ((,) ((,) ((,)
                                                ((,) fs' (RValSeq ((:) (VLit
                                                (Atom "false")) ([])))) ((,)
                                                oldmb ((:) msg newmb)))
                                                links) flag))}};
                                           Prelude.False -> Prelude.Just
                                            (Prelude.Left ((,) ((,) ((,) ((,)
                                            fs' (RExc (timeout_value v))) mb)
                                            links) flag))};
                                         Integer x ->
                                          (\fO fP fN n -> if n Prelude.== 0 then fO () else
                   if n Prelude.> 0 then fP n else
                   fN (Prelude.negate n))
                                            (\_ -> Prelude.Just (Prelude.Left
                                            ((,) ((,) ((,) ((,) fs' (RValSeq
                                            ((:) (VLit (Atom "true")) ([]))))
                                            mb) links) flag)))
                                            (\_ -> Prelude.Just (Prelude.Left
                                            ((,) ((,) ((,) ((,) fs' (RExc
                                            (timeout_value v))) mb) links)
                                            flag)))
                                            (\_ -> Prelude.Just (Prelude.Left
                                            ((,) ((,) ((,) ((,) fs' (RExc
                                            (timeout_value v))) mb) links)
                                            flag)))
                                            x};
                                       _ -> Prelude.Just (Prelude.Left ((,)
                                        ((,) ((,) ((,) fs' (RExc
                                        (timeout_value v))) mb) links) flag))};
                                     (:) _ _ -> Prelude.Nothing}};
                                 _ -> Prelude.Nothing};
                               Prelude.False -> Prelude.Nothing}}}};
                       (:) _ _ -> Prelude.Nothing};
                     (:) _ _ -> Prelude.Nothing};
                   _ -> Prelude.Nothing};
                 _ -> Prelude.Nothing}}}}}}};
   Prelude.Right _ -> Prelude.Nothing}

processLocalStepEps :: Process -> Prelude.Maybe Process
processLocalStepEps p =
  case p of {
   Prelude.Left l ->
    case l of {
     (,) p0 flag ->
      case p0 of {
       (,) p1 links ->
        case p1 of {
         (,) p2 mb ->
          case p2 of {
           (,) f e ->
            case f of {
             ([]) ->
              case e of {
               RValSeq vs ->
                case vs of {
                 ([]) -> Prelude.Nothing;
                 (:) _ l0 ->
                  case l0 of {
                   ([]) -> Prelude.Just (Prelude.Right
                    (pids_set_to_map (VLit (Atom "normal")) links));
                   (:) _ _ -> Prelude.Nothing}};
               RExc exc -> Prelude.Just (Prelude.Right
                (pids_set_to_map (make_exit_signal exc) links));
               _ -> Prelude.Nothing};
             (:) f0 fs ->
              case f0 of {
               FParams ident vl el ->
                case el of {
                 ([]) ->
                  case ident of {
                   ICall m f1 ->
                    case m of {
                     VLit l0 ->
                      case l0 of {
                       Atom str_erlang ->
                        case f1 of {
                         VLit l1 ->
                          case l1 of {
                           Atom str_process_flag ->
                            case (Prelude.&&)
                                   (((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                     str_erlang "erlang")
                                   (((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                     str_process_flag "process_flag") of {
                             Prelude.True ->
                              case vl of {
                               ([]) -> Prelude.Nothing;
                               (:) v l2 ->
                                case v of {
                                 VLit l3 ->
                                  case l3 of {
                                   Atom str_trap_exit ->
                                    case l2 of {
                                     ([]) ->
                                      case ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                             str_trap_exit "trap_exit" of {
                                       Prelude.True ->
                                        case e of {
                                         RValSeq vs ->
                                          case vs of {
                                           ([]) -> Prelude.Nothing;
                                           (:) v0 l4 ->
                                            case l4 of {
                                             ([]) ->
                                              case bool_from_lit v0 of {
                                               Prelude.Just y -> Prelude.Just
                                                (Prelude.Left ((,) ((,) ((,)
                                                ((,) fs (RValSeq ((:)
                                                (lit_from_bool flag) ([]))))
                                                mb) links) y));
                                               Prelude.Nothing ->
                                                Prelude.Nothing};
                                             (:) _ _ -> Prelude.Nothing}};
                                         _ -> Prelude.Nothing};
                                       Prelude.False -> Prelude.Nothing};
                                     (:) _ _ -> Prelude.Nothing};
                                   Integer _ -> Prelude.Nothing};
                                 _ -> Prelude.Nothing}};
                             Prelude.False -> Prelude.Nothing};
                           Integer _ -> Prelude.Nothing};
                         _ -> Prelude.Nothing};
                       Integer _ -> Prelude.Nothing};
                     _ -> Prelude.Nothing};
                   IPrimOp str_recv_peek_message ->
                    case ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                           str_recv_peek_message "recv_peek_message" of {
                     Prelude.True ->
                      case vl of {
                       ([]) ->
                        case e of {
                         RBox ->
                          case peekMessage mb of {
                           Prelude.Just _ -> Prelude.Nothing;
                           Prelude.Nothing -> Prelude.Just (Prelude.Left ((,)
                            ((,) ((,) ((,) fs (RValSeq ((:) (VLit (Atom
                            "false")) ((:) errorVal ([]))))) mb) links)
                            flag))};
                         _ -> Prelude.Nothing};
                       (:) _ _ -> Prelude.Nothing};
                     Prelude.False -> Prelude.Nothing};
                   _ -> Prelude.Nothing};
                 (:) _ _ -> Prelude.Nothing};
               _ -> Prelude.Nothing}}}}}};
   Prelude.Right _ -> Prelude.Nothing}

processLocalStepFunc :: Process -> Action -> Prelude.Maybe Process
processLocalStepFunc p a =
  case a of {
   ASend _ _UU03b9_ msg -> processLocalStepASend _UU03b9_ msg p;
   AArrive source dest msg -> processLocalStepAArrive source dest msg p;
   ASelf _UU03b9_ -> processLocalStepASelf _UU03b9_ p;
   ASpawn _UU03b9_ t1 l l_flag ->
    case t1 of {
     VClos ext id0 vars e ->
      processLocalStepASpawn _UU03b9_ ext id0 vars e l l_flag p;
     _ -> Prelude.Nothing};
   Coq__UU03c4_ -> processLocalStepTau p;
   Coq__UU03b5_ -> processLocalStepEps p}

interProcessStepFunc :: Node -> Action -> PID -> Prelude.Maybe Node
interProcessStepFunc pat a pid =
  case pat of {
   (,) eth prs ->
    case pool_lookup pid prs of {
     Prelude.Just p ->
      case a of {
       ASend sourcePID destPID sig ->
        case (Prelude.==) sourcePID pid of {
         Prelude.True ->
          case processLocalStepFunc p a of {
           Prelude.Just p' -> Prelude.Just ((,)
            (etherAdd_Interp sourcePID destPID sig eth)
            (pool_insert pid p' prs));
           Prelude.Nothing -> Prelude.Nothing};
         Prelude.False -> Prelude.Nothing};
       AArrive sourcePID destPID sig ->
        case (Prelude.==) destPID pid of {
         Prelude.True ->
          case etherPop_Interp sourcePID destPID eth of {
           Prelude.Just p0 ->
            case p0 of {
             (,) t eth' ->
              case (Prelude.==) sig t of {
               Prelude.True ->
                case processLocalStepFunc p a of {
                 Prelude.Just p' -> Prelude.Just ((,) eth'
                  (pool_insert pid p' prs));
                 Prelude.Nothing -> Prelude.Nothing};
               Prelude.False -> Prelude.Nothing}};
           Prelude.Nothing -> Prelude.Nothing};
         Prelude.False -> Prelude.Nothing};
       ASelf selfPID ->
        case (Prelude.==) selfPID pid of {
         Prelude.True ->
          case processLocalStepFunc p a of {
           Prelude.Just p' -> Prelude.Just ((,) eth (pool_insert pid p' prs));
           Prelude.Nothing -> Prelude.Nothing};
         Prelude.False -> Prelude.Nothing};
       ASpawn freshPID v1 v2 link_flag ->
        case mk_list v2 of {
         Prelude.Just l ->
          case (Prelude.||) (usedInPool_Interp freshPID prs)
                 (usedInEther_Interp freshPID eth) of {
           Prelude.True -> Prelude.Nothing;
           Prelude.False ->
            case create_result_Interp (IApp v1) l of {
             Prelude.Just p0 ->
              case p0 of {
               (,) r _ ->
                case processLocalStepFunc p a of {
                 Prelude.Just p' -> Prelude.Just ((,) eth
                  (pool_insert freshPID (Prelude.Left ((,) ((,) ((,) ((,)
                    ([]) r) emptyBox)
                    (case link_flag of {
                      Prelude.True -> pids_singleton pid;
                      Prelude.False -> pids_empty}))
                    Prelude.False)) (pool_insert pid p' prs)));
                 Prelude.Nothing -> Prelude.Nothing}};
             Prelude.Nothing -> Prelude.Nothing}};
         Prelude.Nothing -> Prelude.Nothing};
       _ ->
        case processLocalStepFunc p a of {
         Prelude.Just p' -> Prelude.Just ((,) eth (pool_insert pid p' prs));
         Prelude.Nothing -> Prelude.Nothing}};
     Prelude.Nothing -> Prelude.Nothing}}

nonArrivalAction :: LiveProcess -> PID -> PID -> Action
nonArrivalAction pat selfPID freshPID =
  case pat of {
   (,) p _ ->
    case p of {
     (,) p0 _ ->
      case p0 of {
       (,) p1 mb ->
        case p1 of {
         (,) fs e ->
          case fs of {
           ([]) ->
            case e of {
             RValSeq vs ->
              case vs of {
               ([]) -> Coq__UU03c4_;
               (:) _ l ->
                case l of {
                 ([]) -> Coq__UU03b5_;
                 (:) _ _ -> Coq__UU03c4_}};
             RExc _ -> Coq__UU03b5_;
             _ -> Coq__UU03c4_};
           (:) f _ ->
            case f of {
             FParams ident lval el ->
              case el of {
               ([]) ->
                case ident of {
                 ICall m f0 ->
                  case m of {
                   VLit l ->
                    case l of {
                     Atom str_erlang ->
                      case f0 of {
                       VLit l0 ->
                        case l0 of {
                         Atom fn ->
                          case ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                 str_erlang "erlang" of {
                           Prelude.True ->
                            case ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                   fn "!" of {
                             Prelude.True ->
                              case lval of {
                               ([]) -> Coq__UU03c4_;
                               (:) v l1 ->
                                case v of {
                                 VPid destPID ->
                                  case l1 of {
                                   ([]) ->
                                    case e of {
                                     RValSeq vs ->
                                      case vs of {
                                       ([]) -> Coq__UU03c4_;
                                       (:) v0 l2 ->
                                        case l2 of {
                                         ([]) -> ASend selfPID destPID
                                          (SMessage v0);
                                         (:) _ _ -> Coq__UU03c4_}};
                                     _ -> Coq__UU03c4_};
                                   (:) _ _ -> Coq__UU03c4_};
                                 _ -> Coq__UU03c4_}};
                             Prelude.False ->
                              case ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                     fn "exit" of {
                               Prelude.True ->
                                case lval of {
                                 ([]) -> Coq__UU03c4_;
                                 (:) v l1 ->
                                  case v of {
                                   VPid destPID ->
                                    case l1 of {
                                     ([]) ->
                                      case e of {
                                       RValSeq vs ->
                                        case vs of {
                                         ([]) -> Coq__UU03c4_;
                                         (:) v0 l2 ->
                                          case l2 of {
                                           ([]) -> ASend selfPID destPID
                                            (SExit v0 Prelude.False);
                                           (:) _ _ -> Coq__UU03c4_}};
                                       _ -> Coq__UU03c4_};
                                     (:) _ _ -> Coq__UU03c4_};
                                   _ -> Coq__UU03c4_}};
                               Prelude.False ->
                                case ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                       fn "link" of {
                                 Prelude.True ->
                                  case lval of {
                                   ([]) ->
                                    case e of {
                                     RValSeq vs ->
                                      case vs of {
                                       ([]) -> Coq__UU03c4_;
                                       (:) v l1 ->
                                        case v of {
                                         VPid destPID ->
                                          case l1 of {
                                           ([]) -> ASend selfPID destPID
                                            SLink;
                                           (:) _ _ -> Coq__UU03c4_};
                                         _ -> Coq__UU03c4_}};
                                     _ -> Coq__UU03c4_};
                                   (:) _ _ -> Coq__UU03c4_};
                                 Prelude.False ->
                                  case ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                         fn "unlink" of {
                                   Prelude.True ->
                                    case lval of {
                                     ([]) ->
                                      case e of {
                                       RValSeq vs ->
                                        case vs of {
                                         ([]) -> Coq__UU03c4_;
                                         (:) v l1 ->
                                          case v of {
                                           VPid destPID ->
                                            case l1 of {
                                             ([]) -> ASend selfPID destPID
                                              SUnlink;
                                             (:) _ _ -> Coq__UU03c4_};
                                           _ -> Coq__UU03c4_}};
                                       _ -> Coq__UU03c4_};
                                     (:) _ _ -> Coq__UU03c4_};
                                   Prelude.False ->
                                    case ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                           fn "self" of {
                                     Prelude.True ->
                                      case lval of {
                                       ([]) ->
                                        case e of {
                                         RBox -> ASelf selfPID;
                                         _ -> Coq__UU03c4_};
                                       (:) _ _ -> Coq__UU03c4_};
                                     Prelude.False ->
                                      case ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                             fn "spawn" of {
                                       Prelude.True ->
                                        case lval of {
                                         ([]) -> Coq__UU03c4_;
                                         (:) v l1 ->
                                          case v of {
                                           VClos ext id0 vars e' ->
                                            case l1 of {
                                             ([]) ->
                                              case e of {
                                               RValSeq vs ->
                                                case vs of {
                                                 ([]) -> Coq__UU03c4_;
                                                 (:) l2 l3 ->
                                                  case l3 of {
                                                   ([]) -> ASpawn freshPID
                                                    (VClos ext id0 vars e')
                                                    l2 Prelude.False;
                                                   (:) _ _ -> Coq__UU03c4_}};
                                               _ -> Coq__UU03c4_};
                                             (:) _ _ -> Coq__UU03c4_};
                                           _ -> Coq__UU03c4_}};
                                       Prelude.False ->
                                        case ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                               fn "spawn_link" of {
                                         Prelude.True ->
                                          case lval of {
                                           ([]) -> Coq__UU03c4_;
                                           (:) v l1 ->
                                            case v of {
                                             VClos ext id0 vars e' ->
                                              case l1 of {
                                               ([]) ->
                                                case e of {
                                                 RValSeq vs ->
                                                  case vs of {
                                                   ([]) -> Coq__UU03c4_;
                                                   (:) l2 l3 ->
                                                    case l3 of {
                                                     ([]) -> ASpawn freshPID
                                                      (VClos ext id0 vars e')
                                                      l2 Prelude.True;
                                                     (:) _ _ -> Coq__UU03c4_}};
                                                 _ -> Coq__UU03c4_};
                                               (:) _ _ -> Coq__UU03c4_};
                                             _ -> Coq__UU03c4_}};
                                         Prelude.False ->
                                          case ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                                 fn "process_flag" of {
                                           Prelude.True ->
                                            case lval of {
                                             ([]) -> Coq__UU03c4_;
                                             (:) v l1 ->
                                              case v of {
                                               VLit l2 ->
                                                case l2 of {
                                                 Atom str_trap_exit ->
                                                  case l1 of {
                                                   ([]) ->
                                                    case ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                                                           str_trap_exit
                                                           "trap_exit" of {
                                                     Prelude.True ->
                                                      case e of {
                                                       RValSeq vs ->
                                                        case vs of {
                                                         ([]) -> Coq__UU03c4_;
                                                         (:) v0 l3 ->
                                                          case l3 of {
                                                           ([]) ->
                                                            case bool_from_lit
                                                                   v0 of {
                                                             Prelude.Just _ ->
                                                              Coq__UU03b5_;
                                                             Prelude.Nothing ->
                                                              Coq__UU03c4_};
                                                           (:) _ _ ->
                                                            Coq__UU03c4_}};
                                                       _ -> Coq__UU03c4_};
                                                     Prelude.False ->
                                                      Coq__UU03c4_};
                                                   (:) _ _ -> Coq__UU03c4_};
                                                 Integer _ -> Coq__UU03c4_};
                                               _ -> Coq__UU03c4_}};
                                           Prelude.False -> Coq__UU03c4_}}}}}}}};
                           Prelude.False -> Coq__UU03c4_};
                         Integer _ -> Coq__UU03c4_};
                       _ -> Coq__UU03c4_};
                     Integer _ -> Coq__UU03c4_};
                   _ -> Coq__UU03c4_};
                 IPrimOp str_recv_peek_message ->
                  case ((Prelude.==) :: Prelude.String -> Prelude.String -> Prelude.Bool)
                         str_recv_peek_message "recv_peek_message" of {
                   Prelude.True ->
                    case e of {
                     RBox ->
                      case peekMessage mb of {
                       Prelude.Just _ -> Coq__UU03c4_;
                       Prelude.Nothing -> Coq__UU03b5_};
                     _ -> Coq__UU03c4_};
                   Prelude.False -> Coq__UU03c4_};
                 _ -> Coq__UU03c4_};
               (:) _ _ -> Coq__UU03c4_};
             _ -> Coq__UU03c4_}}}}}}

deadActions :: DeadProcess -> PID -> ([]) Action
deadActions p selfPID =
  let {links = pids_toList (dead_domain p)} in
  let {
   f l =
     case l of {
      ([]) -> ([]);
      (:) linkPID l' ->
       case dead_lookup linkPID p of {
        Prelude.Just reason -> (:) (ASend selfPID linkPID (SExit reason
         Prelude.True)) (f l');
        Prelude.Nothing -> f l'}}}
  in f links

unavailablePIDs :: Node -> Gset PID
unavailablePIDs pat =
  case pat of {
   (,) eth prs ->
    pids_union (allPIDsEther_Interp eth) (allPIDsPool_Interp prs)}

makeInitialNode :: Redex -> Node
makeInitialNode r =
  let {
   p = Prelude.Left ((,) ((,) ((,) ((,) ([]) r) emptyBox) pids_empty)
    Prelude.False)}
  in
  let {initPID = pids_fresh (usedPIDsProc_Interp p)} in
  (,) ether_empty (pool_singleton initPID p)

makeInitialConfig :: Redex -> (,) Node PID
makeInitialConfig r =
  let {
   p = Prelude.Left ((,) ((,) ((,) ((,) ([]) r) emptyBox) pids_empty)
    Prelude.False)}
  in
  let {initPID = pids_fresh (usedPIDsProc_Interp p)} in
  (,) ((,) ether_empty (pool_singleton initPID p)) initPID

ex_Redex :: Redex
ex_Redex =
  RExp (EExp (ELetRec ((:) ((,) (Prelude.succ 0) (EExp (ECase (VVal (VVar
    (Prelude.succ 0))) ((:) ((,) ((,) ((:) (PLit (Integer 0)) ([])) (VVal
    (VLit (Atom "true")))) (VVal (VLit (Integer ((\x -> x) 1))))) ((:) ((,)
    ((,) ((:) PVar ([])) (VVal (VLit (Atom "true")))) (EExp (ELet
    (Prelude.succ 0) (EExp (EApp (VVal (VFunId ((,) (Prelude.succ 0)
    (Prelude.succ 0)))) ((:) (EExp (ECall (VVal (VLit (Atom "erlang"))) (VVal
    (VLit (Atom "-"))) ((:) (VVal (VVar 0)) ((:) (VVal (VLit (Integer
    ((\x -> x) 1)))) ([]))))) ([])))) (EExp (ECall (VVal (VLit (Atom
    "erlang"))) (VVal (VLit (Atom "*"))) ((:) (VVal (VVar (Prelude.succ 0)))
    ((:) (VVal (VVar 0)) ([])))))))) ([])))))) ([])) (EExp (EApp (VVal
    (VFunId ((,) 0 (Prelude.succ 0)))) ((:) (VVal (VLit (Integer ((\x -> x)
    ((\x -> 2 Prelude.* x) ((\x -> 2 Prelude.* x Prelude.+ 1)
    ((\x -> 2 Prelude.* x Prelude.+ 1) ((\x -> 2 Prelude.* x Prelude.+ 1)
    1)))))))) ([]))))))

ex_Process :: Process
ex_Process =
  Prelude.Left ((,) ((,) ((,) ((,) ([]) ex_Redex) emptyBox) pids_empty)
    Prelude.False)

nodeSimpleStep :: Node -> (Prelude.Either PID ((,) PID PID)) -> Prelude.Maybe
                  ((,) Node Action)
nodeSimpleStep pat op =
  case pat of {
   (,) eth prs ->
    case op of {
     Prelude.Left selfPID ->
      case pool_lookup selfPID prs of {
       Prelude.Just p0 ->
        case p0 of {
         Prelude.Left p ->
          let {
           a = nonArrivalAction p selfPID
                 (pids_fresh (unavailablePIDs ((,) eth prs)))}
          in
          case interProcessStepFunc ((,) eth prs) a selfPID of {
           Prelude.Just node' -> Prelude.Just ((,) node' a);
           Prelude.Nothing -> Prelude.Nothing};
         Prelude.Right p ->
          case deadActions p selfPID of {
           ([]) -> Prelude.Nothing;
           (:) a _ ->
            case interProcessStepFunc ((,) eth prs) a selfPID of {
             Prelude.Just node' -> Prelude.Just ((,) node' a);
             Prelude.Nothing -> Prelude.Nothing}}};
       Prelude.Nothing -> Prelude.Nothing};
     Prelude.Right p ->
      case p of {
       (,) srcPID dstPID ->
        case ether_lookup ((,) srcPID dstPID) eth of {
         Prelude.Just l ->
          case l of {
           ([]) -> Prelude.Nothing;
           (:) v _ ->
            let {a = AArrive srcPID dstPID v} in
            case interProcessStepFunc ((,) eth prs) a dstPID of {
             Prelude.Just node' -> Prelude.Just ((,) node' a);
             Prelude.Nothing -> Prelude.Nothing}};
         Prelude.Nothing -> Prelude.Nothing}}}}

interProcessStepFuncFast :: Node -> PID -> (Prelude.Either PID ((,) PID PID))
                            -> Prelude.Maybe ((,) ((,) Node Action) PID)
interProcessStepFuncFast pat hiPID op =
  case pat of {
   (,) eth prs ->
    case op of {
     Prelude.Left pid ->
      case pool_lookup pid prs of {
       Prelude.Just p0 ->
        case p0 of {
         Prelude.Left p ->
          let {a = nonArrivalAction p pid (Prelude.succ hiPID)} in
          case a of {
           ASend sourcePID destPID sig ->
            case (Prelude.==) sourcePID pid of {
             Prelude.True ->
              case processLocalStepFunc (Prelude.Left p) a of {
               Prelude.Just p' -> Prelude.Just ((,) ((,) ((,)
                (etherAdd_Interp sourcePID destPID sig eth)
                (pool_insert pid p' prs)) a) hiPID);
               Prelude.Nothing -> Prelude.Nothing};
             Prelude.False -> Prelude.Nothing};
           AArrive _ _ _ -> Prelude.Nothing;
           ASelf selfPID ->
            case (Prelude.==) selfPID pid of {
             Prelude.True ->
              case processLocalStepFunc (Prelude.Left p) a of {
               Prelude.Just p' -> Prelude.Just ((,) ((,) ((,) eth
                (pool_insert pid p' prs)) a) hiPID);
               Prelude.Nothing -> Prelude.Nothing};
             Prelude.False -> Prelude.Nothing};
           ASpawn freshPID v1 v2 link_flag ->
            case mk_list v2 of {
             Prelude.Just l ->
              case create_result_Interp (IApp v1) l of {
               Prelude.Just p1 ->
                case p1 of {
                 (,) r _ ->
                  case processLocalStepFunc (Prelude.Left p) a of {
                   Prelude.Just p' -> Prelude.Just ((,) ((,) ((,) eth
                    (pool_insert freshPID (Prelude.Left ((,) ((,) ((,) ((,)
                      ([]) r) emptyBox)
                      (case link_flag of {
                        Prelude.True -> pids_singleton pid;
                        Prelude.False -> pids_empty}))
                      Prelude.False)) (pool_insert pid p' prs)))
                    a) (Prelude.succ hiPID));
                   Prelude.Nothing -> Prelude.Nothing}};
               Prelude.Nothing -> Prelude.Nothing};
             Prelude.Nothing -> Prelude.Nothing};
           _ ->
            case processLocalStepFunc (Prelude.Left p) a of {
             Prelude.Just p' -> Prelude.Just ((,) ((,) ((,) eth
              (pool_insert pid p' prs)) a) hiPID);
             Prelude.Nothing -> Prelude.Nothing}};
         Prelude.Right p ->
          case deadActions p pid of {
           ([]) -> Prelude.Nothing;
           (:) a _ ->
            case a of {
             ASend sourcePID destPID sig ->
              case (Prelude.==) sourcePID pid of {
               Prelude.True ->
                case processLocalStepFunc (Prelude.Right p) a of {
                 Prelude.Just p' -> Prelude.Just ((,) ((,) ((,)
                  (etherAdd_Interp sourcePID destPID sig eth)
                  (pool_insert pid p' prs)) a) hiPID);
                 Prelude.Nothing -> Prelude.Nothing};
               Prelude.False -> Prelude.Nothing};
             _ -> Prelude.Nothing}}};
       Prelude.Nothing -> Prelude.Nothing};
     Prelude.Right p ->
      case p of {
       (,) srcPID dstPID ->
        case pool_lookup dstPID prs of {
         Prelude.Just p0 ->
          case ether_lookup ((,) srcPID dstPID) eth of {
           Prelude.Just l ->
            case l of {
             ([]) -> Prelude.Nothing;
             (:) v _ ->
              let {a = AArrive srcPID dstPID v} in
              case etherPop_Interp srcPID dstPID eth of {
               Prelude.Just p1 ->
                case p1 of {
                 (,) _ eth' ->
                  case processLocalStepFunc p0 a of {
                   Prelude.Just p' -> Prelude.Just ((,) ((,) ((,) eth'
                    (pool_insert dstPID p' prs)) a) hiPID);
                   Prelude.Nothing -> Prelude.Nothing}};
               Prelude.Nothing -> Prelude.Nothing}};
           Prelude.Nothing -> Prelude.Nothing};
         Prelude.Nothing -> Prelude.Nothing}}}}

nodeTauFirstStep :: Node -> PID -> Prelude.Maybe ((,) Node (([]) Action))
nodeTauFirstStep pat pid =
  case pat of {
   (,) eth prs ->
    case pool_lookup pid prs of {
     Prelude.Just p0 ->
      case p0 of {
       Prelude.Left p ->
        case processLocalStepTau (Prelude.Left p) of {
         Prelude.Just p' -> Prelude.Just ((,) ((,) eth
          (pool_insert pid p' prs)) ([]));
         Prelude.Nothing ->
          case nonArrivalAction p pid
                 (pids_fresh (unavailablePIDs ((,) eth prs))) of {
           Coq__UU03c4_ -> Prelude.Nothing;
           x -> Prelude.Just ((,) ((,) eth prs) ((:) x ([])))}};
       Prelude.Right p ->
        let {al = deadActions p pid} in Prelude.Just ((,) ((,) eth prs) al)};
     Prelude.Nothing -> Prelude.Nothing}}

isDead :: Node -> PID -> Prelude.Bool
isDead pat pid =
  case pat of {
   (,) _ prs ->
    case pool_lookup pid prs of {
     Prelude.Just p0 ->
      case p0 of {
       Prelude.Left _ -> Prelude.False;
       Prelude.Right _ -> Prelude.True};
     Prelude.Nothing -> Prelude.False}}

isTotallyDead :: Node -> PID -> Prelude.Bool
isTotallyDead pat pid =
  case pat of {
   (,) _ prs ->
    case pool_lookup pid prs of {
     Prelude.Just p0 ->
      case p0 of {
       Prelude.Left _ -> Prelude.False;
       Prelude.Right p -> (Prelude.==) (dead_size p) 0};
     Prelude.Nothing -> Prelude.False}}

etherNonEmpty :: Node -> ([]) ((,) PID PID)
etherNonEmpty pat =
  case pat of {
   (,) eth _ ->
    filter (\k ->
      case ether_lookup k eth of {
       Prelude.Just l ->
        case l of {
         ([]) -> Prelude.False;
         (:) _ _ -> Prelude.True};
       Prelude.Nothing -> Prelude.False}) (ether_domain_toList eth)}

currentProcessList :: Node -> ([]) PID
currentProcessList pat =
  case pat of {
   (,) _ prs -> pids_toList (pool_domain prs)}

deriving instance Prelude.Show Comparison 
deriving instance GHC.Base.Eq Comparison 
deriving instance Prelude.Show Uint 
deriving instance GHC.Base.Eq Uint 
deriving instance Prelude.Show Signed_int 
deriving instance GHC.Base.Eq Signed_int 
deriving instance Prelude.Show N 
deriving instance GHC.Base.Eq N 
deriving instance Prelude.Show Mask 
deriving instance GHC.Base.Eq Mask 
deriving instance Prelude.Show Bvn 
deriving instance GHC.Base.Eq Bvn 
deriving instance Prelude.Show Lit 
deriving instance GHC.Base.Eq Lit 
deriving instance Prelude.Show BinType 
deriving instance GHC.Base.Eq BinType 
deriving instance Prelude.Show BinSign 
deriving instance GHC.Base.Eq BinSign 
deriving instance Prelude.Show BinEnd 
deriving instance GHC.Base.Eq BinEnd 
deriving instance (Prelude.Show t1, Prelude.Show t2) => Prelude.Show (Segment t1 t2 )
deriving instance (GHC.Base.Eq t1, GHC.Base.Eq t2) => GHC.Base.Eq (Segment t1 t2 )
deriving instance Prelude.Show Exp 
deriving instance GHC.Base.Eq Exp 
deriving instance Prelude.Show Val 
deriving instance GHC.Base.Eq Val 
deriving instance Prelude.Show NonVal 
deriving instance GHC.Base.Eq NonVal 
deriving instance Prelude.Show Pat 
deriving instance GHC.Base.Eq Pat 
deriving instance Prelude.Show ExcClass 
deriving instance GHC.Base.Eq ExcClass 
deriving instance Prelude.Show Redex 
deriving instance GHC.Base.Eq Redex 
deriving instance (Prelude.Show a) => Prelude.Show (Match a )
deriving instance (GHC.Base.Eq a) => GHC.Base.Eq (Match a )
deriving instance Prelude.Show SideEffectId 
deriving instance GHC.Base.Eq SideEffectId 
deriving instance Prelude.Show PrimopCode 
deriving instance GHC.Base.Eq PrimopCode 
deriving instance Prelude.Show BIFCode 
deriving instance GHC.Base.Eq BIFCode 
deriving instance Prelude.Show FrameIdent 
deriving instance GHC.Base.Eq FrameIdent 
deriving instance Prelude.Show Frame 
deriving instance GHC.Base.Eq Frame 
deriving instance (Prelude.Show a) => Prelude.Show (Gmap_dep_ne a )
deriving instance (GHC.Base.Eq a) => GHC.Base.Eq (Gmap_dep_ne a )
deriving instance (Prelude.Show a) => Prelude.Show (Gmap_dep a )
deriving instance (GHC.Base.Eq a) => GHC.Base.Eq (Gmap_dep a )
deriving instance Prelude.Show Signal 
deriving instance GHC.Base.Eq Signal 
deriving instance Prelude.Show Action 
deriving instance GHC.Base.Eq Action 

instance NFData Lit where
  rnf (Atom s)     = rnf s
  rnf (Integer i)  = rnf i

instance NFData Exp where
  rnf (VVal v)   = rnf v
  rnf (EExp e)   = rnf e

instance NFData Val where
  rnf VNil                    = ()
  rnf (VLit l)                = rnf l
  rnf (VPid pid)              = rnf pid
  rnf (VCons v1 v2)           = rnf v1 `Prelude.seq` rnf v2
  rnf (VTuple vs)             = rnf vs
  rnf (VMap vps)              = rnf vps
  rnf (VVar v)                = rnf v
  rnf (VFunId f)              = rnf f
  rnf (VClos env n1 n2 body)  = rnf env `Prelude.seq` rnf n1 `Prelude.seq` rnf n2 `Prelude.seq` rnf body
  rnf (VBitstring b)          = rnf b

instance NFData N where
  rnf N0       = ()
  rnf (Npos p) = rnf p

instance NFData Bvn where
  rnf (Bv_to_bvn n v) = rnf n `Prelude.seq` rnf v

instance NFData BinType where
  rnf IntType       = ()
  rnf FloatType     = ()
  rnf BinaryType    = ()
  rnf BitstringType = ()
  rnf Utf8Type      = ()
  rnf Utf16Type     = ()
  rnf Utf32Type     = ()

instance NFData BinSign where
  rnf Signed   = ()
  rnf Unsigned = ()

instance NFData BinEnd where
  rnf BigEndian    = ()
  rnf LittleEndian = ()
  rnf NativeEndian = ()

instance (NFData t1, NFData t2) => NFData (Segment t1 t2) where
  rnf (Build_Segment v s u t sg e) = rnf v `Prelude.seq` rnf s `Prelude.seq` rnf u `Prelude.seq` rnf t `Prelude.seq` rnf sg `Prelude.seq` rnf e

instance NFData NonVal where
  rnf (EFun n e)                    = rnf n `Prelude.seq` rnf e
  rnf (EValues es)                  = rnf es
  rnf (ECons e1 e2)                 = rnf e1 `Prelude.seq` rnf e2
  rnf (ETuple es)                   = rnf es
  rnf (EMap m)                      = rnf m
  rnf (ECall f arg args)            = rnf f `Prelude.seq` rnf arg `Prelude.seq` rnf args
  rnf (EPrimOp s args)              = rnf s `Prelude.seq` rnf args
  rnf (EApp f args)                 = rnf f `Prelude.seq` rnf args
  rnf (ECase scrutinee branches)    = rnf scrutinee `Prelude.seq` rnf branches
  rnf (ELet x e1 e2)                = rnf x `Prelude.seq` rnf e1 `Prelude.seq` rnf e2
  rnf (ESeq e1 e2)                  = rnf e1 `Prelude.seq` rnf e2
  rnf (ELetRec binds e)            = rnf binds `Prelude.seq` rnf e
  rnf (ETry e1 n1 e2 n2 e3)         = rnf e1 `Prelude.seq` rnf n1 `Prelude.seq` rnf e2 `Prelude.seq` rnf n2 `Prelude.seq` rnf e3
  rnf (EBin es)                     = rnf es
  rnf (ESeg seg)                    = rnf seg

instance NFData Pat where
  rnf PVar            = ()
  rnf (PLit lit)      = rnf lit
  rnf (PCons p1 p2)   = rnf p1 `Prelude.seq` rnf p2
  rnf (PTuple ps)     = rnf ps
  rnf (PMap pairs)    = rnf pairs
  rnf PNil            = ()
  rnf (PBin segs)     = rnf segs

instance NFData Redex where
  rnf (RExp e)       = rnf e
  rnf (RValSeq vs)   = rnf vs
  rnf (RExc ex)      = rnf ex
  rnf RBox           = ()

instance NFData ExcClass where
  rnf Error = ()
  rnf Throw = ()
  rnf Exit  = ()

instance NFData FrameIdent where
  rnf IValues         = ()
  rnf ITuple          = ()
  rnf IMap            = ()
  rnf IBin            = ()
  rnf (ICall v1 v2)   = rnf v1 `Prelude.seq` rnf v2
  rnf (IPrimOp s)     = rnf s
  rnf (IApp v)        = rnf v

instance NFData Frame where
  rnf (FCons1 e)                     = rnf e
  rnf (FCons2 v)                     = rnf v
  rnf (FParams fid vs es)            = rnf fid `Prelude.seq` rnf vs `Prelude.seq` rnf es
  rnf (FApp1 es)                     = rnf es
  rnf (FCallMod e es)                = rnf e `Prelude.seq` rnf es
  rnf (FCallFun v es)                = rnf v `Prelude.seq` rnf es
  rnf (FCase1 branches)              = rnf branches
  rnf (FCase2 vs e branches)         = rnf vs `Prelude.seq` rnf e `Prelude.seq` rnf branches
  rnf (FLet i e)                     = rnf i `Prelude.seq` rnf e
  rnf (FSeq e)                      = rnf e
  rnf (FTry i1 e1 i2 e2)            = rnf i1 `Prelude.seq` rnf e1 `Prelude.seq` rnf i2 `Prelude.seq` rnf e2
  rnf (FSeg1 e u t s en)            = rnf e `Prelude.seq` rnf u `Prelude.seq` rnf t `Prelude.seq` rnf s `Prelude.seq` rnf en
  rnf (FSeg2 v u t s en)            = rnf v `Prelude.seq` rnf u `Prelude.seq` rnf t `Prelude.seq` rnf s `Prelude.seq` rnf en

instance NFData Signal where
  rnf (SMessage v)       = rnf v
  rnf (SExit v b)        = rnf v `Prelude.seq` rnf b
  rnf SLink              = ()
  rnf SUnlink            = ()

instance NFData Action where
  rnf (ASend p1 p2 sig)  = rnf p1 `Prelude.seq` rnf p2 `Prelude.seq` rnf sig
  rnf (AArrive p1 p2 sig)= rnf p1 `Prelude.seq` rnf p2 `Prelude.seq` rnf sig
  rnf (ASelf p)          = rnf p
  rnf (ASpawn p v1 v2 b) = rnf p `Prelude.seq` rnf v1 `Prelude.seq` rnf v2 `Prelude.seq` rnf b
  rnf Coq__UU03c4_       = ()
  rnf Coq__UU03b5_       = ()

-- ====================| instances of Hashable for TreeMaker.hs |====================
-- Since the possible non-arrival actions' collection for each tree node is a HashSet
-- type Action needs to have a Hashable instance.
-- Done in a hacky way: first we hash an int representing the constructor type and
-- then proceed to hash an actual value of the datatype.
-- P.S. potentially not needed, if you change th type of possibleNAActions to list.

instance Data.Hashable.Hashable Lit where
  hashWithSalt s (Atom a)   = s `Data.Hashable.hashWithSalt` (0::GHC.Base.Int) `Data.Hashable.hashWithSalt` a
  hashWithSalt s (Integer n)= s `Data.Hashable.hashWithSalt` (1::GHC.Base.Int) `Data.Hashable.hashWithSalt` n

instance Data.Hashable.Hashable N where
  hashWithSalt s N0       = s `Data.Hashable.hashWithSalt` (0::GHC.Base.Int)
  hashWithSalt s (Npos p) = s `Data.Hashable.hashWithSalt` (1::GHC.Base.Int) `Data.Hashable.hashWithSalt` p

instance Data.Hashable.Hashable Bvn where
  hashWithSalt s (Bv_to_bvn n v) = s `Data.Hashable.hashWithSalt` n `Data.Hashable.hashWithSalt` v

instance Data.Hashable.Hashable BinType where
  hashWithSalt s IntType       = s `Data.Hashable.hashWithSalt` (0::GHC.Base.Int)
  hashWithSalt s FloatType     = s `Data.Hashable.hashWithSalt` (1::GHC.Base.Int)
  hashWithSalt s BinaryType    = s `Data.Hashable.hashWithSalt` (2::GHC.Base.Int)
  hashWithSalt s BitstringType = s `Data.Hashable.hashWithSalt` (3::GHC.Base.Int)
  hashWithSalt s Utf8Type      = s `Data.Hashable.hashWithSalt` (4::GHC.Base.Int)
  hashWithSalt s Utf16Type     = s `Data.Hashable.hashWithSalt` (5::GHC.Base.Int)
  hashWithSalt s Utf32Type     = s `Data.Hashable.hashWithSalt` (6::GHC.Base.Int)

instance Data.Hashable.Hashable BinSign where
  hashWithSalt s Signed   = s `Data.Hashable.hashWithSalt` (0::GHC.Base.Int)
  hashWithSalt s Unsigned = s `Data.Hashable.hashWithSalt` (1::GHC.Base.Int)

instance Data.Hashable.Hashable BinEnd where
  hashWithSalt s BigEndian    = s `Data.Hashable.hashWithSalt` (0::GHC.Base.Int)
  hashWithSalt s LittleEndian = s `Data.Hashable.hashWithSalt` (1::GHC.Base.Int)
  hashWithSalt s NativeEndian = s `Data.Hashable.hashWithSalt` (2::GHC.Base.Int)

instance (Data.Hashable.Hashable t1, Data.Hashable.Hashable t2) => Data.Hashable.Hashable (Segment t1 t2) where
  hashWithSalt s (Build_Segment v sz u t sg e) =
    s `Data.Hashable.hashWithSalt` v `Data.Hashable.hashWithSalt` sz
      `Data.Hashable.hashWithSalt` u `Data.Hashable.hashWithSalt` t
      `Data.Hashable.hashWithSalt` sg `Data.Hashable.hashWithSalt` e

instance Data.Hashable.Hashable Exp where
  hashWithSalt s (VVal v)   = s `Data.Hashable.hashWithSalt` (0::GHC.Base.Int) `Data.Hashable.hashWithSalt` v
  hashWithSalt s (EExp e)   = s `Data.Hashable.hashWithSalt` (1::GHC.Base.Int) `Data.Hashable.hashWithSalt` e

instance Data.Hashable.Hashable Pat where
  hashWithSalt s PVar              = s `Data.Hashable.hashWithSalt` (0::GHC.Base.Int)
  hashWithSalt s (PLit l)          = s `Data.Hashable.hashWithSalt` (1::GHC.Base.Int) `Data.Hashable.hashWithSalt` l
  hashWithSalt s (PCons p1 p2)     = s `Data.Hashable.hashWithSalt` (2::GHC.Base.Int) `Data.Hashable.hashWithSalt` p1 `Data.Hashable.hashWithSalt` p2
  hashWithSalt s (PTuple ps)       = s `Data.Hashable.hashWithSalt` (3::GHC.Base.Int) `Data.Hashable.hashWithSalt` ps
  hashWithSalt s (PMap xs)         = s `Data.Hashable.hashWithSalt` (4::GHC.Base.Int) `Data.Hashable.hashWithSalt` xs
  hashWithSalt s PNil              = s `Data.Hashable.hashWithSalt` (5::GHC.Base.Int)
  hashWithSalt s (PBin segs)       = s `Data.Hashable.hashWithSalt` (6::GHC.Base.Int) `Data.Hashable.hashWithSalt` segs

instance Data.Hashable.Hashable ExcClass where
  hashWithSalt s Exit = s `Data.Hashable.hashWithSalt` (0::GHC.Base.Int)
  hashWithSalt s Error = s `Data.Hashable.hashWithSalt` (1::GHC.Base.Int)
  hashWithSalt s Throw = s `Data.Hashable.hashWithSalt` (2::GHC.Base.Int)

instance Data.Hashable.Hashable Redex where
  hashWithSalt s (RExp e)    = s `Data.Hashable.hashWithSalt` (0::GHC.Base.Int) `Data.Hashable.hashWithSalt` e
  hashWithSalt s (RValSeq v) = s `Data.Hashable.hashWithSalt` (1::GHC.Base.Int) `Data.Hashable.hashWithSalt` v
  hashWithSalt s (RExc ex)   = s `Data.Hashable.hashWithSalt` (2::GHC.Base.Int) `Data.Hashable.hashWithSalt` ex
  hashWithSalt s RBox        = s `Data.Hashable.hashWithSalt` (3::GHC.Base.Int)

instance Data.Hashable.Hashable NonVal where
  hashWithSalt s (EFun i e)          = s `Data.Hashable.hashWithSalt` (0::GHC.Base.Int) `Data.Hashable.hashWithSalt` i `Data.Hashable.hashWithSalt` e
  hashWithSalt s (EValues xs)        = s `Data.Hashable.hashWithSalt` (1::GHC.Base.Int) `Data.Hashable.hashWithSalt` xs
  hashWithSalt s (ECons a b)         = s `Data.Hashable.hashWithSalt` (2::GHC.Base.Int) `Data.Hashable.hashWithSalt` a `Data.Hashable.hashWithSalt` b
  hashWithSalt s (ETuple es)         = s `Data.Hashable.hashWithSalt` (3::GHC.Base.Int) `Data.Hashable.hashWithSalt` es
  hashWithSalt s (EMap xs)           = s `Data.Hashable.hashWithSalt` (4::GHC.Base.Int) `Data.Hashable.hashWithSalt` xs
  hashWithSalt s (ECall a b cs)      = s `Data.Hashable.hashWithSalt` (5::GHC.Base.Int) `Data.Hashable.hashWithSalt` a `Data.Hashable.hashWithSalt` b `Data.Hashable.hashWithSalt` cs
  hashWithSalt s (EPrimOp op es)     = s `Data.Hashable.hashWithSalt` (6::GHC.Base.Int) `Data.Hashable.hashWithSalt` op `Data.Hashable.hashWithSalt` es
  hashWithSalt s (EApp f args)       = s `Data.Hashable.hashWithSalt` (7::GHC.Base.Int) `Data.Hashable.hashWithSalt` f `Data.Hashable.hashWithSalt` args
  hashWithSalt s (ECase e xs)        = s `Data.Hashable.hashWithSalt` (8::GHC.Base.Int) `Data.Hashable.hashWithSalt` e `Data.Hashable.hashWithSalt` xs
  hashWithSalt s (ELet v e1 e2)      = s `Data.Hashable.hashWithSalt` (9::GHC.Base.Int) `Data.Hashable.hashWithSalt` v `Data.Hashable.hashWithSalt` e1 `Data.Hashable.hashWithSalt` e2
  hashWithSalt s (ESeq a b)          = s `Data.Hashable.hashWithSalt` (10::GHC.Base.Int) `Data.Hashable.hashWithSalt` a `Data.Hashable.hashWithSalt` b
  hashWithSalt s (ELetRec xs e)      = s `Data.Hashable.hashWithSalt` (11::GHC.Base.Int) `Data.Hashable.hashWithSalt` xs `Data.Hashable.hashWithSalt` e
  hashWithSalt s (ETry body v1 h1 v2 h2) =
    s `Data.Hashable.hashWithSalt` (12::GHC.Base.Int)
      `Data.Hashable.hashWithSalt` body
      `Data.Hashable.hashWithSalt` v1
      `Data.Hashable.hashWithSalt` h1
      `Data.Hashable.hashWithSalt` v2
      `Data.Hashable.hashWithSalt` h2
  hashWithSalt s (EBin es)           = s `Data.Hashable.hashWithSalt` (13::GHC.Base.Int) `Data.Hashable.hashWithSalt` es
  hashWithSalt s (ESeg seg)          = s `Data.Hashable.hashWithSalt` (14::GHC.Base.Int) `Data.Hashable.hashWithSalt` seg

instance Data.Hashable.Hashable Val where
  hashWithSalt s VNil            = s `Data.Hashable.hashWithSalt` (0::GHC.Base.Int)
  hashWithSalt s (VLit l)        = s `Data.Hashable.hashWithSalt` (1::GHC.Base.Int) `Data.Hashable.hashWithSalt` l
  hashWithSalt s (VPid p)        = s `Data.Hashable.hashWithSalt` (2::GHC.Base.Int) `Data.Hashable.hashWithSalt` p
  hashWithSalt s (VCons a b)     = s `Data.Hashable.hashWithSalt` (3::GHC.Base.Int) `Data.Hashable.hashWithSalt` a `Data.Hashable.hashWithSalt` b
  hashWithSalt s (VTuple xs)     = s `Data.Hashable.hashWithSalt` (4::GHC.Base.Int) `Data.Hashable.hashWithSalt` xs
  hashWithSalt s (VMap xs)       = s `Data.Hashable.hashWithSalt` (5::GHC.Base.Int) `Data.Hashable.hashWithSalt` xs
  hashWithSalt s (VVar v)        = s `Data.Hashable.hashWithSalt` (6::GHC.Base.Int) `Data.Hashable.hashWithSalt` v
  hashWithSalt s (VFunId f)      = s `Data.Hashable.hashWithSalt` (7::GHC.Base.Int) `Data.Hashable.hashWithSalt` f
  hashWithSalt s (VClos env a b e) =
    s `Data.Hashable.hashWithSalt` (8::GHC.Base.Int)
      `Data.Hashable.hashWithSalt` env
      `Data.Hashable.hashWithSalt` a
      `Data.Hashable.hashWithSalt` b
      `Data.Hashable.hashWithSalt` e
  hashWithSalt s (VBitstring b)  = s `Data.Hashable.hashWithSalt` (9::GHC.Base.Int) `Data.Hashable.hashWithSalt` b

instance Data.Hashable.Hashable Signal where
  hashWithSalt s (SMessage v)  = s `Data.Hashable.hashWithSalt` (0::GHC.Base.Int) `Data.Hashable.hashWithSalt` v
  hashWithSalt s (SExit v b)   = s `Data.Hashable.hashWithSalt` (1::GHC.Base.Int) `Data.Hashable.hashWithSalt` v `Data.Hashable.hashWithSalt` b
  hashWithSalt s SLink         = s `Data.Hashable.hashWithSalt` (2::GHC.Base.Int)
  hashWithSalt s SUnlink       = s `Data.Hashable.hashWithSalt` (3::GHC.Base.Int)

instance Data.Hashable.Hashable Action where
  hashWithSalt s (ASend p1 p2 sig) =
    s `Data.Hashable.hashWithSalt` (0::GHC.Base.Int) `Data.Hashable.hashWithSalt` p1
      `Data.Hashable.hashWithSalt` p2 `Data.Hashable.hashWithSalt` sig

  hashWithSalt s (AArrive p1 p2 sig) =
    s `Data.Hashable.hashWithSalt` (1::GHC.Base.Int) `Data.Hashable.hashWithSalt` p1
      `Data.Hashable.hashWithSalt` p2 `Data.Hashable.hashWithSalt` sig

  hashWithSalt s (ASelf pid) =
    s `Data.Hashable.hashWithSalt` (2::GHC.Base.Int) `Data.Hashable.hashWithSalt` pid

  hashWithSalt s (ASpawn pid v1 v2 b) =
    s `Data.Hashable.hashWithSalt` (3::GHC.Base.Int)
      `Data.Hashable.hashWithSalt` pid
      `Data.Hashable.hashWithSalt` v1
      `Data.Hashable.hashWithSalt` v2
      `Data.Hashable.hashWithSalt` b

  hashWithSalt s Coq__UU03c4_ = s `Data.Hashable.hashWithSalt` (4::GHC.Base.Int)
  hashWithSalt s Coq__UU03b5_ = s `Data.Hashable.hashWithSalt` (5::GHC.Base.Int)

instance Data.Hashable.Hashable FrameIdent where
  hashWithSalt s IValues         = s `Data.Hashable.hashWithSalt` (0::GHC.Base.Int)
  hashWithSalt s ITuple          = s `Data.Hashable.hashWithSalt` (1::GHC.Base.Int)
  hashWithSalt s IMap            = s `Data.Hashable.hashWithSalt` (2::GHC.Base.Int)
  hashWithSalt s (ICall a b)     = s `Data.Hashable.hashWithSalt` (3::GHC.Base.Int) `Data.Hashable.hashWithSalt` a `Data.Hashable.hashWithSalt` b
  hashWithSalt s (IPrimOp op)    = s `Data.Hashable.hashWithSalt` (4::GHC.Base.Int) `Data.Hashable.hashWithSalt` op
  hashWithSalt s (IApp v)        = s `Data.Hashable.hashWithSalt` (5::GHC.Base.Int) `Data.Hashable.hashWithSalt` v
  hashWithSalt s IBin            = s `Data.Hashable.hashWithSalt` (6::GHC.Base.Int)

instance Data.Hashable.Hashable Frame where
  hashWithSalt s (FCons1 e)          = s `Data.Hashable.hashWithSalt` (0::GHC.Base.Int) `Data.Hashable.hashWithSalt` e
  hashWithSalt s (FCons2 v)          = s `Data.Hashable.hashWithSalt` (1::GHC.Base.Int) `Data.Hashable.hashWithSalt` v
  hashWithSalt s (FParams frameid vs es)  =
    s `Data.Hashable.hashWithSalt` (2::GHC.Base.Int) `Data.Hashable.hashWithSalt` frameid
      `Data.Hashable.hashWithSalt` vs `Data.Hashable.hashWithSalt` es
  hashWithSalt s (FApp1 es)          = s `Data.Hashable.hashWithSalt` (3::GHC.Base.Int) `Data.Hashable.hashWithSalt` es
  hashWithSalt s (FCallMod e es)     = s `Data.Hashable.hashWithSalt` (4::GHC.Base.Int) `Data.Hashable.hashWithSalt` e `Data.Hashable.hashWithSalt` es
  hashWithSalt s (FCallFun v es)     = s `Data.Hashable.hashWithSalt` (5::GHC.Base.Int) `Data.Hashable.hashWithSalt` v `Data.Hashable.hashWithSalt` es
  hashWithSalt s (FCase1 xs)         = s `Data.Hashable.hashWithSalt` (6::GHC.Base.Int) `Data.Hashable.hashWithSalt` xs
  hashWithSalt s (FCase2 vs e xs)    = s `Data.Hashable.hashWithSalt` (7::GHC.Base.Int) `Data.Hashable.hashWithSalt` vs `Data.Hashable.hashWithSalt` e `Data.Hashable.hashWithSalt` xs
  hashWithSalt s (FLet v e)          = s `Data.Hashable.hashWithSalt` (8::GHC.Base.Int) `Data.Hashable.hashWithSalt` v `Data.Hashable.hashWithSalt` e
  hashWithSalt s (FSeq e)            = s `Data.Hashable.hashWithSalt` (9::GHC.Base.Int) `Data.Hashable.hashWithSalt` e
  hashWithSalt s (FTry v1 e1 v2 e2)  =
    s `Data.Hashable.hashWithSalt` (10::GHC.Base.Int)
      `Data.Hashable.hashWithSalt` v1 `Data.Hashable.hashWithSalt` e1
      `Data.Hashable.hashWithSalt` v2 `Data.Hashable.hashWithSalt` e2
  hashWithSalt s (FSeg1 e u t sg en) =
    s `Data.Hashable.hashWithSalt` (11::GHC.Base.Int) `Data.Hashable.hashWithSalt` e
      `Data.Hashable.hashWithSalt` u `Data.Hashable.hashWithSalt` t
      `Data.Hashable.hashWithSalt` sg `Data.Hashable.hashWithSalt` en
  hashWithSalt s (FSeg2 v u t sg en) =
    s `Data.Hashable.hashWithSalt` (12::GHC.Base.Int) `Data.Hashable.hashWithSalt` v
      `Data.Hashable.hashWithSalt` u `Data.Hashable.hashWithSalt` t
      `Data.Hashable.hashWithSalt` sg `Data.Hashable.hashWithSalt` en
