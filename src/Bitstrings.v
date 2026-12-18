(**
  This file contains the primitives on bitstrings (stdpp's `bvn`), which are
  used to represent Erlang bitstrings and binaries: boolean equality and the
  ordering of bitstrings, and the helper functions of the built-in functions
  on binaries.
*)

(* NOTE: the order of these imports matters (it is the same as in `Syntax.v`):
   e.g., `Nat.eq_dec` refers to the last imported definition. *)
From stdpp Require Export list bitvector.
From CoreErlang Require Export Basics.
From Stdlib Require Import Ascii.

Import ListNotations.

(** * Equality and ordering *)

(** Boolean equality of bitstrings. This is used instead of stdpp's
    `bvn_eq_dec`, because the latter is a `Program Instance` over a
    dependent record, which is not extracted correctly. This version only
    uses comparisons of `N` and `Z`. *)
Definition bvn_eqb (b1 b2 : bvn) : bool :=
  N.eqb (bvn_n b1) (bvn_n b2) && Z.eqb (bvn_unsigned b1) (bvn_unsigned b2).

Lemma bvn_eqb_eq : forall b1 b2, bvn_eqb b1 b2 = true <-> b1 = b2.
Proof.
  intros b1 b2. unfold bvn_eqb.
  rewrite andb_true_iff, N.eqb_eq, Z.eqb_eq, bvn_eq. reflexivity.
Qed.

Lemma bvn_eqb_refl : forall b, bvn_eqb b b = true.
Proof.
  intros b. by apply bvn_eqb_eq.
Qed.

Lemma bvn_eqb_sym : forall b1 b2, bvn_eqb b1 b2 = bvn_eqb b2 b1.
Proof.
  intros b1 b2. unfold bvn_eqb. by rewrite N.eqb_sym, Z.eqb_sym.
Qed.

(**
  "Bit strings are compared bit by bit. If one bit string is a prefix of the other, the shorter bit string is considered smaller."
  https://www.erlang.org/doc/system/expressions.html#term-comparisons

  This utilises MSB first (not LSB!!!).
 *)
Definition bvn_ltb (b1 b2 : bvn) : bool :=
  let n1 := bvn_n b1 in let n2 := bvn_n b2 in
  let m  := N.min n1 n2 in
  let p1 := Z.shiftr (bv_unsigned (bvn_val b1)) (Z.of_N (n1 - m)) in
  let p2 := Z.shiftr (bv_unsigned (bvn_val b2)) (Z.of_N (n2 - m)) in
  Z.ltb p1 p2 || (Z.eqb p1 p2 && N.ltb n1 n2).

(* keep [simpl] from unfolding the comparison into its let-bindings *)
Arguments bvn_ltb : simpl never.

(** The first [k] bits of [b] (MSB first), for [0 <= k <= bvn_n b] *)
Definition bvn_prefix (b : bvn) (k : Z) : Z :=
  Z.shiftr (bv_unsigned (bvn_val b)) (Z.of_N (bvn_n b) - k).

Lemma bvn_ltb_spec b1 b2 :
  let m := Z.min (Z.of_N (bvn_n b1)) (Z.of_N (bvn_n b2)) in
  bvn_ltb b1 b2 = true <->
    (bvn_prefix b1 m < bvn_prefix b2 m \/
    (bvn_prefix b1 m = bvn_prefix b2 m /\ Z.of_N (bvn_n b1) < Z.of_N (bvn_n b2)))%Z.
Proof.
  intros m. unfold bvn_ltb, bvn_prefix, m.
  rewrite !N2Z.inj_sub, !N2Z.inj_min by lia.
  rewrite orb_true_iff, andb_true_iff, Z.ltb_lt, Z.eqb_eq, N.ltb_lt. lia.
Qed.

(** If the first [m] bits of [b1] are less or equal than the first [m] bits
    of [b2], then the same holds for their first [k <= m] bits. *)
Lemma bvn_prefix_le b1 b2 k m :
  (0 <= k <= m)%Z -> (m <= Z.of_N (bvn_n b1))%Z -> (m <= Z.of_N (bvn_n b2))%Z ->
  (bvn_prefix b1 m <= bvn_prefix b2 m)%Z ->
  (bvn_prefix b1 k <= bvn_prefix b2 k)%Z.
Proof.
  unfold bvn_prefix. intros Hkm Hm1 Hm2 Hpre.
  replace (Z.of_N (bvn_n b1) - k)%Z with (Z.of_N (bvn_n b1) - m + (m - k))%Z by lia.
  replace (Z.of_N (bvn_n b2) - k)%Z with (Z.of_N (bvn_n b2) - m + (m - k))%Z by lia.
  rewrite <- !Z.shiftr_shiftr by lia.
  rewrite !(Z.shiftr_div_pow2 _ (m - k)) by lia.
  apply Z.div_le_mono; [apply Z.pow_pos_nonneg|]; lia.
Qed.

(** Irreflexivity, asymmetry and transitivity of bitstring less-than. *)
Lemma bvn_ltb_irrefl b : bvn_ltb b b = false.
Proof.
  destruct (bvn_ltb b b) eqn:Hlt.
  * apply bvn_ltb_spec in Hlt. lia.
  * reflexivity.
Qed.

Lemma bvn_ltb_asym b1 b2 : bvn_ltb b1 b2 = true -> bvn_ltb b2 b1 = false.
Proof.
  intros H12. destruct (bvn_ltb b2 b1) eqn:H21.
  * apply bvn_ltb_spec in H12, H21. rewrite Z.min_comm in H21. lia.
  * reflexivity.
Qed.

Lemma bvn_ltb_trans b1 b2 b3 :
  bvn_ltb b1 b2 = true -> bvn_ltb b2 b3 = true -> bvn_ltb b1 b3 = true.
Proof.
  rewrite !bvn_ltb_spec.
  pose proof (N2Z.is_nonneg (bvn_n b1)). pose proof (N2Z.is_nonneg (bvn_n b2)).
  pose proof (N2Z.is_nonneg (bvn_n b3)).
  remember (Z.of_N (bvn_n b1)) as n1. remember (Z.of_N (bvn_n b2)) as n2.
  remember (Z.of_N (bvn_n b3)) as n3.
  set (k := Z.min n1 (Z.min n2 n3)).
  intros H12 H23.
  assert (Q12 : (bvn_prefix b1 k <= bvn_prefix b2 k)%Z).
  { apply bvn_prefix_le with (m := Z.min n1 n2); subst k; lia. }
  assert (Q23 : (bvn_prefix b2 k <= bvn_prefix b3 k)%Z).
  { apply bvn_prefix_le with (m := Z.min n2 n3); subst k; lia. }
  destruct (Z.lt_ge_cases (bvn_prefix b1 k) (bvn_prefix b3 k)) as [Hlt | Hge].
  * (* b1 and b3 already differ in the first k bits *)
    left.
    destruct (Z.lt_ge_cases (bvn_prefix b1 (Z.min n1 n3))
                            (bvn_prefix b3 (Z.min n1 n3))) as [|Hc]; auto.
    apply bvn_prefix_le with (k := k) in Hc; subst k; lia.
  * (* the first k bits of all three are equal: decided by the lengths *)
    assert (Hk : k = n1 \/ k = n2 \/ k = n3) by (subst k; lia).
    destruct Hk as [Hk | [Hk | Hk]].
    - replace (Z.min n1 n2) with k in H12 by (subst k; lia).
      replace (Z.min n1 n3) with k by (subst k; lia).
      right. split. 1: lia.
      destruct (Z.eq_dec n1 n3). 2: lia.
      replace (Z.min n2 n3) with k in H23 by (subst k; lia). lia.
    - replace (Z.min n1 n2) with k in H12 by (subst k; lia). lia.
    - replace (Z.min n2 n3) with k in H23 by (subst k; lia). lia.
Qed.

(** * Construction and conversion *)

(** The `n`-bit little-endian representation of `z` (for `/little` integer
    segments). The bytes of `z` are written in reverse order; if `n` is not a
    multiple of 8, the last chunk holds the remaining (most significant)
    `n mod 8` bits, as in Erlang. *)
Definition Z_to_bv_little (n : N) (z : Z) : bv n :=
  let k := N.div (n + 7) 8 in (* number of bytes = ceil(n/8) *)
  let last_width := (n - 8 * (k - 1))%N in  (* bits of the last chunk *)
  let high_bytes := Z_to_little_endian (Z.of_N (k - 1)) 8 z in   (* d0..d_{k-2}, LSB-first, all full bytes *)
  let high_part := little_endian_to_Z 8 (reverse high_bytes) in  (* re-assembled MSB-first, d0 highest *)
  let last_digit := (Z.shiftr z (Z.of_N (8 * (k - 1))) mod 2 ^ Z.of_N last_width)%Z in
  Z_to_bv n (high_part * 2 ^ Z.of_N last_width + last_digit).

Goal Z_to_bv_little 16 10000 = 4135%bv. vm_compute. by apply bv_eq. Qed.
Goal Z_to_bv_little 13 10000 = 519%bv. vm_compute. by apply bv_eq. Qed.
Goal Z_to_bv 13 10000 = 1808%bv. vm_compute. by apply bv_eq. Qed.

(** Reinterprets the physical (big-endian-laid-out) bits of an [n]-bit
    value as little-endian: bytes are stored LSB-chunk-first, with the
    final (possibly ragged, < 8 bits) chunk holding the high-order bits.
    This is the inverse of `Z_to_bv_little` (used for the construction of
    little-endian segments); it agrees with the byte-aligned case when [n] is
    a multiple of 8. *)
Definition little_bv_to_Z (n : N) (bits : bv n) : Z :=
  let k := N.div (n + 7) 8 in
  let last_width := (n - 8 * (k - 1))%N in
  let v := bv_unsigned bits in
  let last_digit := (v mod 2 ^ Z.of_N last_width)%Z in
  let high_part := (v / 2 ^ Z.of_N last_width)%Z in
  let high_bytes := reverse (Z_to_little_endian (Z.of_N (k - 1)) 8 high_part) in
  little_endian_to_Z 8 (high_bytes ++ [last_digit]).

(** The empty bitstring. *)
Definition bvn_empty : bvn := bv_to_bvn (Z_to_bv 0 0).

(** Concatenation of bitstrings. *)
Definition bvn_app (a b : bvn) : bvn :=
  bv_to_bvn (bv_concat (bvn_n a + bvn_n b) (bvn_val a) (bvn_val b)).

(**  111 ++ 001 = 111001%bv 6 = 1 + 8 + 16 + 32 = 57 *)
Goal (bv_concat 6 (7%bv : bv 3) (1%bv : bv 3)) = (57%bv : bv 6).
Proof.
  apply bv_eq. bv_simplify. cbv. lia.
Qed.

(** A single byte as a bitstring. *)
Definition bvn_byte (z : Z) : bvn := bv_to_bvn (Z_to_bv 8 z).

(** Binaries are bitstrings whose size is a multiple of 8 *)
Definition bvn_aligned (b : bvn) : bool := N.eqb (N.modulo (bvn_n b) 8%N) 0%N.

(** The number of bytes needed to store a bitstring (i.e., its size in bits
    divided by 8, rounded up), as computed by `byte_size`. *)
Definition bvn_byte_size (b : bvn) : N :=
  N.div (bvn_n b) 8 + if bvn_aligned b then 0 else 1.

(** Splitting a bitstring into its whole bytes (MSB first) and the remaining
    bits that do not form a whole byte. *)
Definition bvn_to_bytes (b : bvn) : list Z * bvn :=
  let n := bvn_n b in
  let r := N.modulo n 8 in
  let m := N.div n 8 in
  (reverse (Z_to_little_endian (Z.of_N m) 8 (Z.shiftr (bvn_unsigned b) (Z.of_N r))),
   bv_to_bvn (bv_extract 0 r (bvn_val b))).

(** Splitting a bitstring into its first `n` bits (MSB first) and the
    remaining bits. It expects `n <= bvn_n b`. *)
Definition bvn_split (n : N) (b : bvn) : (bvn * bvn) :=
  let front := bv_extract (bvn_n b - n) n (bvn_val b) in
  let rest  := bv_extract 0 (bvn_n b - n) (bvn_val b) in
  (bv_to_bvn front, bv_to_bvn rest).

(** The bytes of a binary as characters *)
Definition bvn_to_chars (b : bvn) : list ascii :=
  map (fun z => ascii_of_nat (Z.to_nat z)) (fst (bvn_to_bytes b)).
