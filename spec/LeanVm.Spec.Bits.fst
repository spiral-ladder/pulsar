module LeanVm.Spec.Bits

/// A 64-bit word read as a polynomial over GF(2): bit `k` is the coefficient of `x^k`, bit 0 the least significant.
/// This is the carrier of the Lean statement's `K` (CompPoly's `BF64`, a `BitVec 64` whose bit `i` is the coefficient
/// of `x^i`). The lemmas restate F*'s MSB-first `FStar.UInt.nth` in that order, and carry SMT patterns so that word
/// operations reduce to bit equations without further hints.

open Spec.CarryLess

module U32 = FStar.UInt32
module U64 = FStar.UInt64
module UInt = FStar.UInt
module Seq = FStar.Seq

/// Bit `k` of a word, for any integer `k`: false outside the word.
///
/// Opaque, as hacl-pulse's `lebit` is, so that no proof sees `FStar.UInt.nth`: every fact about it below is a lemma
/// with an SMT pattern.
/// https://github.com/FStarLang/hacl-pulse/blob/635c0d27561e05ef0c242db692faef1c09a4c9ab/spec/Spec.CLMUL.fst#L57-L64
[@@"opaque_to_smt"]
let bit (a: U64.t) (k: int) : bool =
  0 <= k && k < 64 && UInt.nth #64 (U64.v a) (63 - k)

let bit_out (a: U64.t) (k: int)
  : Lemma (requires k < 0 \/ k >= 64) (ensures bit a k == false) [SMTPat (bit a k)]
  = reveal_opaque (`%bit) bit

let kpoly (a: U64.t) : poly = Seq.init 64 (fun k -> bit a k)

let kpoly_get (a: U64.t) (k: int)
  : Lemma (pget (kpoly a) k == bit a k) [SMTPat (pget (kpoly a) k)]
  = ()

let kpoly_len (a: U64.t) : Lemma (Seq.length (kpoly a) == 64) [SMTPat (kpoly a)] = ()

let bit_xor (a b: U64.t) (k: int)
  : Lemma (bit (U64.logxor a b) k == (bit a k <> bit b k)) [SMTPat (bit (U64.logxor a b) k)]
  = reveal_opaque (`%bit) bit;
    if 0 <= k && k < 64 then UInt.logxor_definition #64 (U64.v a) (U64.v b) (63 - k)

let bit_and (a b: U64.t) (k: int)
  : Lemma (bit (U64.logand a b) k == (bit a k && bit b k)) [SMTPat (bit (U64.logand a b) k)]
  = reveal_opaque (`%bit) bit;
    if 0 <= k && k < 64 then UInt.logand_definition #64 (U64.v a) (U64.v b) (63 - k)

let bit_or (a b: U64.t) (k: int)
  : Lemma (bit (U64.logor a b) k == (bit a k || bit b k)) [SMTPat (bit (U64.logor a b) k)]
  = reveal_opaque (`%bit) bit;
    if 0 <= k && k < 64 then UInt.logor_definition #64 (U64.v a) (U64.v b) (63 - k)

/// A left shift by `s` is multiplication by `x^s`, truncated to the word.
let bit_shl (a: U64.t) (s: U32.t { U32.v s < 64 }) (k: int)
  : Lemma (bit (U64.shift_left a s) k == (0 <= k && k < 64 && bit a (k - U32.v s)))
          [SMTPat (bit (U64.shift_left a s) k)]
  = reveal_opaque (`%bit) bit;
    if 0 <= k && k < 64 then begin
      let i = 63 - k in
      if i >= 64 - U32.v s then UInt.shift_left_lemma_1 #64 (U64.v a) (U32.v s) i
      else UInt.shift_left_lemma_2 #64 (U64.v a) (U32.v s) i
    end

/// A right shift by `s` is division by `x^s`, dropping the low terms.
let bit_shr (a: U64.t) (s: U32.t { U32.v s < 64 }) (k: int)
  : Lemma (bit (U64.shift_right a s) k == (0 <= k && k < 64 && bit a (k + U32.v s)))
          [SMTPat (bit (U64.shift_right a s) k)]
  = reveal_opaque (`%bit) bit;
    if 0 <= k && k < 64 then begin
      let i = 63 - k in
      if i < U32.v s then UInt.shift_right_lemma_1 #64 (U64.v a) (U32.v s) i
      else UInt.shift_right_lemma_2 #64 (U64.v a) (U32.v s) i
    end

let bit_zero (k: int) : Lemma (bit 0uL k == false) [SMTPat (bit 0uL k)] =
  reveal_opaque (`%bit) bit;
  if 0 <= k && k < 64 then UInt.zero_nth_lemma #64 (63 - k)

/// Words with the same bits are equal.
let bit_ext (a b: U64.t)
  : Lemma (requires forall (k: nat). k < 64 ==> bit a k == bit b k) (ensures a == b)
  = reveal_opaque (`%bit) bit;
    let aux (i: nat { i < 64 }) : Lemma (UInt.nth #64 (U64.v a) i == UInt.nth #64 (U64.v b) i) =
      assert (bit a (63 - i) == bit b (63 - i))
    in
    FStar.Classical.forall_intro aux;
    UInt.nth_lemma #64 (U64.v a) (U64.v b);
    U64.v_inj a b
