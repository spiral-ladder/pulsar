module LeanVm.Clmul

/// The 64x64 carry-less product, the one primitive under all of K's and E's arithmetic.
///
/// Where the C compiler targets a carry-less multiply instruction (PMULL on AArch64 with the crypto extension,
/// PCLMULQDQ on x86-64), the product is that instruction, behind two axioms in `c/leanvm_clmul.h`. Elsewhere it is
/// `clmul_portable`, a loop over the bits of one operand that is proved here. The choice is the preprocessor's:
/// `hw` prints as `#if`, so there is no run-time test and both branches inline.
///
/// The leanVM Rust verifier and the Low* port compute the product with integer multiplies on masked operands and a
/// bit reversal for the high half, about forty instructions. One PMULL replaces all of it.

open FStar.Attributes
open Spec.CarryLess
open LeanVm.Spec.Bits

module U32 = FStar.UInt32
module U64 = FStar.UInt64

type wide = { lo: U64.t; hi: U64.t }

/// `w` is the product of `a` and `b`: coefficient `k` in `lo`, coefficient `k + 64` in `hi`.
let is_clmul (a b: U64.t) (w: wide) : prop =
  forall (k: int). 0 <= k /\ k < 64 ==>
    bit w.lo k == conv (kpoly a) (kpoly b) k /\ bit w.hi k == conv (kpoly a) (kpoly b) (k + 64)

/// {2 The instruction}
///
/// Trusted: the axioms say the instruction computes the polynomial product, which `test/test.zig` checks against
/// `clmul_portable` on random operands. Each axiom is one coefficient equation against `Spec.CarryLess.conv`, the
/// form hacl-pulse states its PCLMULQDQ axioms in:
/// https://github.com/FStarLang/hacl-pulse/blob/635c0d27561e05ef0c242db692faef1c09a4c9ab/lib/Hacl.Vec128.fst#L214-L245
///
/// `hw` is a compile-time switch printed as `#if`, as hacl-pulse's `x86_64` flag is:
/// https://github.com/FStarLang/hacl-pulse/blob/635c0d27561e05ef0c242db692faef1c09a4c9ab/lib/Hacl.X64.fst#L47-L48
/// `c/leanvm_clmul.h` defines `LEANVM_CLMUL_HW` exactly when it defines the two functions.

[@@custard_c_ifdef "defined(LEANVM_CLMUL_HW)"]
assume val hw : bool

[@@custard_extern "LeanVm_clmul_hw_lo"; custard_c_header "leanvm_clmul.h"]
assume val clmul_hw_lo (a b: U64.t)
  : r: U64.t { forall (k: int). 0 <= k /\ k < 64 ==> bit r k == conv (kpoly a) (kpoly b) k }

[@@custard_extern "LeanVm_clmul_hw_hi"; custard_c_header "leanvm_clmul.h"]
assume val clmul_hw_hi (a b: U64.t)
  : r: U64.t { forall (k: int). 0 <= k /\ k < 64 ==> bit r k == conv (kpoly a) (kpoly b) (k + 64) }

/// {2 The portable loop}
///
/// The operands are public, so the loop branches on bits of `a`; hacl-pulse's portable GF(2^128) multiply masks both
/// branches instead because its operands are secret:
/// https://github.com/FStarLang/hacl-pulse/blob/635c0d27561e05ef0c242db692faef1c09a4c9ab/code/aes/Hacl.AES.GF128.fst#L510

let bit_one (k: int) : Lemma (bit 1uL k == (k = 0)) =
  reveal_opaque (`%bit) bit;
  if 0 <= k && k < 64 then FStar.UInt.one_nth_lemma #64 (63 - k)

/// Testing bit `i` with a shift and a mask.
let test_bit (a: U64.t) (i: U32.t { U32.v i < 64 })
  : r: bool { r == bit a (U32.v i) }
  = let t = U64.logand (U64.shift_right a i) 1uL in
    FStar.Classical.forall_intro bit_one;
    if bit a (U32.v i) then begin
      assert (bit t 0);
      assert (t <> 0uL)
    end else
      bit_ext t 0uL;
    t <> 0uL

/// The low and high parts of the first `i` terms of the convolution over `a`'s bits.
let partial_lo (a b: U64.t) (k: int) : int -> bool = fun j -> bit a j && bit b (k - j)
let partial_hi (a b: U64.t) (k: int) : int -> bool = fun j -> bit a j && bit b (k + 64 - j)

let loop_inv (a b: U64.t) (i: nat) (w: wide) : prop =
  forall (k: int). 0 <= k /\ k < 64 ==>
    bit w.lo k == xsum (partial_lo a b k) 0 i /\ bit w.hi k == xsum (partial_hi a b k) 0 i

/// The part of `b * x^i` above bit 63.
let spill (b: U64.t) (i: U32.t { U32.v i < 64 })
  : r: U64.t { forall (k: int). 0 <= k /\ k < 64 ==> bit r k == bit b (k + 64 - U32.v i) }
  = if U32.eq i 0ul then 0uL else U64.shift_right b (U32.sub 64ul i)

/// One step: xor in `b * x^i` when bit `i` of `a` is set.
let loop_step (a b: U64.t) (i: U32.t { U32.v i < 64 }) (w: wide { loop_inv a b (U32.v i) w })
  : r: wide { loop_inv a b (U32.v i + 1) r }
  = let iv = U32.v i in
    if test_bit a i then begin
      let lo = U64.logxor w.lo (U64.shift_left b i) in
      let hi = U64.logxor w.hi (spill b i) in
      let aux (k: int) : Lemma (requires 0 <= k /\ k < 64)
                               (ensures bit lo k == xsum (partial_lo a b k) 0 (iv + 1) /\
                                        bit hi k == xsum (partial_hi a b k) 0 (iv + 1)) =
        assert (bit w.lo k == xsum (partial_lo a b k) 0 iv);
        assert (bit w.hi k == xsum (partial_hi a b k) 0 iv);
        assert (xsum (partial_lo a b k) 0 (iv + 1) == (partial_lo a b k iv <> xsum (partial_lo a b k) 0 iv));
        assert (xsum (partial_hi a b k) 0 (iv + 1) == (partial_hi a b k iv <> xsum (partial_hi a b k) 0 iv))
      in
      FStar.Classical.forall_intro (FStar.Classical.move_requires aux);
      { lo; hi }
    end else begin
      let aux (k: int) : Lemma (requires 0 <= k /\ k < 64)
                               (ensures bit w.lo k == xsum (partial_lo a b k) 0 (iv + 1) /\
                                        bit w.hi k == xsum (partial_hi a b k) 0 (iv + 1)) =
        assert (xsum (partial_lo a b k) 0 (iv + 1) == (partial_lo a b k iv <> xsum (partial_lo a b k) 0 iv));
        assert (xsum (partial_hi a b k) 0 (iv + 1) == (partial_hi a b k iv <> xsum (partial_hi a b k) 0 iv))
      in
      FStar.Classical.forall_intro (FStar.Classical.move_requires aux);
      w
    end

#push-options "--fuel 0 --ifuel 0"
let rec clmul_loop (a b: U64.t) (i: U32.t { U32.v i <= 64 }) (w: wide { loop_inv a b (U32.v i) w })
  : Tot (r: wide { loop_inv a b 64 r }) (decreases (64 - U32.v i))
  = if U32.eq i 64ul then w
    else clmul_loop a b (U32.add i 1ul) (loop_step a b i w)
#pop-options

let clmul_portable (a b: U64.t) : w: wide { is_clmul a b w } =
  let w = clmul_loop a b 0ul { lo = 0uL; hi = 0uL } in
  let aux (k: int) : Lemma (requires 0 <= k /\ k < 64)
                           (ensures bit w.lo k == conv (kpoly a) (kpoly b) k /\
                                    bit w.hi k == conv (kpoly a) (kpoly b) (k + 64)) =
    conv_def (kpoly a) (kpoly b) k (partial_lo a b k);
    conv_def (kpoly a) (kpoly b) (k + 64) (partial_hi a b k)
  in
  FStar.Classical.forall_intro (FStar.Classical.move_requires aux);
  w

/// {2 The product}

inline_for_extraction
let clmul (a b: U64.t) : w: wide { is_clmul a b w } =
  if hw then { lo = clmul_hw_lo a b; hi = clmul_hw_hi a b } else clmul_portable a b
