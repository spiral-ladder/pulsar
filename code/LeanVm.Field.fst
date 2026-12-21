module LeanVm.Field

/// Arithmetic in K = GF(2^64) and E = K[y]/(y^2 + x y + 1), on 64-bit words, each operation proved to compute the
/// product or sum that `LeanVm.Spec.Field` defines.
///
/// Every multiplication is a carry-less product (`LeanVm.Clmul.clmul`) followed by `reduce`. Squaring is the same
/// product with equal operands: with the instruction available that is one PMULL, cheaper than the Low* port's bit
/// spreading, and it needs no proof of its own.

open Spec.CarryLess
open LeanVm.Spec.Bits
open LeanVm.Spec.Conv
open LeanVm.Spec.Field
open LeanVm.Clmul

module Seq = FStar.Seq
module U32 = FStar.UInt32
module U64 = FStar.UInt64

type k = U64.t

/// {2 Wide words}

/// The 128 coefficients of a wide word, `lo` below `hi`.
let wpoly (w: wide) : poly = Seq.init 128 (fun k -> if k < 64 then bit w.lo k else bit w.hi (k - 64))

let wpoly_get (w: wide) (k: int)
  : Lemma (pget (wpoly w) k == (if k < 64 then bit w.lo k else bit w.hi (k - 64)))
  = ()

/// A carry-less product's coefficients are the polynomial product's.
let clmul_wpoly (a b: U64.t) (w: wide)
  : Lemma (requires is_clmul a b w) (ensures peq (wpoly w) (pmul (kpoly a) (kpoly b)))
  = let aux (k: int) : Lemma (pget (wpoly w) k == pget (pmul (kpoly a) (kpoly b)) k) =
      wpoly_get w k;
      pmul_get (kpoly a) (kpoly b) k;
      if k < 0 then conv_zero_lo (kpoly a) (kpoly b) k
      else if k >= 128 then conv_zero_hi (kpoly a) (kpoly b) k
    in
    FStar.Classical.forall_intro aux

inline_for_extraction
let wxor (a b: wide) : wide = { lo = U64.logxor a.lo b.lo; hi = U64.logxor a.hi b.hi }

let wpoly_xor_at (a b: wide) (i: int)
  : Lemma (pget (wpoly (wxor a b)) i == (pget (wpoly a) i <> pget (wpoly b) i))
  = wpoly_get (wxor a b) i; wpoly_get a i; wpoly_get b i

/// {2 Reduction}
///
/// `x^64 = x^4 + x^3 + x + 1` modulo the field polynomial, so the high word `h` folds down as `h + h x + h x^3 + h x^4`.
/// The three shifted copies reach past bit 63 by up to four bits, `s = h >> 63 + h >> 61 + h >> 60`; folding those
/// once more lands below bit 8 and is final. Together the quotient is `f = h + s`.

/// The reduction on coefficients, given the bits of `s`, `f` and `r`.
#push-options "--z3rlimit 50"
let reduce_cong_bits (w: wide) (s f r: U64.t)
  : Lemma (requires
             (forall (j: int). bit s j ==
               (0 <= j && j < 64 &&
                (((j = 0 && bit w.hi 63) <> (j <= 2 && bit w.hi (61 + j))) <> (j <= 3 && bit w.hi (60 + j))))) /\
             (forall (j: int). bit f j == (bit w.hi j <> bit s j)) /\
             (forall (j: int). bit r j ==
               (0 <= j && j < 64 &&
                ((((bit w.lo j <> bit f j) <> bit f (j - 1)) <> bit f (j - 3)) <> bit f (j - 4)))))
          (ensures cong_by (wpoly w) (kpoly r) (kpoly f))
  = let aux (k: int) : Lemma (pget (padd (wpoly w) (kpoly r)) k == pget (pmul (kpoly f) modulus) k) =
      wpoly_get w k;
      padd_get (wpoly w) (kpoly r) k;
      pmul_get (kpoly f) modulus k;
      conv_modulus (kpoly f) k;
      if k < 0 then ()
      else if k < 64 then ()
      else if k < 128 then begin
        // hi_j = f_(k-1) + f_(k-3) + f_(k-4) + f_j: the first three are the spill bits of `s`, read off `f`'s top four
        // bits, which equal `h`'s because `s` has none there.
        let j = k - 64 in
        assert (bit s 60 == false /\ bit s 61 == false /\ bit s 62 == false /\ bit s 63 == false);
        assert (bit f 60 == bit w.hi 60 /\ bit f 61 == bit w.hi 61 /\ bit f 62 == bit w.hi 62 /\ bit f 63 == bit w.hi 63);
        if j = 0 then assert (bit s 0 == ((bit w.hi 63 <> bit w.hi 61) <> bit w.hi 60))
        else if j = 1 then assert (bit s 1 == (bit w.hi 62 <> bit w.hi 61))
        else if j = 2 then assert (bit s 2 == (bit w.hi 63 <> bit w.hi 62))
        else if j = 3 then assert (bit s 3 == bit w.hi 63)
        else assert (bit s j == false)
      end
      else assert (bit f (k - 64) == false)
    in
    FStar.Classical.forall_intro aux
#pop-options

inline_for_extraction
let spill_of (h: U64.t)
  : s: U64.t { forall (j: int). bit s j ==
                 (0 <= j && j < 64 &&
                  (((j = 0 && bit h 63) <> (j <= 2 && bit h (61 + j))) <> (j <= 3 && bit h (60 + j)))) }
  = let s = U64.logxor (U64.logxor (U64.shift_right h 63ul) (U64.shift_right h 61ul)) (U64.shift_right h 60ul) in
    let aux (j: int) : Lemma (bit s j ==
                 (0 <= j && j < 64 &&
                  (((j = 0 && bit h 63) <> (j <= 2 && bit h (61 + j))) <> (j <= 3 && bit h (60 + j))))) =
      let a = U64.shift_right h 63ul in
      let b = U64.shift_right h 61ul in
      let c = U64.shift_right h 60ul in
      bit_xor (U64.logxor a b) c j;
      bit_xor a b j;
      bit_shr h 63ul j; bit_shr h 61ul j; bit_shr h 60ul j;
      if 0 <= j && j < 64 then begin
        if j >= 1 then bit_out h (j + 63);
        if j >= 3 then bit_out h (j + 61);
        if j >= 4 then bit_out h (j + 60)
      end
    in
    FStar.Classical.forall_intro aux;
    s

inline_for_extraction
let fold_of (lo f: U64.t)
  : r: U64.t { forall (j: int). bit r j ==
                 (0 <= j && j < 64 && ((((bit lo j <> bit f j) <> bit f (j - 1)) <> bit f (j - 3)) <> bit f (j - 4))) }
  = let r = U64.logxor (U64.logxor (U64.logxor (U64.logxor lo f) (U64.shift_left f 1ul)) (U64.shift_left f 3ul))
                       (U64.shift_left f 4ul) in
    let aux (j: int) : Lemma (bit r j ==
                 (0 <= j && j < 64 && ((((bit lo j <> bit f j) <> bit f (j - 1)) <> bit f (j - 3)) <> bit f (j - 4))))
      = let x1 = U64.logxor lo f in
        let x2 = U64.logxor x1 (U64.shift_left f 1ul) in
        let x3 = U64.logxor x2 (U64.shift_left f 3ul) in
        bit_xor x3 (U64.shift_left f 4ul) j;
        bit_xor x2 (U64.shift_left f 3ul) j;
        bit_xor x1 (U64.shift_left f 1ul) j;
        bit_xor lo f j;
        bit_shl f 1ul j; bit_shl f 3ul j; bit_shl f 4ul j;
        if j < 0 || j >= 64 then begin bit_out lo j; bit_out f j end
    in
    FStar.Classical.forall_intro aux;
    r

inline_for_extraction
let xor_of (a b: U64.t) : r: U64.t { forall (j: int). bit r j == (bit a j <> bit b j) } =
  let r = U64.logxor a b in
  FStar.Classical.forall_intro (bit_xor a b);
  r

let short_kpoly (a: U64.t) : Lemma (short (kpoly a)) =
  let aux (k: int) : Lemma (k >= 64 ==> pget (kpoly a) k == false) = if k >= 64 then bit_out a k in
  FStar.Classical.forall_intro aux

let reduce (w: wide) : r: U64.t { is_rem (wpoly w) (kpoly r) } =
  let s = spill_of w.hi in
  let f = xor_of w.hi s in
  let r = fold_of w.lo f in
  reduce_cong_bits w s f r;
  short_kpoly r;
  assert (cong (wpoly w) (kpoly r));
  r

/// {2 K}

let k_mul (a b: k) : r: k { is_kmul (kpoly a) (kpoly b) (kpoly r) } =
  let w = clmul a b in
  clmul_wpoly a b w;
  let r = reduce w in
  rem_peq (wpoly w) (pmul (kpoly a) (kpoly b)) (kpoly r);
  r

let k_square (a: k) : r: k { is_kmul (kpoly a) (kpoly a) (kpoly r) } = k_mul a a

/// {2 Products of words have no coefficient at 127}

let conv_top (a b: U64.t) : Lemma (conv (kpoly a) (kpoly b) 127 == false) =
  let f : int -> bool = fun i -> pget (kpoly a) i && pget (kpoly b) (127 - i) in
  conv_def (kpoly a) (kpoly b) 127 f;
  let z (i: int) : Lemma (0 <= i /\ i < 64 ==> f i == false) = if 0 <= i && i < 64 then bit_out b (127 - i) in
  FStar.Classical.forall_intro z;
  xsum_zero f 0 64

/// {2 Multiplication by x}

/// `w << 1` across the two words: the product with `x`, before reduction.
inline_for_extraction
let wshl1 (a: wide) : wide =
  { lo = U64.shift_left a.lo 1ul; hi = U64.logor (U64.shift_left a.hi 1ul) (U64.shift_right a.lo 63ul) }

let x_is_mono (i: int) : Lemma (pget x_poly i == pget (mono 1) i) = ()

let times_x_coeff (p: poly) (i: int) : Lemma (pget (pmul x_poly p) i == pget p (i - 1)) =
  pmul_get x_poly p i;
  conv_comm x_poly p i;
  FStar.Classical.forall_intro x_is_mono;
  conv_ext_right p x_poly (mono 1) i;
  conv_mono p 1 i

let wshl1_wpoly (a: wide)
  : Lemma (requires bit a.hi 63 == false) (ensures peq (wpoly (wshl1 a)) (pmul x_poly (wpoly a)))
  = let aux (i: int) : Lemma (pget (wpoly (wshl1 a)) i == pget (pmul x_poly (wpoly a)) i) =
      wpoly_get (wshl1 a) i;
      wpoly_get a (i - 1);
      times_x_coeff (wpoly a) i;
      if i > 128 then bit_out a.hi (i - 65)
    in
    FStar.Classical.forall_intro aux

/// `x * a`: the word shifted up one, its top bit folded back by `reduce`.
let times_x (a: k) : r: k { is_kmul x_poly (kpoly a) (kpoly r) } =
  let w = { lo = U64.shift_left a 1ul; hi = U64.shift_right a 63ul } in
  let same (i: int) : Lemma (pget (wpoly w) i == pget (pmul x_poly (kpoly a)) i) =
    wpoly_get w i;
    times_x_coeff (kpoly a) i;
    if i >= 65 then bit_out a (i - 1)
  in
  FStar.Classical.forall_intro same;
  let r = reduce w in
  rem_peq (wpoly w) (pmul x_poly (kpoly a)) (kpoly r);
  r

/// {2 E}

type e = { c0: k; c1: k }

let epoly_of (a: e) : epoly = { e0 = kpoly a.c0; e1 = kpoly a.c1 }

inline_for_extraction
let zero : e = { c0 = 0uL; c1 = 0uL }

inline_for_extraction
let one : e = { c0 = 1uL; c1 = 0uL }

let e_add (a b: e)
  : r: e { peq (kpoly r.c0) (padd (kpoly a.c0) (kpoly b.c0)) /\ peq (kpoly r.c1) (padd (kpoly a.c1) (kpoly b.c1)) }
  = let r = { c0 = U64.logxor a.c0 b.c0; c1 = U64.logxor a.c1 b.c1 } in
    FStar.Classical.forall_intro (padd_get (kpoly a.c0) (kpoly b.c0));
    FStar.Classical.forall_intro (padd_get (kpoly a.c1) (kpoly b.c1));
    r

/// The coefficients of the sum of two words.
let kpoly_xor (a b: U64.t) : Lemma (peq (kpoly (U64.logxor a b)) (padd (kpoly a) (kpoly b))) =
  FStar.Classical.forall_intro (padd_get (kpoly a) (kpoly b))

/// `(a0 + a1)(b0 + b1) + a0 b0 + a1 b1 = a0 b1 + a1 b0`, coefficient by coefficient.
let karatsuba_middle (a0 a1 b0 b1: U64.t) (k: int)
  : Lemma (conv (kpoly (U64.logxor a0 a1)) (kpoly (U64.logxor b0 b1)) k ==
           (((conv (kpoly a0) (kpoly b0) k <> conv (kpoly a0) (kpoly b1) k) <>
             conv (kpoly a1) (kpoly b0) k) <> conv (kpoly a1) (kpoly b1) k))
  = let sa = padd (kpoly a0) (kpoly a1) in
    let sb = padd (kpoly b0) (kpoly b1) in
    kpoly_xor a0 a1;
    kpoly_xor b0 b1;
    conv_peq (kpoly (U64.logxor a0 a1)) sa (kpoly (U64.logxor b0 b1)) sb k 64;
    conv_add_left (kpoly a0) (kpoly a1) sb k 64;
    conv_add_right (kpoly a0) (kpoly b0) (kpoly b1) k;
    conv_add_right (kpoly a1) (kpoly b0) (kpoly b1) k

/// The two unreduced coefficients of an E product.
let t0_of (a b: e) : poly = padd (pmul (kpoly a.c0) (kpoly b.c0)) (pmul (kpoly a.c1) (kpoly b.c1))

let t1_of (a b: e) : poly =
  padd (padd (pmul (kpoly a.c0) (kpoly b.c1)) (pmul (kpoly a.c1) (kpoly b.c0)))
       (pmul x_poly (pmul (kpoly a.c1) (kpoly b.c1)))

let e_mul_lo (a b: e) (p0 p1: wide)
  : Lemma (requires is_clmul a.c0 b.c0 p0 /\ is_clmul a.c1 b.c1 p1) (ensures peq (wpoly (wxor p0 p1)) (t0_of a b))
  = clmul_wpoly a.c0 b.c0 p0;
    clmul_wpoly a.c1 b.c1 p1;
    let aux (i: int) : Lemma (pget (wpoly (wxor p0 p1)) i == pget (t0_of a b) i) =
      wpoly_xor_at p0 p1 i;
      assert (pget (wpoly p0) i == pget (pmul (kpoly a.c0) (kpoly b.c0)) i);
      assert (pget (wpoly p1) i == pget (pmul (kpoly a.c1) (kpoly b.c1)) i);
      padd_get (pmul (kpoly a.c0) (kpoly b.c0)) (pmul (kpoly a.c1) (kpoly b.c1)) i
    in
    FStar.Classical.forall_intro aux

let hi_sum_of (p0 p1 ps: wide) : wide = wxor (wxor (wxor ps p0) p1) (wshl1 p1)

#push-options "--z3rlimit 20"
let e_mul_hi_at (a b: e) (p0 p1 ps: wide) (i: int)
  : Lemma (requires peq (wpoly p0) (pmul (kpoly a.c0) (kpoly b.c0)) /\
                    peq (wpoly p1) (pmul (kpoly a.c1) (kpoly b.c1)) /\
                    peq (wpoly ps) (pmul (kpoly (U64.logxor a.c0 a.c1)) (kpoly (U64.logxor b.c0 b.c1))) /\
                    peq (wpoly (wshl1 p1)) (pmul x_poly (wpoly p1)))
          (ensures pget (wpoly (hi_sum_of p0 p1 ps)) i == pget (t1_of a b) i)
  = let a0 = kpoly a.c0 in let a1 = kpoly a.c1 in
    let b0 = kpoly b.c0 in let b1 = kpoly b.c1 in
    wpoly_xor_at (wxor (wxor ps p0) p1) (wshl1 p1) i;
    wpoly_xor_at (wxor ps p0) p1 i;
    wpoly_xor_at ps p0 i;
    assert (pget (wpoly p0) i == pget (pmul a0 b0) i);
    assert (pget (wpoly p1) i == pget (pmul a1 b1) i);
    assert (pget (wpoly ps) i == pget (pmul (kpoly (U64.logxor a.c0 a.c1)) (kpoly (U64.logxor b.c0 b.c1))) i);
    assert (pget (wpoly (wshl1 p1)) i == pget (pmul x_poly (wpoly p1)) i);
    times_x_coeff (wpoly p1) i;
    times_x_coeff (pmul a1 b1) i;
    assert (pget (wpoly p1) (i - 1) == pget (pmul a1 b1) (i - 1));
    karatsuba_middle a.c0 a.c1 b.c0 b.c1 i;
    pmul_get a0 b0 i; pmul_get a0 b1 i; pmul_get a1 b0 i; pmul_get a1 b1 i;
    pmul_get (kpoly (U64.logxor a.c0 a.c1)) (kpoly (U64.logxor b.c0 b.c1)) i;
    padd_get (pmul a0 b1) (pmul a1 b0) i;
    padd_get (padd (pmul a0 b1) (pmul a1 b0)) (pmul x_poly (pmul a1 b1)) i
#pop-options

let e_mul_hi (a b: e) (p0 p1 ps: wide)
  : Lemma (requires is_clmul a.c0 b.c0 p0 /\ is_clmul a.c1 b.c1 p1 /\
                    is_clmul (U64.logxor a.c0 a.c1) (U64.logxor b.c0 b.c1) ps)
          (ensures peq (wpoly (hi_sum_of p0 p1 ps)) (t1_of a b))
  = clmul_wpoly a.c0 b.c0 p0;
    clmul_wpoly a.c1 b.c1 p1;
    clmul_wpoly (U64.logxor a.c0 a.c1) (U64.logxor b.c0 b.c1) ps;
    conv_top a.c1 b.c1;
    wshl1_wpoly p1;
    FStar.Classical.forall_intro (FStar.Classical.move_requires (e_mul_hi_at a b p0 p1 ps))

let is_emul_intro (a b r: e)
  : Lemma (requires is_rem (t0_of a b) (kpoly r.c0) /\ is_rem (t1_of a b) (kpoly r.c1))
          (ensures is_emul (epoly_of a) (epoly_of b) (epoly_of r))
  = ()

/// Karatsuba: three products, `p0 = a0 b0`, `p1 = a1 b1` and `(a0 + a1)(b0 + b1)`, whose sum with `p0` and `p1` is
/// the middle term `a0 b1 + a1 b0`. Each coefficient of the result is reduced once, after `y^2 = x y + 1` has folded
/// `x p1` into the middle term.
let e_mul (a b: e) : r: e { is_emul (epoly_of a) (epoly_of b) (epoly_of r) } =
  let p0 = clmul a.c0 b.c0 in
  let p1 = clmul a.c1 b.c1 in
  let ps = clmul (U64.logxor a.c0 a.c1) (U64.logxor b.c0 b.c1) in
  let lo_sum = wxor p0 p1 in
  let hi_sum = hi_sum_of p0 p1 ps in
  e_mul_lo a b p0 p1;
  e_mul_hi a b p0 p1 ps;
  let c0 = reduce lo_sum in
  let c1 = reduce hi_sum in
  rem_peq (wpoly lo_sum) (t0_of a b) (kpoly c0);
  rem_peq (wpoly hi_sum) (t1_of a b) (kpoly c1);
  let r = { c0; c1 } in
  is_emul_intro a b r;
  r

/// `a0 a1 + a1 a0 = 0`, so a square's middle term is `x a1^2` alone.
let e_square_hi (a: e) (s1: wide)
  : Lemma (requires is_clmul a.c1 a.c1 s1) (ensures peq (wpoly (wshl1 s1)) (t1_of a a))
  = clmul_wpoly a.c1 a.c1 s1;
    conv_top a.c1 a.c1;
    wshl1_wpoly s1;
    let a0 = kpoly a.c0 in let a1 = kpoly a.c1 in
    let aux (i: int) : Lemma (pget (wpoly (wshl1 s1)) i == pget (t1_of a a) i) =
      assert (pget (wpoly (wshl1 s1)) i == pget (pmul x_poly (wpoly s1)) i);
      times_x_coeff (wpoly s1) i;
      times_x_coeff (pmul a1 a1) i;
      assert (pget (wpoly s1) (i - 1) == pget (pmul a1 a1) (i - 1));
      pmul_get a0 a1 i; pmul_get a1 a0 i;
      conv_comm a0 a1 i;
      padd_get (pmul a0 a1) (pmul a1 a0) i;
      padd_get (padd (pmul a0 a1) (pmul a1 a0)) (pmul x_poly (pmul a1 a1)) i
    in
    FStar.Classical.forall_intro aux

let e_square (a: e) : r: e { is_emul (epoly_of a) (epoly_of a) (epoly_of r) } =
  let s0 = clmul a.c0 a.c0 in
  let s1 = clmul a.c1 a.c1 in
  let lo_sum = wxor s0 s1 in
  let hi = wshl1 s1 in
  e_mul_lo a a s0 s1;
  e_square_hi a s1;
  let c0 = reduce lo_sum in
  let c1 = reduce hi in
  rem_peq (wpoly lo_sum) (t0_of a a) (kpoly c0);
  rem_peq (wpoly hi) (t1_of a a) (kpoly c1);
  let r = { c0; c1 } in
  is_emul_intro a a r;
  r

/// The product with an element of K, coefficientwise.
let e_mul_k (a: e) (b: k)
  : r: e { is_kmul (kpoly a.c0) (kpoly b) (kpoly r.c0) /\ is_kmul (kpoly a.c1) (kpoly b) (kpoly r.c1) }
  = { c0 = k_mul a.c0 b; c1 = k_mul a.c1 b }

/// `y -> y + x`: `c0 + x c1` and `c1`.
let frobenius (a: e) : r: e { is_frob (epoly_of a) (epoly_of r) } =
  let t = times_x a.c1 in
  let c0 = U64.logxor a.c0 t in
  short_kpoly a.c0;
  rem_add (pmul x_poly (kpoly a.c1)) (kpoly t) (kpoly a.c0);
  kpoly_xor a.c0 t;
  rem_peq_r (padd (kpoly a.c0) (pmul x_poly (kpoly a.c1))) (padd (kpoly a.c0) (kpoly t)) (kpoly c0);
  { c0; c1 = a.c1 }

/// {2 The operations as plain functions}
///
/// For specs and code that compute with field elements without reasoning about them: the refinements above, in every
/// product of a Horner loop, make the solver time out. Each is the function above, with its refinement hidden.

[@@"opaque_to_smt"]
let eadd (a b: e) : e = e_add a b

[@@"opaque_to_smt"]
let emul (a b: e) : e = e_mul a b

let eadd_spec (a b: e) : Lemma (eadd a b == e_add a b) = reveal_opaque (`%eadd) eadd
let emul_spec (a b: e) : Lemma (emul a b == e_mul a b) = reveal_opaque (`%emul) emul
