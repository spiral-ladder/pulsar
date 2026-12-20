module LeanVm.Field

/// `K = GF(2)[x]/(x^64 + x^4 + x^3 + x + 1)` and `E = K[y]/(y^2 + x y + 1)`, on 64-bit words.
/// Ported from leanVM `crates/verifier/src/field.rs` at c5ee9d239.

module U32 = FStar.UInt32
module U64 = FStar.UInt64

open FStar.UInt64

type k = U64.t

/// A 128-bit carry-less product as two words.
type wide = {
  lo: U64.t;
  hi: U64.t;
}

type e = {
  c0: U64.t;
  c1: U64.t;
}

let zero : e = { c0 = 0uL; c1 = 0uL }
let one : e = { c0 = 1uL; c1 = 0uL }

inline_for_extraction noextract
let wide_xor (a b: wide) : wide = { lo = a.lo ^^ b.lo; hi = a.hi ^^ b.hi }

inline_for_extraction noextract
let wide_shl1 (a: wide) : wide = { lo = a.lo <<^ 1ul; hi = (a.hi <<^ 1ul) |^ (a.lo >>^ 63ul) }

/// The low 64 bits of a 64x64 carry-less product, by integer multiplication: with both operands split into the four
/// classes of their bit positions mod 4, a coefficient below bit 60 sums at most 15 bits, so its carries stay below
/// the next bit of its class. One at bit 60 or above may sum 16, whose carry lands past bit 63. Masking each class
/// product to its own bits then leaves the parities.
[@@CInline]
let clmul_low (a b: U64.t) : U64.t =
  let m0 = 0x1111111111111111uL in
  let m1 = 0x2222222222222222uL in
  let m2 = 0x4444444444444444uL in
  let m3 = 0x8888888888888888uL in
  let x0 = a &^ m0 in
  let x1 = a &^ m1 in
  let x2 = a &^ m2 in
  let x3 = a &^ m3 in
  let y0 = b &^ m0 in
  let y1 = b &^ m1 in
  let y2 = b &^ m2 in
  let y3 = b &^ m3 in
  let z0 = (x0 *%^ y0) ^^ (x1 *%^ y3) ^^ (x2 *%^ y2) ^^ (x3 *%^ y1) in
  let z1 = (x0 *%^ y1) ^^ (x1 *%^ y0) ^^ (x2 *%^ y3) ^^ (x3 *%^ y2) in
  let z2 = (x0 *%^ y2) ^^ (x1 *%^ y1) ^^ (x2 *%^ y0) ^^ (x3 *%^ y3) in
  let z3 = (x0 *%^ y3) ^^ (x1 *%^ y2) ^^ (x2 *%^ y1) ^^ (x3 *%^ y0) in
  (z0 &^ m0) |^ (z1 &^ m1) |^ (z2 &^ m2) |^ (z3 &^ m3)

inline_for_extraction noextract
let swap_bits (x mask: U64.t) (s: U32.t{U32.v s < 64}) : U64.t =
  ((x >>^ s) &^ mask) |^ ((x &^ mask) <<^ s)

[@@CInline]
let reverse_bits (x: U64.t) : U64.t =
  let x = swap_bits x 0x5555555555555555uL 1ul in
  let x = swap_bits x 0x3333333333333333uL 2ul in
  let x = swap_bits x 0x0F0F0F0F0F0F0F0FuL 4ul in
  let x = swap_bits x 0x00FF00FF00FF00FFuL 8ul in
  let x = swap_bits x 0x0000FFFF0000FFFFuL 16ul in
  swap_bits x 0x00000000FFFFFFFFuL 32ul

/// 64x64 carry-less product: the high half is the low half of the bit-reversed operands' product, reversed back.
[@@CInline]
let clmul (a b: U64.t) : wide =
  let lo = clmul_low a b in
  let hi = reverse_bits (clmul_low (reverse_bits a) (reverse_bits b)) >>^ 1ul in
  { lo = lo; hi = hi }

/// The bits of a 32-bit value spread to the even positions of a word.
inline_for_extraction noextract
let spread32 (x: U64.t) : U64.t =
  let x = (x |^ (x <<^ 16ul)) &^ 0x0000FFFF0000FFFFuL in
  let x = (x |^ (x <<^ 8ul)) &^ 0x00FF00FF00FF00FFuL in
  let x = (x |^ (x <<^ 4ul)) &^ 0x0F0F0F0F0F0F0F0FuL in
  let x = (x |^ (x <<^ 2ul)) &^ 0x3333333333333333uL in
  (x |^ (x <<^ 1ul)) &^ 0x5555555555555555uL

/// The carry-less square: the bits of `a` spread to the even positions.
[@@CInline]
let spread (a: U64.t) : wide =
  { lo = spread32 (a &^ 0xFFFFFFFFuL); hi = spread32 (a >>^ 32ul) }

/// Reduce a 128-bit carry-less product modulo `x^64 + x^4 + x^3 + x + 1`.
[@@CInline]
let reduce (p: wide) : U64.t =
  let hi = p.hi in
  // The bits of `hi * 0x1B` shifted past x^63 wrap around once more, and that second fold is final.
  let spill = (hi >>^ 63ul) ^^ (hi >>^ 61ul) ^^ (hi >>^ 60ul) in
  let f = hi ^^ spill in
  p.lo ^^ f ^^ (f <<^ 1ul) ^^ (f <<^ 3ul) ^^ (f <<^ 4ul)

[@@CInline]
let k_mul (a b: k) : k = reduce (clmul a b)

[@@CInline]
let k_square (a: k) : k = reduce (spread a)

let rec k_square_n (a: k) (n: U32.t) : Tot k (decreases U32.v n) =
  if n = 0ul then a else k_square_n (k_square a) (U32.sub n 1ul)

/// `a^(2^64 - 2)` by Itoh-Tsujii, each `t_i = a^(2^i - 1)`; zero maps to zero.
let k_inv (a: k) : k =
  let t1 = a in
  let t2 = k_mul (k_square_n t1 1ul) t1 in
  let t3 = k_mul (k_square_n t2 1ul) t1 in
  let t6 = k_mul (k_square_n t3 3ul) t3 in
  let t12 = k_mul (k_square_n t6 6ul) t6 in
  let t24 = k_mul (k_square_n t12 12ul) t12 in
  let t48 = k_mul (k_square_n t24 24ul) t24 in
  let t60 = k_mul (k_square_n t48 12ul) t12 in
  let t63 = k_mul (k_square_n t60 3ul) t3 in
  k_square_n t63 1ul

/// `x * value` in K.
[@@CInline]
let times_x (value: U64.t) : U64.t =
  (value <<^ 1ul) ^^ ((0uL -%^ (value >>^ 63ul)) &^ 0x1BuL)

[@@CInline]
let e_of_k (a: k) : e = { c0 = a; c1 = 0uL }

[@@CInline]
let e_add (a b: e) : e = { c0 = a.c0 ^^ b.c0; c1 = a.c1 ^^ b.c1 }

/// Karatsuba: three base products, then y^2 = x y + 1 folds `a1 b1 y^2` back, the x a one-bit shift.
[@@CInline]
let e_mul (a b: e) : e =
  let p0 = clmul a.c0 b.c0 in
  let p1 = clmul a.c1 b.c1 in
  let middle = wide_xor (wide_xor (clmul (a.c0 ^^ a.c1) (b.c0 ^^ b.c1)) p0) p1 in
  { c0 = reduce (wide_xor p0 p1); c1 = reduce (wide_xor middle (wide_shl1 p1)) }

[@@CInline]
let e_mul_k (a: e) (b: k) : e = { c0 = k_mul a.c0 b; c1 = k_mul a.c1 b }

[@@CInline]
let e_square (a: e) : e =
  let s0 = spread a.c0 in
  let s1 = spread a.c1 in
  // y^2 = x y + 1.
  { c0 = reduce (wide_xor s0 s1); c1 = reduce (wide_shl1 s1) }

/// `a^(2^64)`: K is fixed, and y maps to its conjugate y + x.
[@@CInline]
let frobenius (a: e) : e = { c0 = a.c0 ^^ times_x a.c1; c1 = a.c1 }

let rec e_pow_loop (base out: e) (n: U64.t) : Tot e (decreases U64.v n) =
  if n = 0uL then out
  else
    let out = if U64.rem n 2uL = 1uL then e_mul out base else out in
    e_pow_loop (e_square base) out (U64.div n 2uL)

let e_pow (a: e) (exponent: U64.t) : e = e_pow_loop a one exponent

/// `a^(2^128 - 2)` through the norm to K: with `m` the conjugate, `a * m` lies in K. Zero maps to zero.
let e_inv (a: e) : e =
  let m = frobenius a in
  let norm = e_mul a m in
  e_mul m (e_of_k (k_inv norm.c0))
