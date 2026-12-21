module LeanVm.Whir.Chunk

/// One query position from a sampled challenge: bits `[s, s + d)` of its 128 bits (`sampleQueriesAux`).

open LeanVm.Field
open LeanVm.Spec.Whir

module U32 = FStar.UInt32
module U64 = FStar.UInt64
module UI = FStar.UInt
module M = FStar.Math.Lemmas

/// Bits `[s, s + d)` of the challenge.
let chunk_val (c: e) (s d: nat) : nat = (e_to_nat c / pow2 s) % pow2 d

/// Below bit 64: the low word shifted, with the high word above it.
let div_low (c: e) (s: nat { s <= 64 })
  : Lemma (e_to_nat c / pow2 s == U64.v c.c0 / pow2 s + U64.v c.c1 * pow2 (64 - s))
  = M.pow2_plus (64 - s) s;
    M.paren_mul_right (U64.v c.c1) (pow2 (64 - s)) (pow2 s);
    M.lemma_div_plus (U64.v c.c0) (U64.v c.c1 * pow2 (64 - s)) (pow2 s)

/// From bit 64 on: the high word alone.
let div_high (c: e) (s: nat { s >= 64 })
  : Lemma (e_to_nat c / pow2 s == U64.v c.c1 / pow2 (s - 64))
  = M.pow2_plus 64 (s - 64);
    M.division_multiplication_lemma (e_to_nat c) (pow2 64) (pow2 (s - 64));
    M.lemma_div_plus (U64.v c.c0) (U64.v c.c1) (pow2 64);
    M.small_div (U64.v c.c0) (pow2 64)

let mask (d: U32.t { 0 < U32.v d /\ U32.v d < 64 }) : r: U64.t { U64.v r == pow2 (U32.v d) - 1 } =
  M.pow2_lt_compat 64 (U32.v d);
  M.small_mod (pow2 (U32.v d)) (pow2 64);
  U64.sub (U64.shift_left 1uL d) 1uL

let low_case (c: e) (s d: nat)
  : Lemma (requires 0 < d /\ s + d <= 64)
          (ensures chunk_val c s d == (U64.v c.c0 / pow2 s) % pow2 d)
  = div_low c s;
    M.pow2_plus (64 - s - d) d;
    M.paren_mul_right (U64.v c.c1) (pow2 (64 - s - d)) (pow2 d);
    M.lemma_mod_plus (U64.v c.c0 / pow2 s) (U64.v c.c1 * pow2 (64 - s - d)) (pow2 d)

#push-options "--z3rlimit 40"
let mid_case (c: e) (s d: nat) (t: nat)
  : Lemma (requires 0 < s /\ s < 64 /\ 64 < s + d /\ d < 64 /\
                    t == U64.v c.c0 / pow2 s + (U64.v c.c1 * pow2 (64 - s)) % pow2 64)
          (ensures chunk_val c s d == t % pow2 d)
  = div_low c s;
    let a = U64.v c.c0 / pow2 s in
    let x = U64.v c.c1 * pow2 (64 - s) in
    M.lemma_mod_add_distr a (x % pow2 64) (pow2 d);
    M.pow2_modulo_modulo_lemma_1 x d 64;
    M.lemma_mod_add_distr a x (pow2 d)
#pop-options

/// A word shifted left by `m` has no bits below `m`.
let shifted_low (c1: nat) (m: nat { m <= 64 }) (b: nat)
  : Lemma (requires b == (c1 * pow2 m) % pow2 64) (ensures b % pow2 m == 0)
  = M.pow2_modulo_modulo_lemma_1 (c1 * pow2 m) m 64;
    M.pow2_multiplication_modulo_lemma_1 c1 m m

#push-options "--z3rlimit 60"
/// Bits `[s, s + d)` of `c`, for `0 < d < 64` and `s + d <= 128`.
let chunk (c: e) (s d: U32.t)
  : Pure U64.t (requires 0 < U32.v d /\ U32.v d < 64 /\ U32.v s + U32.v d <= 128)
               (ensures fun r -> U64.v r == chunk_val c (U32.v s) (U32.v d))
  = let m = mask d in
    if U32.lte (U32.add s d) 64ul then begin
      low_case c (U32.v s) (U32.v d);
      let a = U64.shift_right c.c0 s in
      UI.logand_mask #64 (U64.v a) (U32.v d);
      U64.logand a m
    end else if U32.gte s 64ul then begin
      div_high c (U32.v s);
      let a = U64.shift_right c.c1 (U32.sub s 64ul) in
      UI.logand_mask #64 (U64.v a) (U32.v d);
      U64.logand a m
    end else begin
      let a = U64.shift_right c.c0 s in
      let b = U64.shift_left c.c1 (U32.sub 64ul s) in
      M.lemma_div_lt_nat (U64.v c.c0) 64 (U32.v s);
      shifted_low (U64.v c.c1) (64 - U32.v s) (U64.v b);
      UI.logor_disjoint #64 (U64.v b) (U64.v a) (64 - U32.v s);
      let t = U64.logor b a in
      UI.logor_commutative #64 (U64.v b) (U64.v a);
      mid_case c (U32.v s) (U32.v d) (U64.v t);
      UI.logand_mask #64 (U64.v t) (U32.v d);
      U64.logand t m
    end
#pop-options

/// Position `t` of a sample at depth `d`: bits `[t d, t d + d)`. Opaque, so that loops over `t` carry no products.
[@@"opaque_to_smt"]
let qpos (c: e) (d t: nat) : nat = chunk_val c (t * d) d

let qpos_def (c: e) (d t: nat) : Lemma (qpos c d t == chunk_val c (t * d) d) = reveal_opaque (`%qpos) qpos

#push-options "--z3rlimit 40"
/// Position `t` of the sample `c` at depth `d`, for `0 < d < 64` and `(t + 1) d <= 128`.
let chunk_at (c: e) (t d: U32.t)
  : Pure U64.t (requires 0 < U32.v d /\ U32.v d < 64 /\ (U32.v t + 1) * U32.v d <= 128)
               (ensures fun r -> U64.v r == qpos c (U32.v d) (U32.v t))
  = qpos_def c (U32.v d) (U32.v t);
    chunk c (U32.mul t d) d
#pop-options
