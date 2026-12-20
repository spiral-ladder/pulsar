module LeanVm.Multilinear

/// Multilinear and stacking helpers, and multiplication by a fixed element through tables.
/// Ported from leanVM `crates/verifier/src/multilinear.rs` and `field.rs` (`Scaled`, `powers`) at c5ee9d239.

module B = LowStar.Buffer
module HS = FStar.HyperStack
module ST = FStar.HyperStack.ST
module U32 = FStar.UInt32
module U64 = FStar.UInt64
module Cast = FStar.Int.Cast

open FStar.HyperStack.ST
open LowStar.BufferOps
open FStar.Mul
open LeanVm.Field

/// The largest log size of a table, the memory or the stack.
inline_for_extraction noextract
let max_log = 30

inline_for_extraction noextract
let pow2_u32 (k: U32.t{U32.v k < 32}) : r:U32.t{U32.v r == pow2 (U32.v k)} =
  FStar.UInt.shift_left_value_lemma #32 1 (U32.v k);
  FStar.Math.Lemmas.pow2_lt_compat 32 (U32.v k);
  FStar.Math.Lemmas.small_mod (pow2 (U32.v k)) (pow2 32);
  U32.shift_left 1ul k

(* Scaled: `r * x^(6 j) * y^t * n` tabulated for every 6-bit window value `n`. *)

/// Two limbs of eleven 6-bit windows, 64 entries each.
inline_for_extraction noextract
let scaled_len = 1408ul

type scaled = B.lbuffer e 1408

inline_for_extraction noextract
let times_x_e (a: e) : e = { c0 = times_x a.c0; c1 = times_x a.c1 }

/// `a * y`, with y^2 = x y + 1.
inline_for_extraction noextract
let times_y (a: e) : e = { c0 = a.c1; c1 = U64.logxor a.c0 (times_x a.c1) }

/// Entries `half..2 half` of a table: entries `0..half` plus `power`.
inline_for_extraction noextract
let fill_half (tables: scaled) (t: U32.t{U32.v t + 64 <= 1408})
  (half: U32.t{0 < U32.v half /\ 2 * U32.v half <= 64}) (power: e)
: Stack unit
  (requires fun h -> B.live h tables)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer tables) h0 h1)
=
  let h0 = ST.get () in
  C.Loops.for 0ul half (fun h _ -> B.live h tables /\ B.modifies (B.loc_buffer tables) h0 h) (fun low ->
    let value = tables.(U32.add t low) in
    tables.(U32.add t (U32.add half low)) <- e_add value power)

type window_powers = { q0: e; q1: e; q2: e; q3: e; q4: e; q5: e }

/// `monomial * x^(6 w + bit)` for each bit of the window.
inline_for_extraction noextract
let window_powers_of (monomial: e) (w: U32.t{U32.v w < 11}) : window_powers =
  let q0 = e_mul_k monomial (U64.shift_left 1uL (U32.mul 6ul w)) in
  let q1 = times_x_e q0 in
  let q2 = times_x_e q1 in
  let q3 = times_x_e q2 in
  let q4 = times_x_e q3 in
  { q0 = q0; q1 = q1; q2 = q2; q3 = q3; q4 = q4; q5 = times_x_e q4 }

/// The table of window `w` of the limb whose tables start at `limb_base`.
inline_for_extraction noextract
let scaled_window (tables: scaled) (limb_base: U32.t{U32.v limb_base == 0 \/ U32.v limb_base == 11})
  (monomial: e) (w: U32.t{U32.v w < 11})
: Stack unit
  (requires fun h -> B.live h tables)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer tables) h0 h1)
=
  let t = U32.mul (U32.add limb_base w) 64ul in
  let p = window_powers_of monomial w in
  fill_half tables t 1ul p.q0;
  fill_half tables t 2ul p.q1;
  fill_half tables t 4ul p.q2;
  fill_half tables t 8ul p.q3;
  fill_half tables t 16ul p.q4;
  fill_half tables t 32ul p.q5

let scaled_new (r: e) (tables: scaled) : Stack unit
  (requires fun h -> B.live h tables)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer tables) h0 h1)
=
  B.fill tables zero scaled_len;
  let h0 = ST.get () in
  let inv (h: HS.mem) (_: nat) = B.live h tables /\ B.modifies (B.loc_buffer tables) h0 h in
  C.Loops.for 0ul 11ul inv (fun w -> scaled_window tables 0ul r w);
  let ry = times_y r in
  C.Loops.for 0ul 11ul inv (fun w -> scaled_window tables 11ul ry w)

inline_for_extraction noextract
let lookup (tables: scaled) (table: U32.t{U32.v table < 22}) (limb: U64.t) (w: U32.t{U32.v w < 11}) : Stack e
  (requires fun h -> B.live h tables)
  (ensures fun h0 _ h1 -> h0 == h1)
=
  let window = Cast.uint64_to_uint32 (U64.rem (U64.shift_right limb (U32.mul 6ul w)) 64uL) in
  tables.(U32.add (U32.mul table 64ul) window)

let scaled_mul (tables: scaled) (a: e) : Stack e
  (requires fun h -> B.live h tables)
  (ensures fun h0 _ h1 -> h0 == h1)
=
  let s0 = e_add (lookup tables 0ul a.c0 0ul) (lookup tables 1ul a.c0 1ul) in
  let s1 = e_add (lookup tables 2ul a.c0 2ul) (lookup tables 3ul a.c0 3ul) in
  let s2 = e_add (lookup tables 4ul a.c0 4ul) (lookup tables 5ul a.c0 5ul) in
  let s3 = e_add (lookup tables 6ul a.c0 6ul) (lookup tables 7ul a.c0 7ul) in
  let s4 = e_add (lookup tables 8ul a.c0 8ul) (lookup tables 9ul a.c0 9ul) in
  let s5 = e_add (lookup tables 10ul a.c0 10ul) (lookup tables 11ul a.c1 0ul) in
  let s6 = e_add (lookup tables 12ul a.c1 1ul) (lookup tables 13ul a.c1 2ul) in
  let s7 = e_add (lookup tables 14ul a.c1 3ul) (lookup tables 15ul a.c1 4ul) in
  let s8 = e_add (lookup tables 16ul a.c1 5ul) (lookup tables 17ul a.c1 6ul) in
  let s9 = e_add (lookup tables 18ul a.c1 7ul) (lookup tables 19ul a.c1 8ul) in
  let s10 = e_add (lookup tables 20ul a.c1 9ul) (lookup tables 21ul a.c1 10ul) in
  e_add (e_add (e_add (e_add s0 s1) (e_add s2 s3)) (e_add (e_add s4 s5) (e_add s6 s7))) (e_add (e_add s8 s9) s10)

(* Reductions over vectors. *)

/// `[1, base, base^2, ...]`, `count` terms.
let powers (base: e) (count: U32.t) (out: B.lbuffer e (U32.v count)) : Stack unit
  (requires fun h -> B.live h out)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer out) h0 h1)
=
  if count <> 0ul then begin
    out.(0ul) <- one;
    let h0 = ST.get () in
    C.Loops.for 1ul count (fun h _ -> B.live h out /\ B.modifies (B.loc_buffer out) h0 h) (fun i ->
      let previous = out.(U32.sub i 1ul) in
      out.(i) <- e_mul previous base)
  end

let rec dot_from (n: U32.t) (left right: B.lbuffer e (U32.v n)) (i: U32.t{U32.v i <= U32.v n}) (acc: e) : Stack e
  (requires fun h -> B.live h left /\ B.live h right)
  (ensures fun h0 _ h1 -> h0 == h1)
  (decreases (U32.v n - U32.v i))
=
  if i = n then acc
  else
    let x = left.(i) in
    let y = right.(i) in
    dot_from n left right (U32.add i 1ul) (e_add acc (e_mul x y))

let dot (n: U32.t) (left right: B.lbuffer e (U32.v n)) : Stack e
  (requires fun h -> B.live h left /\ B.live h right)
  (ensures fun h0 _ h1 -> h0 == h1)
=
  dot_from n left right 0ul zero

let rec eq_eval_from (n: U32.t) (left right: B.lbuffer e (U32.v n)) (i: U32.t{U32.v i <= U32.v n}) (acc: e) : Stack e
  (requires fun h -> B.live h left /\ B.live h right)
  (ensures fun h0 _ h1 -> h0 == h1)
  (decreases (U32.v n - U32.v i))
=
  if i = n then acc
  else
    let x = left.(i) in
    let y = right.(i) in
    eq_eval_from n left right (U32.add i 1ul) (e_mul acc (e_add one (e_add x y)))

let eq_eval (n: U32.t) (left right: B.lbuffer e (U32.v n)) : Stack e
  (requires fun h -> B.live h left /\ B.live h right)
  (ensures fun h0 _ h1 -> h0 == h1)
=
  eq_eval_from n left right 0ul one

let rec poly_eval_from (n: U32.t) (coefficients: B.lbuffer e (U32.v n)) (i: U32.t{U32.v i <= U32.v n}) (point acc: e)
: Stack e
  (requires fun h -> B.live h coefficients)
  (ensures fun h0 _ h1 -> h0 == h1)
  (decreases (U32.v i))
=
  if i = 0ul then acc
  else
    let c = coefficients.(U32.sub i 1ul) in
    poly_eval_from n coefficients (U32.sub i 1ul) point (e_add (e_mul acc point) c)

/// A polynomial at `point`, by Horner over its coefficients, constant first.
let poly_eval (n: U32.t) (coefficients: B.lbuffer e (U32.v n)) (point: e) : Stack e
  (requires fun h -> B.live h coefficients)
  (ensures fun h0 _ h1 -> h0 == h1)
=
  poly_eval_from n coefficients n point zero

let rec index_mle_from (n: U32.t) (point: B.lbuffer e (U32.v n)) (i: U32.t{U32.v i <= U32.v n}) (acc power: e)
: Stack e
  (requires fun h -> B.live h point)
  (ensures fun h0 _ h1 -> h0 == h1)
  (decreases (U32.v n - U32.v i))
=
  if i = n then acc
  else
    let challenge = point.(i) in
    index_mle_from n point (U32.add i 1ul) (e_mul acc (e_add one (e_mul challenge (e_add one power)))) (e_square power)

/// MLE of `[1, g, g^2, ...]` at an LSB-first point.
let index_mle (n: U32.t) (point: B.lbuffer e (U32.v n)) : Stack e
  (requires fun h -> B.live h point)
  (ensures fun h0 _ h1 -> h0 == h1)
=
  index_mle_from n point 0ul one { c0 = 2uL; c1 = 0uL }

inline_for_extraction noextract
let bit_e (value: U64.t) (k: U32.t{U32.v k < 64}) : e =
  { c0 = U64.logand (U64.shift_right value k) 1uL; c1 = 0uL }

let rec padding_low (n: U32.t{U32.v n < 64}) (point: B.lbuffer e (U32.v n)) (value: U64.t)
  (k: U32.t{U32.v k <= U32.v n}) (pad: e)
: Stack e
  (requires fun h -> B.live h point)
  (ensures fun h0 _ h1 -> h0 == h1)
  (decreases (U32.v n - U32.v k))
=
  if k = n then pad
  else
    let r = point.(k) in
    let b = bit_e value k in
    padding_low n point value (U32.add k 1ul) (e_add (e_mul (e_add one b) r) (e_mul (e_add one (e_add b r)) pad))

/// `pad_n(point)`, the multilinear extension of `[z >= n]`, `n <= 2^len(point)`.
let padding_weight (n: U32.t{U32.v n < 64}) (point: B.lbuffer e (U32.v n)) (value: U64.t) : Stack e
  (requires fun h -> B.live h point)
  (ensures fun h0 _ h1 -> h0 == h1)
=
  let low = padding_low n point value 0ul one in
  e_mul (e_add one (bit_e value n)) low

(* Tables over the cube. *)

#push-options "--z3rlimit 40"
/// `eq(i, point)` for every index `i`, LSB-first, at one product per entry: `v * (1 + r) = v + v * r`. Rounds that
/// scale at least 256 entries go through `tables`.
let eq_kernel (n: U32.t{U32.v n <= max_log}) (point: B.lbuffer e (U32.v n))
  (out: B.lbuffer e (pow2 (U32.v n))) (tables: scaled)
: Stack unit
  (requires fun h -> B.live h point /\ B.live h out /\ B.live h tables /\
    B.disjoint out point /\ B.disjoint tables point /\ B.disjoint out tables)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_union (B.loc_buffer out) (B.loc_buffer tables)) h0 h1)
=
  FStar.Math.Lemmas.pow2_le_compat max_log (U32.v n);
  FStar.Math.Lemmas.pow2_lt_compat 32 max_log;
  FStar.Math.Lemmas.pow2_le_compat (U32.v n) 0;
  let len = pow2_u32 n in
  B.fill out zero len;
  out.(0ul) <- one;
  let h0 = ST.get () in
  let l = B.loc_union (B.loc_buffer out) (B.loc_buffer tables) in
  let inv (h: HS.mem) (_: nat) = B.live h point /\ B.live h out /\ B.live h tables /\ B.modifies l h0 h in
  C.Loops.for 0ul n inv (fun k ->
    let half = pow2_u32 k in
    FStar.Math.Lemmas.pow2_double_sum (U32.v k);
    FStar.Math.Lemmas.pow2_le_compat (U32.v n) (U32.v k + 1);
    let r = point.(k) in
    let h1 = ST.get () in
    let inner (h: HS.mem) (_: nat) = B.live h point /\ B.live h out /\ B.live h tables /\ B.modifies l h1 h in
    if U32.gte half 256ul then begin
      scaled_new r tables;
      C.Loops.for 0ul half inner (fun i ->
        let v = out.(i) in
        let scaled_v = scaled_mul tables v in
        out.(U32.add i half) <- scaled_v;
        out.(i) <- e_add v scaled_v)
    end else
      C.Loops.for 0ul half inner (fun i ->
        let v = out.(i) in
        let scaled_v = e_mul v r in
        out.(U32.add i half) <- scaled_v;
        out.(i) <- e_add v scaled_v))

/// The multilinear `mle` at `point`. `cur` is scratch of the same size.
let multilinear_eval (n: U32.t{U32.v n <= max_log}) (mle: B.lbuffer e (pow2 (U32.v n)))
  (point: B.lbuffer e (U32.v n)) (cur: B.lbuffer e (pow2 (U32.v n))) (tables: scaled)
: Stack e
  (requires fun h -> B.live h mle /\ B.live h point /\ B.live h cur /\ B.live h tables /\
    B.disjoint cur mle /\ B.disjoint cur point /\ B.disjoint cur tables /\ B.disjoint tables point)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_union (B.loc_buffer cur) (B.loc_buffer tables)) h0 h1)
=
  FStar.Math.Lemmas.pow2_le_compat max_log (U32.v n);
  FStar.Math.Lemmas.pow2_lt_compat 32 max_log;
  let len = pow2_u32 n in
  B.blit mle 0ul cur 0ul len;
  let h0 = ST.get () in
  let l = B.loc_union (B.loc_buffer cur) (B.loc_buffer tables) in
  let inv (h: HS.mem) (_: nat) = B.live h point /\ B.live h cur /\ B.live h tables /\ B.modifies l h0 h in
  C.Loops.for 0ul n inv (fun j ->
    // Round `j` folds `2^(n - j)` entries into `2^(n - j - 1)`.
    let half = pow2_u32 (U32.sub (U32.sub n j) 1ul) in
    FStar.Math.Lemmas.pow2_double_sum (U32.v n - U32.v j - 1);
    FStar.Math.Lemmas.pow2_le_compat (U32.v n) (U32.v n - U32.v j);
    let r = point.(j) in
    let h1 = ST.get () in
    let inner (h: HS.mem) (_: nat) = B.live h point /\ B.live h cur /\ B.live h tables /\ B.modifies l h1 h in
    if U32.gte half 256ul then begin
      scaled_new r tables;
      C.Loops.for 0ul half inner (fun i ->
        let a = cur.(U32.mul 2ul i) in
        let b = cur.(U32.add (U32.mul 2ul i) 1ul) in
        let scaled_ab = scaled_mul tables (e_add a b) in
        cur.(i) <- e_add a scaled_ab)
    end else
      C.Loops.for 0ul half inner (fun i ->
        let a = cur.(U32.mul 2ul i) in
        let b = cur.(U32.add (U32.mul 2ul i) 1ul) in
        cur.(i) <- e_add a (e_mul (e_add a b) r)));
  cur.(0ul)
#pop-options

let rec log2_ceil_from (value: U64.t) (bits: U32.t{U32.v bits <= 64}) : Tot U32.t (decreases (64 - U32.v bits)) =
  if bits = 64ul then 64ul
  else if U64.lte value (U64.shift_left 1uL bits) then bits
  else log2_ceil_from value (U32.add bits 1ul)

/// `ceil(log2(value))`, zero for zero.
let log2_ceil (value: U64.t) : U32.t =
  if U64.lte value 1uL then 0ul else log2_ceil_from value 0ul
