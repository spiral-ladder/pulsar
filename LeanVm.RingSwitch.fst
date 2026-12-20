module LeanVm.RingSwitch

/// Ring switching: the 64 slice claims a reduction leaves become one claim on the committed column.
/// Ported from leanVM `crates/verifier/src/ring_switch.rs` at c5ee9d239.

module B = LowStar.Buffer
module HS = FStar.HyperStack
module ST = FStar.HyperStack.ST
module U32 = FStar.UInt32

open FStar.HyperStack.ST
open LowStar.BufferOps
open FStar.Mul
open LeanVm.Field
open LeanVm.Transcript

/// Phi's challenges come in two rows of this many: `f_p` then `g_b`.
inline_for_extraction noextract let ring_map_width = 8ul
inline_for_extraction noextract let k_bits = 64ul
/// Before level 0's batching challenges: the stacked opening's map challenges and lambda.
inline_for_extraction noextract let batch_grinding_bits = 13ul

let rec e_square_n (value: e) (n: U32.t) : Tot e (decreases (U32.v n)) =
  if n = 0ul then value else e_square_n (e_square value) (U32.sub n 1ul)

/// `value^(2^(8 p))`.
let frobenius_8 (value: e) (p: U32.t{U32.v p <= 8}) : e = e_square_n value (U32.mul 8ul p)

let rec ring_psi_from (value: e) (g: B.lbuffer e 8) (b: U32.t{U32.v b <= 8}) (power psi: e) : Stack e
  (requires fun h -> B.live h g)
  (ensures fun h0 _ h1 -> h0 == h1)
  (decreases (8 - U32.v b))
=
  if b = 8ul then psi else ring_psi_from value g (U32.add b 1ul) (e_square power) (e_add psi (e_mul g.(b) power))

/// The inner stage `Psi(v) = sum_b g_b v^(2^b)`.
let ring_psi (value: e) (g: B.lbuffer e 8) : Stack e
  (requires fun h -> B.live h g)
  (ensures fun h0 _ h1 -> h0 == h1)
=
  ring_psi_from value g 0ul value zero

let rec ring_target_from (images: B.lbuffer e 64) (f: B.lbuffer e 8) (p: U32.t{U32.v p <= 8}) (z target: e) : Stack e
  (requires fun h -> B.live h images /\ B.live h f)
  (ensures fun h0 _ h1 -> h0 == h1)
  (decreases (U32.v p))
=
  if p = 0ul then target
  else begin
    let q = U32.sub p 1ul in
    let z = frobenius_8 z 1ul in
    let image = LeanVm.Multilinear.poly_eval k_bits images z in
    ring_target_from images f q z (e_add target (e_mul f.(q) (frobenius_8 image q)))
  end

/// `T = sum_i x^i Phi(s_i) = sum_p f_p (sum_i z_p^i Psi(s_i))^(2^(8p))`, with `z_p = x^(2^(64 - 8p))` in K, so each
/// slice takes `Psi` alone. `images` is scratch.
let ring_target (s: B.lbuffer e 64) (f g: B.lbuffer e 8) (images: B.lbuffer e 64) : Stack e
  (requires fun h -> B.live h s /\ B.live h f /\ B.live h g /\ B.live h images /\
    B.disjoint images s /\ B.disjoint images f /\ B.disjoint images g)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer images) h0 h1)
=
  let h0 = ST.get () in
  C.Loops.for 0ul k_bits (fun h _ -> B.live h s /\ B.live h g /\ B.live h images /\ B.modifies (B.loc_buffer images) h0 h)
    (fun i -> images.(i) <- ring_psi s.(i) g);
  ring_target_from images f 8ul { c0 = 2uL; c1 = 0uL } zero

/// The same map as a Frobenius sum, `Phi(v) = sum_k c_k v^(2^k)` for k < 64: `c_(8p+b) = f_p g_b^(2^(8p))`.
let ring_coefficients (f g: B.lbuffer e 8) (coefficients: B.lbuffer e 64) : Stack unit
  (requires fun h -> B.live h f /\ B.live h g /\ B.live h coefficients /\
    B.disjoint coefficients f /\ B.disjoint coefficients g)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer coefficients) h0 h1)
=
  let h0 = ST.get () in
  C.Loops.for 0ul k_bits
    (fun h _ -> B.live h f /\ B.live h g /\ B.live h coefficients /\ B.modifies (B.loc_buffer coefficients) h0 h)
    (fun k ->
      let p = U32.div k 8ul in
      let b = U32.rem k 8ul in
      coefficients.(k) <- e_mul f.(p) (frobenius_8 g.(b) p))

let rec weight_term (n: U32.t) (frobenius r_prime: B.lbuffer e (U32.v n)) (j: U32.t{U32.v j <= U32.v n}) (product: e)
: Stack e
  (requires fun h -> B.live h frobenius /\ B.live h r_prime /\ B.disjoint frobenius r_prime)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer frobenius) h0 h1)
  (decreases (U32.v n - U32.v j))
=
  if j = n then product
  else begin
    let value = frobenius.(j) in
    let product = e_mul product (e_add one (e_add value r_prime.(j))) in
    frobenius.(j) <- e_square value;
    weight_term n frobenius r_prime (U32.add j 1ul) product
  end

let rec weight_from (n: U32.t) (frobenius r_prime: B.lbuffer e (U32.v n)) (coefficients: B.lbuffer e 64)
  (k: U32.t{U32.v k <= 64}) (sum: e)
: Stack e
  (requires fun h -> B.live h frobenius /\ B.live h r_prime /\ B.live h coefficients /\
    B.disjoint frobenius r_prime /\ B.disjoint frobenius coefficients)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer frobenius) h0 h1)
  (decreases (64 - U32.v k))
=
  if k = 64ul then sum
  else begin
    let product = weight_term n frobenius r_prime 0ul coefficients.(k) in
    weight_from n frobenius r_prime coefficients (U32.add k 1ul) (e_add sum product)
  end

/// The weight `W(u) = Phi(eq(r, u))`, extended and evaluated by the opening at `r_prime`:
/// `sum_k c_k prod_n (1 + r_n^(2^k) + r'_n)`. `frobenius` is scratch.
let ring_weight (n: U32.t) (r r_prime: B.lbuffer e (U32.v n)) (coefficients: B.lbuffer e 64)
  (frobenius: B.lbuffer e (U32.v n))
: Stack e
  (requires fun h -> B.live h r /\ B.live h r_prime /\ B.live h coefficients /\ B.live h frobenius /\
    B.disjoint frobenius r /\ B.disjoint frobenius r_prime /\ B.disjoint frobenius coefficients)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer frobenius) h0 h1)
=
  B.blit r 0ul frobenius 0ul n;
  weight_from n frobenius r_prime coefficients 0ul zero

/// The 64 claims `s[i] = z(i, point)` become the one dense claim `sum_u W(u) qkeccak(u) = target`: draws Phi, writes
/// W's coefficients and returns the target. W itself is `ring_weight point _ coefficients`. `scratch` holds 64 values.
///
/// One grind covers the map's challenges and the stacked opening's batching challenge, drawn next.
let ring_switch (ts: transcript) (p: proof) (s: B.lbuffer e 64) (coefficients: B.lbuffer e 64)
  (challenges: B.lbuffer e 16) (scratch: B.lbuffer e 64)
: Stack result_e
  (requires fun h -> ts_inv h ts p /\ B.live h s /\ B.live h coefficients /\ B.live h challenges /\ B.live h scratch /\
    B.all_disjoint [B.loc_buffer ts; B.loc_buffer s; B.loc_buffer coefficients; B.loc_buffer challenges;
      B.loc_buffer scratch])
  (ensures fun h0 _ h1 -> B.modifies (B.loc_union (B.loc_buffer ts) (B.loc_union (B.loc_buffer coefficients)
    (B.loc_union (B.loc_buffer challenges) (B.loc_buffer scratch)))) h0 h1)
=
  let status = grind_check ts p batch_grinding_bits in
  if status <> Success then { status = status; value = zero }
  else begin
    samples ts 16ul challenges;
    let f = B.sub challenges 0ul 8ul in
    let g = B.sub challenges 8ul 8ul in
    ring_coefficients f g coefficients;
    { status = Success; value = ring_target s f g scratch }
  end
