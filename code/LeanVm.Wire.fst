module LeanVm.Wire

/// The wire decoder: bytes to the flat proof `LeanVm.Openings` reads (the stream; six words a phase in `pm`;
/// indices, leaf words and sibling bytes), proved to succeed exactly when `Proof.fromBytes` does
/// (`LeanVm.Spec.Wire.from_bytes`), and then to hold its stream and its openings.
///
/// Each phase is read as the Lean reads it, then unpruned: the leaves hashed, then level by level each node's
/// sibling and the parents, each lookup a scan from the front as the Lean's `List.lookup` is.

#lang-pulse

open Pulse.Lib.Pervasives
open LeanVm.Field
open LeanVm.Spec.Merkle

module A = Pulse.Lib.Array
module SZ = FStar.SizeT
module Seq = FStar.Seq
module U8 = FStar.UInt8
module U32 = FStar.UInt32
module U64 = FStar.UInt64
module R = Pulse.Lib.Reference
module Cast = FStar.Int.Cast
module W = LeanVm.Spec.Wire
module M = LeanVm.Merkle
module O = LeanVm.Openings
module GR = Pulse.Lib.GhostReference

#set-options "--smtencoding.nl_arith_repr wrapped --smtencoding.l_arith_repr native --smtencoding.elim_box true"

#push-options "--fuel 0 --ifuel 1"

/// {2 Arithmetic}

let div_lt (x k n: nat) : Lemma (requires k > 0) (ensures (x / k < n) <==> (x < k * n)) =
  FStar.Math.Lemmas.euclidean_division_definition x k;
  FStar.Math.Lemmas.lemma_mod_lt x k;
  if x / k < n then begin
    FStar.Math.Lemmas.lemma_mult_le_left k (x / k + 1) n;
    FStar.Math.Lemmas.distributivity_add_right k (x / k) 1
  end
  else FStar.Math.Lemmas.lemma_mult_le_left k n (x / k)

let mul_succ_le (a j c: nat) : Lemma (requires j < c) (ensures j * a + a <= c * a) =
  FStar.Math.Lemmas.lemma_mult_le_right a (j + 1) c;
  FStar.Math.Lemmas.distributivity_add_left j 1 a

/// `x + a b` and `x + a (32 b)`, bounded by a length that fits.
inline_for_extraction
let add_mul (x a b: SZ.t) (lim: Ghost.erased nat)
  : Pure SZ.t (requires SZ.v x + SZ.v a * SZ.v b <= lim /\ SZ.fits lim)
              (ensures fun r -> SZ.v r == SZ.v x + SZ.v a * SZ.v b)
  = SZ.fits_lte (SZ.v a * SZ.v b) lim;
    SZ.fits_lte (SZ.v x + SZ.v a * SZ.v b) lim;
    SZ.add x (SZ.mul a b)

inline_for_extraction
let add_mul32 (x a b: SZ.t) (lim: Ghost.erased nat)
  : Pure SZ.t (requires SZ.v x + SZ.v a * (32 * SZ.v b) <= lim /\ SZ.fits lim /\ SZ.v b <= 32)
              (ensures fun r -> SZ.v r == SZ.v x + SZ.v a * (32 * SZ.v b))
  = let c = SZ.mul 32sz b in
    SZ.fits_lte (SZ.v a * (32 * SZ.v b)) lim;
    SZ.fits_lte (SZ.v x + SZ.v a * (32 * SZ.v b)) lim;
    SZ.add x (SZ.mul a c)

/// {2 The flat phases written so far}

/// Phase `q`'s data ends below `io`, `lo` and `so`.
let phase_end_ok (vpm: Seq.seq U32.t) (q io lo so: nat) : prop =
  6 * q + 6 <= Seq.length vpm /\
  U32.v (Seq.index vpm (6 * q + 3)) + U32.v (Seq.index vpm (6 * q)) <= io /\
  U32.v (Seq.index vpm (6 * q + 4)) + U32.v (Seq.index vpm (6 * q)) * U32.v (Seq.index vpm (6 * q + 2)) <= lo /\
  U32.v (Seq.index vpm (6 * q + 5)) + U32.v (Seq.index vpm (6 * q)) * (32 * U32.v (Seq.index vpm (6 * q + 1))) <= so

/// The first `p` phases are in bounds and end below `io`, `lo`, `so`.
let flat_prefix (vpm: Seq.seq U32.t) (vi vl: Seq.seq U64.t) (vs: Seq.seq U8.t) (p io lo so: nat) : prop =
  O.flat_ok vpm vi vl vs p /\ (forall (q: nat). q < p ==> phase_end_ok vpm q io lo so)

let leaf_frame (vl vl': Seq.seq U64.t) (lb w lim: nat)
  : Lemma (requires lb + w <= lim /\ lim <= Seq.length vl /\ Seq.length vl' == Seq.length vl /\
                    (forall (i: nat). i < lim ==> Seq.index vl' i == Seq.index vl i))
          (ensures Seq.slice vl' lb (lb + w) == Seq.slice vl lb (lb + w))
  = assert (Seq.equal (Seq.slice vl' lb (lb + w)) (Seq.slice vl lb (lb + w)))

let path_frame (vs vs': Seq.seq U8.t) (sb h lim: nat)
  : Lemma (requires sb + 32 * h <= lim /\ lim <= Seq.length vs /\ Seq.length vs' == Seq.length vs /\
                    (forall (i: nat). i < lim ==> Seq.index vs' i == Seq.index vs i))
          (ensures M.path_of vs' sb h == M.path_of vs sb h)
  = let sl (l: nat { l < h }) : Lemma (Seq.slice vs' (sb + 32 * l) (sb + 32 * l + 32) ==
                                       Seq.slice vs (sb + 32 * l) (sb + 32 * l + 32)) =
      assert (Seq.equal (Seq.slice vs' (sb + 32 * l) (sb + 32 * l + 32)) (Seq.slice vs (sb + 32 * l) (sb + 32 * l + 32)))
    in
    FStar.Classical.forall_intro sl;
    assert (Seq.equal (M.path_of vs' sb h) (M.path_of vs sb h))

#push-options "--z3rlimit 80"
let phase_of_index (vi: Seq.seq U64.t) (io: nat) (vl: Seq.seq U64.t) (lo w: nat) (vs: Seq.seq U8.t) (so h count: nat)
                   (j: nat)
  : Lemma (requires io + count <= Seq.length vi /\ lo + count * w <= Seq.length vl /\
                    so + count * (32 * h) <= Seq.length vs /\ j < count)
          (ensures lo + j * w + w <= Seq.length vl /\ so + j * (32 * h) + 32 * h <= Seq.length vs /\
                   Seq.length (M.phase_of vi io vl lo w vs so h count) == count /\
                   Seq.index (M.phase_of vi io vl lo w vs so h count) j ==
                   M.opening_of vl (lo + j * w) w vs (so + j * (32 * h)) h (U64.v (Seq.index vi (io + j))))
  = mul_succ_le w j count;
    mul_succ_le (32 * h) j count

/// A flat phase reads only its own ranges.
let phase_of_frame (vi vi' vl vl': Seq.seq U64.t) (vs vs': Seq.seq U8.t) (io lo w so h count: nat)
  : Lemma (requires io + count <= Seq.length vi /\ lo + count * w <= Seq.length vl /\
                    so + count * (32 * h) <= Seq.length vs /\
                    Seq.length vi' == Seq.length vi /\ Seq.length vl' == Seq.length vl /\ Seq.length vs' == Seq.length vs /\
                    (forall (i: nat). i < io + count ==> Seq.index vi' i == Seq.index vi i) /\
                    (forall (i: nat). i < lo + count * w ==> Seq.index vl' i == Seq.index vl i) /\
                    (forall (i: nat). i < so + count * (32 * h) ==> Seq.index vs' i == Seq.index vs i))
          (ensures M.phase_of vi' io vl' lo w vs' so h count == M.phase_of vi io vl lo w vs so h count)
  = let aux (j: nat { j < count })
      : Lemma (Seq.index (M.phase_of vi' io vl' lo w vs' so h count) j ==
               Seq.index (M.phase_of vi io vl lo w vs so h count) j) =
      phase_of_index vi io vl lo w vs so h count j;
      phase_of_index vi' io vl' lo w vs' so h count j;
      leaf_frame vl vl' (lo + j * w) w (lo + count * w);
      path_frame vs vs' (so + j * (32 * h)) h (so + count * (32 * h))
    in
    FStar.Classical.forall_intro aux;
    assert (Seq.length (M.phase_of vi' io vl' lo w vs' so h count) == count);
    assert (Seq.length (M.phase_of vi io vl lo w vs so h count) == count);
    assert (Seq.equal (M.phase_of vi' io vl' lo w vs' so h count) (M.phase_of vi io vl lo w vs so h count))
#pop-options

let phase_ok_iff (vpm: Seq.seq U32.t) (vi vl: Seq.seq U64.t) (vs: Seq.seq U8.t) (p: nat)
  : Lemma (O.phase_ok vpm vi vl vs p <==>
           (6 * p + 6 <= Seq.length vpm /\
            (let count = U32.v (Seq.index vpm (6 * p)) in
             let h = U32.v (Seq.index vpm (6 * p + 1)) in
             let w = U32.v (Seq.index vpm (6 * p + 2)) in
             let io = U32.v (Seq.index vpm (6 * p + 3)) in
             let lo = U32.v (Seq.index vpm (6 * p + 4)) in
             let so = U32.v (Seq.index vpm (6 * p + 5)) in
             w <= 64 /\ h <= 32 /\ io + count <= Seq.length vi /\ lo + count * w <= Seq.length vl /\
             so + count * (32 * h) <= Seq.length vs /\
             SZ.fits (lo + count * w) /\ SZ.fits (so + count * (32 * h)) /\ SZ.fits (io + count))))
  = reveal_opaque (`%O.phase_ok) O.phase_ok

let phase_at_eq (vpm: Seq.seq U32.t) (vi vl: Seq.seq U64.t) (vs: Seq.seq U8.t) (p: nat)
  : Lemma (requires O.phase_ok vpm vi vl vs p)
          (ensures (phase_ok_iff vpm vi vl vs p;
                    O.phase_at vpm vi vl vs p ==
                    M.phase_of vi (U32.v (Seq.index vpm (6 * p + 3))) vl (U32.v (Seq.index vpm (6 * p + 4)))
                               (U32.v (Seq.index vpm (6 * p + 2))) vs (U32.v (Seq.index vpm (6 * p + 5)))
                               (U32.v (Seq.index vpm (6 * p + 1))) (U32.v (Seq.index vpm (6 * p)))))
  = O.phase_bounds vpm vi vl vs p

#push-options "--z3rlimit 160"
let frame_le (#t: Type) (v v': Seq.seq t) (a b: nat)
  : Lemma (requires a <= b /\ a <= Seq.length v /\ Seq.length v' == Seq.length v /\
                    (forall (i: nat). i < b /\ i < Seq.length v ==> Seq.index v' i == Seq.index v i))
          (ensures forall (i: nat). i < a ==> Seq.index v' i == Seq.index v i)
  = ()

/// One phase below the writes is unchanged.
let flat_frame_one (vpm vpm': Seq.seq U32.t) (vi vi' vl vl': Seq.seq U64.t) (vs vs': Seq.seq U8.t) (p io lo so q: nat)
  : Lemma (requires q < p /\ O.phase_ok vpm vi vl vs q /\ phase_end_ok vpm q io lo so /\
                    Seq.length vpm' == Seq.length vpm /\ Seq.length vi' == Seq.length vi /\
                    Seq.length vl' == Seq.length vl /\ Seq.length vs' == Seq.length vs /\
                    (forall (i: nat). i < 6 * p /\ i < Seq.length vpm ==> Seq.index vpm' i == Seq.index vpm i) /\
                    (forall (i: nat). i < io /\ i < Seq.length vi ==> Seq.index vi' i == Seq.index vi i) /\
                    (forall (i: nat). i < lo /\ i < Seq.length vl ==> Seq.index vl' i == Seq.index vl i) /\
                    (forall (i: nat). i < so /\ i < Seq.length vs ==> Seq.index vs' i == Seq.index vs i))
          (ensures O.phase_ok vpm' vi' vl' vs' q /\ phase_end_ok vpm' q io lo so /\
                   O.phase_at vpm' vi' vl' vs' q == O.phase_at vpm vi vl vs q)
  =       phase_ok_iff vpm vi vl vs q;
      phase_ok_iff vpm' vi' vl' vs' q;
      assert (forall (k: nat). k < 6 ==> Seq.index vpm' (6 * q + k) == Seq.index vpm (6 * q + k));
      phase_at_eq vpm vi vl vs q;
      phase_at_eq vpm' vi' vl' vs' q;
      let count = U32.v (Seq.index vpm (6 * q)) in
      let h = U32.v (Seq.index vpm (6 * q + 1)) in
      let w = U32.v (Seq.index vpm (6 * q + 2)) in
      let io' = U32.v (Seq.index vpm (6 * q + 3)) in
      let lo' = U32.v (Seq.index vpm (6 * q + 4)) in
      let so' = U32.v (Seq.index vpm (6 * q + 5)) in
      frame_le vi vi' (io' + count) io;
      frame_le vl vl' (lo' + count * w) lo;
      frame_le vs vs' (so' + count * (32 * h)) so;
      phase_of_frame vi vi' vl vl' vs vs' io' lo' w so' h count

/// Writes above the ends of the first `p` phases, and to `pm` from `6 p` on, leave them.
let flat_frame (vpm vpm': Seq.seq U32.t) (vi vi' vl vl': Seq.seq U64.t) (vs vs': Seq.seq U8.t) (p io lo so: nat)
  : Lemma (requires flat_prefix vpm vi vl vs p io lo so /\
                    Seq.length vpm' == Seq.length vpm /\ Seq.length vi' == Seq.length vi /\
                    Seq.length vl' == Seq.length vl /\ Seq.length vs' == Seq.length vs /\
                    (forall (i: nat). i < 6 * p /\ i < Seq.length vpm ==> Seq.index vpm' i == Seq.index vpm i) /\
                    (forall (i: nat). i < io /\ i < Seq.length vi ==> Seq.index vi' i == Seq.index vi i) /\
                    (forall (i: nat). i < lo /\ i < Seq.length vl ==> Seq.index vl' i == Seq.index vl i) /\
                    (forall (i: nat). i < so /\ i < Seq.length vs ==> Seq.index vs' i == Seq.index vs i))
          (ensures flat_prefix vpm' vi' vl' vs' p io lo so /\
                   O.openings_from vpm' vi' vl' vs' p 0 == O.openings_from vpm vi vl vs p 0)
  = let aux (q: nat) : Lemma (requires q < p /\ O.phase_ok vpm vi vl vs q)
                             (ensures O.phase_ok vpm' vi' vl' vs' q /\ phase_end_ok vpm' q io lo so /\
                                      O.phase_at vpm' vi' vl' vs' q == O.phase_at vpm vi vl vs q) =
      assert (phase_end_ok vpm q io lo so);
      flat_frame_one vpm vpm' vi vi' vl vl' vs vs' p io lo so q
    in
    let all (q: nat) : Lemma (q < p ==> O.phase_ok vpm vi vl vs q /\ O.phase_ok vpm' vi' vl' vs' q /\
                                       phase_end_ok vpm' q io lo so /\
                                       O.phase_at vpm' vi' vl' vs' q == O.phase_at vpm vi vl vs q) =
      if q < p then begin assert (O.phase_ok vpm vi vl vs q); aux q end
    in
    FStar.Classical.forall_intro all;
    assert (Seq.equal (O.openings_from vpm' vi' vl' vs' p 0) (O.openings_from vpm vi vl vs p 0))
#pop-options

let openings_snoc (vpm: Seq.seq U32.t) (vi vl: Seq.seq U64.t) (vs: Seq.seq U8.t) (p: nat)
  : Lemma (requires O.flat_ok vpm vi vl vs (p + 1))
          (ensures O.flat_ok vpm vi vl vs p /\
                   O.openings_from vpm vi vl vs (p + 1) 0 ==
                   Seq.snoc (O.openings_from vpm vi vl vs p 0) (O.phase_at vpm vi vl vs p))
  = assert (Seq.equal (O.openings_from vpm vi vl vs (p + 1) 0)
                      (Seq.snoc (O.openings_from vpm vi vl vs p 0) (O.phase_at vpm vi vl vs p)))

#push-options "--z3rlimit 160"
/// Phase `p` appended: its six words at `6 p`, its data from `io`, `lo`, `so`.
let flat_snoc (vpm: Seq.seq U32.t) (vi vl: Seq.seq U64.t) (vs: Seq.seq U8.t) (p io lo so: nat)
              (acc: Seq.seq W.pruned_phase) (ph: W.pruned_phase)
  : Lemma (requires flat_prefix vpm vi vl vs p io lo so /\ Seq.length acc == p /\
                    O.openings_from vpm vi vl vs p 0 == W.map W.unprune_phase acc /\
                    6 * p + 6 <= Seq.length vpm /\
                    U32.v (Seq.index vpm (6 * p + 3)) == io /\ U32.v (Seq.index vpm (6 * p + 4)) == lo /\
                    U32.v (Seq.index vpm (6 * p + 5)) == so /\
                    (let count = U32.v (Seq.index vpm (6 * p)) in
                     let h = U32.v (Seq.index vpm (6 * p + 1)) in
                     let w = U32.v (Seq.index vpm (6 * p + 2)) in
                     w <= 64 /\ h <= 32 /\ io + count <= Seq.length vi /\ lo + count * w <= Seq.length vl /\
                     so + count * (32 * h) <= Seq.length vs /\
                     SZ.fits (lo + count * w) /\ SZ.fits (so + count * (32 * h)) /\ SZ.fits (io + count) /\
                     M.phase_of vi io vl lo w vs so h count == W.unprune_phase ph))
          (ensures (let count = U32.v (Seq.index vpm (6 * p)) in
                    let h = U32.v (Seq.index vpm (6 * p + 1)) in
                    let w = U32.v (Seq.index vpm (6 * p + 2)) in
                    flat_prefix vpm vi vl vs (p + 1) (io + count) (lo + count * w) (so + count * (32 * h)) /\
                    O.openings_from vpm vi vl vs (p + 1) 0 == W.map W.unprune_phase (Seq.snoc acc ph)))
  = let count = U32.v (Seq.index vpm (6 * p)) in
    let h = U32.v (Seq.index vpm (6 * p + 1)) in
    let w = U32.v (Seq.index vpm (6 * p + 2)) in
    phase_ok_iff vpm vi vl vs p;
    assert (O.phase_ok vpm vi vl vs p);
    phase_at_eq vpm vi vl vs p;
    assert (O.flat_ok vpm vi vl vs (p + 1));
    W.map_snoc W.unprune_phase acc ph;
    openings_snoc vpm vi vl vs p
#pop-options

/// {2 A phase after its header}

/// `phase_c` after the header's checks pass: the rows, the leading-zero check, the carried siblings.
let phase_rows (b: W.bytes) (queries positions: Seq.seq nat) (h lw: nat) (rw: nat { rw <= lw }) (ro: nat) : option (W.pruned_phase & nat) =
  let len = Seq.length b in
  let n = Seq.length positions in
  if ro + (8 * rw) * n > len then None
  else
    let leaves = W.map (W.pad_to lw) (W.rows_at b ro rw n) in
    if 0 < rw && W.all_zero_at (lw - rw) leaves then None
    else
      let co = ro + (8 * rw) * n in
      let tot = W.level_total positions 0 h in
      if co + tot > len then None
      else Some ({ W.queries = queries; W.height = h; W.leaf_words = lw; W.positions = positions; W.leaves = leaves;
                   W.carried = W.carried_at b co positions 0 h }, co + tot)

/// The header's fields at `off`, when its reads stay within the bytes.
let header_ok (b: W.bytes) (off count: nat) : prop =
  off + 4 + 4 * count + 12 <= Seq.length b /\ count == W.u32_at b off /\ count <= W.max_queries

let phase_c_head (b: W.bytes) (off count: nat)
  : Lemma (requires header_ok b off count)
          (ensures (let ho = off + 4 + 4 * count in
                    let queries = W.u32s_at b (off + 4) count in
                    let positions = W.distinct_positions queries in
                    let h = W.u32_at b ho in
                    let lw = W.u32_at b (ho + 4) in
                    let rw = W.u32_at b (ho + 8) in
                    W.phase_c b off ==
                    (if not (h <= W.max_height && lw <= W.max_leaf_words && rw <= lw && W.last_fits positions h)
                     then None
                     else phase_rows b queries positions h lw rw (ho + 12))))
  = ()

#pop-options

/// The numbers of words, as the spec's natural numbers.
let nats (s: Seq.seq U64.t) : Seq.seq nat = Seq.init (Seq.length s) (fun j -> (U64.v (Seq.index s j) <: nat))

/// The first `m` entries of an array of words, as numbers.
let prefix (s: Seq.seq U64.t) (m: nat { m <= Seq.length s }) : Seq.seq nat = nats (Seq.slice s 0 m)

let prefix_index (s: Seq.seq U64.t) (m: nat { m <= Seq.length s }) (j: nat { j < m })
  : Lemma (Seq.index (prefix s m) j == U64.v (Seq.index s j)) [SMTPat (Seq.index (prefix s m) j)]
  = ()

let prefix_eq (s: Seq.seq U64.t) (m: nat { m <= Seq.length s }) (t: Seq.seq nat)
  : Lemma (requires Seq.length t == m /\ (forall (j: nat). j < m ==> U64.v (Seq.index s j) == Seq.index t j))
          (ensures prefix s m == t)
  = assert (Seq.equal (prefix s m) t)

/// An array's length fits a `size_t`, so does every number up to it.
ghost fn array_fits (#t: Type0) (a: A.array t) (#p: perm) (#v: erased (Seq.seq t))
requires A.pts_to a #p v
ensures A.pts_to a #p v ** pure (Seq.length v == A.length a /\ SZ.fits (Seq.length v))
{
  A.pts_to_len a;
}

/// {2 Bytes to numbers}

let horner_bound (a x k: nat)
  : Lemma (requires a < pow2 (8 * k) /\ x < 256 /\ k < 8)
          (ensures a * 256 + x < pow2 (8 * (k + 1)) /\ pow2 (8 * (k + 1)) <= pow2 64)
  = FStar.Math.Lemmas.pow2_plus (8 * k) 8;
    assert_norm (pow2 8 == 256);
    FStar.Math.Lemmas.pow2_le_compat 64 (8 * (k + 1))

#push-options "--z3rlimit 80"
/// The little-endian number of `b[off, off + n)`, `n <= 8`.
fn load_le (b: A.array U8.t) (off n: SZ.t) (#p: perm) (#vb: erased W.bytes)
requires A.pts_to b #p vb ** pure (SZ.v n <= 8 /\ SZ.v off + SZ.v n <= Seq.length vb)
returns r: U64.t
ensures A.pts_to b #p vb **
  pure (SZ.v off + SZ.v n <= Seq.length vb /\ U64.v r == W.le_nat (Seq.slice vb (SZ.v off) (SZ.v off + SZ.v n)))
{
  array_fits b;
  let mut acc = 0uL;
  let mut j = n;
  W.le_nat_empty vb (SZ.v off + SZ.v n);
  while (let vj = !j; SZ.gt vj 0sz)
  invariant exists* (vj: SZ.t) (va: U64.t).
    R.pts_to j vj ** R.pts_to acc va ** A.pts_to b #p vb **
    pure (SZ.v vj <= SZ.v n /\ SZ.v off + SZ.v n <= Seq.length vb /\ SZ.fits (Seq.length vb) /\
          U64.v va == W.le_nat (Seq.slice vb (SZ.v off + SZ.v vj) (SZ.v off + SZ.v n)) /\
          U64.v va < pow2 (8 * (SZ.v n - SZ.v vj)))
  decreases (SZ.v (!j))
  {
    let vj = !j;
    let i = SZ.sub vj 1sz;
    SZ.fits_lte (SZ.v off + SZ.v i) (Seq.length vb);
    let x = A.(b.(SZ.add off i));
    let va = !acc;
    W.le_nat_step vb (SZ.v off + SZ.v i) (SZ.v off + SZ.v n);
    horner_bound (U64.v va) (U8.v x) (SZ.v n - SZ.v vj);
    acc := U64.add (U64.mul va 256uL) (Cast.uint8_to_uint64 x);
    j := i;
  };
  !acc
}
#pop-options

/// `word_at`, the word at `b[off, off + 8)`.
fn load_word (b: A.array U8.t) (off: SZ.t) (#p: perm) (#vb: erased W.bytes)
requires A.pts_to b #p vb ** pure (SZ.v off + 8 <= Seq.length vb)
returns r: U64.t
ensures A.pts_to b #p vb ** pure (SZ.v off + 8 <= Seq.length vb /\ r == W.word_at vb (SZ.v off))
{
  let r = load_le b off 8sz;
  W.le_nat_lt (Seq.slice vb (SZ.v off) (SZ.v off + 8));
  assert (pure (U64.uint_to_t (U64.v r) == r));
  r
}

/// `u32_at`, the number at `b[off, off + 4)`.
fn load_u32 (b: A.array U8.t) (off: SZ.t) (#p: perm) (#vb: erased W.bytes)
requires A.pts_to b #p vb ** pure (SZ.v off + 4 <= Seq.length vb)
returns r: U64.t
ensures A.pts_to b #p vb **
  pure (SZ.v off + 4 <= Seq.length vb /\ U64.v r == W.u32_at vb (SZ.v off) /\ U64.v r < pow2 32)
{
  W.le_nat_lt (Seq.slice vb (SZ.v off) (SZ.v off + 4));
  load_le b off 4sz
}

/// {2 Scanning}

/// The first index below `m` holding `x`, or `m`.
fn find (a: A.array U64.t) (m: SZ.t) (x: U64.t) (#p: perm) (#va: erased (Seq.seq U64.t))
requires A.pts_to a #p va ** pure (SZ.v m <= Seq.length va)
returns j: SZ.t
ensures A.pts_to a #p va **
  pure (SZ.v j <= SZ.v m /\ SZ.v m <= Seq.length va /\ (SZ.v j < SZ.v m ==> Seq.index va (SZ.v j) == x) /\
        (forall (i: nat). i < SZ.v j ==> Seq.index va i <> x))
{
  let mut j = 0sz;
  let mut found = false;
  while (let vj = !j; let f = !found; not f && SZ.lt vj m)
  invariant exists* (vj: SZ.t) (f: bool).
    R.pts_to j vj ** R.pts_to found f ** A.pts_to a #p va **
    pure (SZ.v vj <= SZ.v m /\ SZ.v m <= Seq.length va /\ (f ==> SZ.v vj < SZ.v m /\ Seq.index va (SZ.v vj) == x) /\
          (forall (i: nat). i < SZ.v vj ==> Seq.index va i <> x))
  decreases (SZ.v m - SZ.v (!j) + (if !found then 0 else 1))
  {
    let vj = !j;
    let y = A.(a.(vj));
    if (y = x) { found := true } else { j := SZ.add vj 1sz }
  };
  !j
}

/// What a scan says about membership.
let find_mem (va: Seq.seq U64.t) (m: nat { m <= Seq.length va }) (x: U64.t) (j: nat)
  : Lemma (requires j <= m /\ (j < m ==> Seq.index va j == x) /\ (forall (i: nat). i < j ==> Seq.index va i <> x))
          (ensures W.mem (U64.v x) (prefix va m) == (j < m))
  = W.mem_first (U64.v x) (prefix va m) j

/// {2 The queries and the distinct positions}

#push-options "--z3rlimit 120"
/// `count` numbers from `b[off]` into `idx[io, io + count)`.
fn read_queries (b: A.array U8.t) (off: SZ.t) (idx: A.array U64.t) (io count: SZ.t)
                (#p: perm) (#vb: erased W.bytes) (#vi: erased (Seq.seq U64.t))
requires A.pts_to b #p vb ** A.pts_to idx vi **
         pure (SZ.v off + 4 * SZ.v count <= Seq.length vb /\ SZ.v io + SZ.v count <= Seq.length vi /\
               SZ.fits (SZ.v off + 4 * SZ.v count))
ensures exists* vi'. A.pts_to b #p vb ** A.pts_to idx vi' **
  pure (Seq.length vi' == Seq.length vi /\ SZ.v off + 4 * SZ.v count <= Seq.length vb /\
        SZ.v io + SZ.v count <= Seq.length vi /\
        Seq.slice vi' 0 (SZ.v io) == Seq.slice vi 0 (SZ.v io) /\
        (forall (j: nat). j < SZ.v count ==> U64.v (Seq.index vi' (SZ.v io + j)) == W.u32_at vb (SZ.v off + 4 * j)) /\
        (forall (j: nat). j < SZ.v count ==> U64.v (Seq.index vi' (SZ.v io + j)) < pow2 32))
{
  A.pts_to_len idx;
  let mut j = 0sz;
  while (let vj = !j; SZ.lt vj count)
  invariant exists* (vj: SZ.t) (v: Seq.seq U64.t).
    R.pts_to j vj ** A.pts_to b #p vb ** A.pts_to idx v **
    pure (SZ.v vj <= SZ.v count /\ Seq.length v == Seq.length vi /\
          SZ.v off + 4 * SZ.v count <= Seq.length vb /\ SZ.v io + SZ.v count <= Seq.length vi /\
          (forall (i: nat). i < SZ.v io ==> Seq.index v i == Seq.index vi i) /\
          (forall (i: nat). i < SZ.v vj ==> U64.v (Seq.index v (SZ.v io + i)) == W.u32_at vb (SZ.v off + 4 * i) /\
                                         U64.v (Seq.index v (SZ.v io + i)) < pow2 32))
  decreases (SZ.v count - SZ.v (!j))
  {
    let vj = !j;
    let x = load_u32 b (SZ.add off (SZ.mul 4sz vj));
    A.(idx.(SZ.add io vj) <- x);
    j := SZ.add vj 1sz;
  };
  with v. assert (A.pts_to idx v);
  assert (pure (Seq.equal (Seq.slice v 0 (SZ.v io)) (Seq.slice vi 0 (SZ.v io))));
  ()
}
#pop-options

#push-options "--z3rlimit 160"
/// Insert `x` into the ascending `pos[0, m)`: before the first entry not below it.
fn insert_sorted (pos: A.array U64.t) (m: SZ.t) (x: U64.t) (#vp: erased (Seq.seq U64.t)) (#s: erased (Seq.seq nat))
requires A.pts_to pos vp **
         pure (SZ.v m < Seq.length vp /\ Seq.length s == SZ.v m /\
               (forall (j: nat). j < SZ.v m ==> U64.v (Seq.index vp j) == Seq.index s j))
ensures exists* vp'. A.pts_to pos vp' **
  pure (Seq.length vp' == Seq.length vp /\ SZ.v m < Seq.length vp /\
        Seq.length (W.insert (U64.v x) s) == SZ.v m + 1 /\
        (forall (j: nat). j < SZ.v m + 1 ==> U64.v (Seq.index vp' j) == Seq.index (W.insert (U64.v x) s) j) /\
        (forall (j: nat). SZ.v m + 1 <= j /\ j < Seq.length vp ==> Seq.index vp' j == Seq.index vp j))
{
  A.pts_to_len pos;
  let mut k = 0sz;
  let mut going = true;
  while (let vk = !k; let g = !going; g && SZ.lt vk m)
  invariant exists* (vk: SZ.t) (g: bool).
    R.pts_to k vk ** R.pts_to going g ** A.pts_to pos vp **
    pure (SZ.v vk <= SZ.v m /\ (forall (j: nat). j < SZ.v vk ==> Seq.index s j < U64.v x) /\
          (not g ==> SZ.v vk < SZ.v m /\ U64.v x <= Seq.index s (SZ.v vk)))
  decreases (SZ.v m - SZ.v (!k) + (if !going then 1 else 0))
  {
    let vk = !k;
    let y = A.(pos.(vk));
    if (U64.lte x y) { going := false } else { k := SZ.add vk 1sz }
  };
  let vk = !k;
  W.insert_index (U64.v x) s (SZ.v vk);
  let mut t = m;
  while (let vt = !t; SZ.gt vt vk)
  invariant exists* (vt: SZ.t) (v: Seq.seq U64.t).
    R.pts_to t vt ** A.pts_to pos v **
    pure (SZ.v vk <= SZ.v vt /\ SZ.v vt <= SZ.v m /\ Seq.length v == Seq.length vp /\
          (forall (j: nat). j < SZ.v vt ==> Seq.index v j == Seq.index vp j) /\
          (forall (j: nat). SZ.v vt < j /\ j <= SZ.v m ==> Seq.index v j == Seq.index vp (j - 1)) /\
          (forall (j: nat). SZ.v m < j /\ j < Seq.length vp ==> Seq.index v j == Seq.index vp j))
  decreases (SZ.v (!t))
  {
    let vt = !t;
    let y = A.(pos.(SZ.sub vt 1sz));
    A.(pos.(vt) <- y);
    t := SZ.sub vt 1sz;
  };
  A.(pos.(vk) <- x);
  ()
}
#pop-options

#push-options "--z3rlimit 160"
/// The queries `idx[io, io + count)`, sorted into `pos[0, count)`.
fn sort_queries (idx: A.array U64.t) (io count: SZ.t) (pos: A.array U64.t)
                (#pi: perm) (#vi: erased (Seq.seq U64.t)) (#vp: erased (Seq.seq U64.t))
requires A.pts_to idx #pi vi ** A.pts_to pos vp **
         pure (SZ.v io + SZ.v count <= Seq.length vi /\ SZ.v count <= Seq.length vp /\ SZ.fits (SZ.v io + SZ.v count))
ensures exists* vp'. A.pts_to idx #pi vi ** A.pts_to pos vp' **
  pure (Seq.length vp' == Seq.length vp /\ SZ.v io + SZ.v count <= Seq.length vi /\ SZ.v count <= Seq.length vp /\
        prefix vp' (SZ.v count) == W.sort (Seq.slice (prefix vi (SZ.v io + SZ.v count)) (SZ.v io) (SZ.v io + SZ.v count)))
{
  A.pts_to_len pos;
  let q : erased (Seq.seq nat) = hide (Seq.slice (prefix vi (SZ.v io + SZ.v count)) (SZ.v io) (SZ.v io + SZ.v count));
  let mut i = count;
  assert (pure (Seq.equal (Seq.slice q (SZ.v count) (SZ.v count)) Seq.empty));
  while (let vi_ = !i; SZ.gt vi_ 0sz)
  invariant exists* (vi_: SZ.t) (v: Seq.seq U64.t).
    R.pts_to i vi_ ** A.pts_to idx #pi vi ** A.pts_to pos v **
    pure (SZ.v vi_ <= SZ.v count /\ Seq.length v == Seq.length vp /\ Seq.length q == SZ.v count /\
          SZ.v io + SZ.v count <= Seq.length vi /\
          Seq.length (W.sort (Seq.slice q (SZ.v vi_) (SZ.v count))) == SZ.v count - SZ.v vi_ /\
          (forall (j: nat). j < SZ.v count - SZ.v vi_ ==>
             U64.v (Seq.index v j) == Seq.index (W.sort (Seq.slice q (SZ.v vi_) (SZ.v count))) j))
  decreases (SZ.v (!i))
  {
    let vi_ = !i;
    let i1 = SZ.sub vi_ 1sz;
    let x = A.(idx.(SZ.add io i1));
    assert (pure (Seq.index q (SZ.v i1) == U64.v x));
    W.sort_slice q (SZ.v i1) (SZ.v count);
    insert_sorted pos (SZ.sub count vi_) x #_ #(W.sort (Seq.slice q (SZ.v vi_) (SZ.v count)));
    i := i1;
  };
  with v. assert (A.pts_to pos v);
  assert (pure (Seq.equal (Seq.slice q 0 (SZ.v count)) q));
  W.sort_length q;
  prefix_eq v (SZ.v count) (W.sort q);
  ()
}
#pop-options

#push-options "--z3rlimit 160"
/// Collapse runs in `pos[0, count)`, in place: `pos[0, n)` gets `dedup_by_key id` of it.
fn dedup_in_place (pos: A.array U64.t) (count: SZ.t) (#vp: erased (Seq.seq U64.t))
requires A.pts_to pos vp ** pure (SZ.v count <= Seq.length vp)
returns n: SZ.t
ensures exists* vp'. A.pts_to pos vp' **
  pure (Seq.length vp' == Seq.length vp /\ SZ.v n <= SZ.v count /\ SZ.v count <= Seq.length vp /\
        prefix vp' (SZ.v n) == W.dedup_by_key W.id_nat (prefix vp (SZ.v count)))
{
  A.pts_to_len pos;
  let s : erased (Seq.seq nat) = hide (prefix vp (SZ.v count));
  let mut r = 0sz;
  let mut w = 0sz;
  assert (pure (Seq.equal (Seq.slice s 0 0) Seq.empty));
  while (let vr = !r; SZ.lt vr count)
  invariant exists* (vr vw: SZ.t) (v: Seq.seq U64.t).
    R.pts_to r vr ** R.pts_to w vw ** A.pts_to pos v **
    pure (SZ.v vw <= SZ.v vr /\ SZ.v vr <= SZ.v count /\ Seq.length v == Seq.length vp /\ Seq.length s == SZ.v count /\
          Seq.length (W.dedup_by_key W.id_nat (Seq.slice s 0 (SZ.v vr))) == SZ.v vw /\
          (forall (j: nat). j < SZ.v vw ==>
             U64.v (Seq.index v j) == Seq.index (W.dedup_by_key W.id_nat (Seq.slice s 0 (SZ.v vr))) j) /\
          (forall (j: nat). SZ.v vr <= j /\ j < SZ.v count ==> Seq.index v j == Seq.index vp j))
  decreases (SZ.v count - SZ.v (!r))
  {
    let vr = !r;
    let vw = !w;
    let x = A.(pos.(vr));
    assert (pure (Seq.equal (Seq.slice s 0 (SZ.v vr + 1)) (Seq.snoc (Seq.slice s 0 (SZ.v vr)) (U64.v x))));
    W.dedup_snoc W.id_nat (Seq.slice s 0 (SZ.v vr)) (U64.v x);
    if (SZ.gt vw 0sz) {
      let last = A.(pos.(SZ.sub vw 1sz));
      if (last = x) {
        r := SZ.add vr 1sz;
      } else {
        A.(pos.(vw) <- x);
        w := SZ.add vw 1sz;
        r := SZ.add vr 1sz;
      }
    } else {
      A.(pos.(vw) <- x);
      w := SZ.add vw 1sz;
      r := SZ.add vr 1sz;
    }
  };
  with v. assert (A.pts_to pos v);
  let vw = !w;
  assert (pure (Seq.equal (Seq.slice s 0 (SZ.v count)) s));
  prefix_eq v (SZ.v vw) (W.dedup_by_key W.id_nat s);
  vw
}
#pop-options

/// {2 The nodes of a level and the siblings it carries}

inline_for_extraction
let xor1_u64 (x: U64.t) : r: U64.t { U64.v r == W.xor1 (U64.v x) } =
  if U64.rem x 2uL = 0uL then U64.add x 1uL else U64.sub x 1uL

inline_for_extraction
let shift_u64 (x: U64.t) (level: U32.t { U32.v level < 64 }) : r: U64.t { U64.v r == W.shift (U64.v x) (U32.v level) } =
  FStar.UInt.shift_right_value_lemma #64 (U64.v x) (U32.v level);
  U64.shift_right x level

#push-options "--z3rlimit 160"
/// `level_nodes`: the positions `pos[0, n)` shifted right by `level`, runs collapsed, into `lvl[0, nn)`.
fn level_nodes_impl (pos: A.array U64.t) (n: SZ.t) (level: U32.t) (lvl: A.array U64.t)
                    (#pp: perm) (#vpos: erased (Seq.seq U64.t)) (#vl: erased (Seq.seq U64.t))
requires A.pts_to pos #pp vpos ** A.pts_to lvl vl **
         pure (SZ.v n <= Seq.length vpos /\ SZ.v n <= Seq.length vl /\ U32.v level < 64)
returns nn: SZ.t
ensures exists* vl'. A.pts_to pos #pp vpos ** A.pts_to lvl vl' **
  pure (Seq.length vl' == Seq.length vl /\ SZ.v nn <= SZ.v n /\ SZ.v n <= Seq.length vpos /\
        SZ.v n <= Seq.length vl /\ prefix vl' (SZ.v nn) == W.level_nodes (prefix vpos (SZ.v n)) (U32.v level))
{
  A.pts_to_len lvl;
  let s : erased (Seq.seq nat) = hide (W.map (W.shift_by (U32.v level)) (prefix vpos (SZ.v n)));
  let mut r = 0sz;
  let mut w = 0sz;
  assert (pure (Seq.equal (Seq.slice s 0 0) Seq.empty));
  while (let vr = !r; SZ.lt vr n)
  invariant exists* (vr vw: SZ.t) (v: Seq.seq U64.t).
    R.pts_to r vr ** R.pts_to w vw ** A.pts_to pos #pp vpos ** A.pts_to lvl v **
    pure (SZ.v vw <= SZ.v vr /\ SZ.v vr <= SZ.v n /\ Seq.length v == Seq.length vl /\ Seq.length s == SZ.v n /\
          SZ.v n <= Seq.length vpos /\
          Seq.length (W.dedup_by_key W.id_nat (Seq.slice s 0 (SZ.v vr))) == SZ.v vw /\
          (forall (j: nat). j < SZ.v vw ==>
             U64.v (Seq.index v j) == Seq.index (W.dedup_by_key W.id_nat (Seq.slice s 0 (SZ.v vr))) j))
  decreases (SZ.v n - SZ.v (!r))
  {
    let vr = !r;
    let vw = !w;
    let p = A.(pos.(vr));
    let x = shift_u64 p level;
    assert (pure (Seq.index s (SZ.v vr) == U64.v x));
    assert (pure (Seq.equal (Seq.slice s 0 (SZ.v vr + 1)) (Seq.snoc (Seq.slice s 0 (SZ.v vr)) (U64.v x))));
    W.dedup_snoc W.id_nat (Seq.slice s 0 (SZ.v vr)) (U64.v x);
    if (SZ.gt vw 0sz) {
      let last = A.(lvl.(SZ.sub vw 1sz));
      if (last = x) {
        r := SZ.add vr 1sz;
      } else {
        A.(lvl.(vw) <- x);
        w := SZ.add vw 1sz;
        r := SZ.add vr 1sz;
      }
    } else {
      A.(lvl.(vw) <- x);
      w := SZ.add vw 1sz;
      r := SZ.add vr 1sz;
    }
  };
  with v. assert (A.pts_to lvl v);
  let vw = !w;
  assert (pure (Seq.equal (Seq.slice s 0 (SZ.v n)) s));
  prefix_eq v (SZ.v vw) (W.level_nodes (prefix vpos (SZ.v n)) (U32.v level));
  vw
}
#pop-options

#push-options "--z3rlimit 160"
/// `carried_siblings` of `lvl[0, nn)`, into `ck[0, nc)`.
fn carried_impl (lvl: A.array U64.t) (nn: SZ.t) (ck: A.array U64.t)
                (#pl: perm) (#vl: erased (Seq.seq U64.t)) (#vc: erased (Seq.seq U64.t))
requires A.pts_to lvl #pl vl ** A.pts_to ck vc ** pure (SZ.v nn <= Seq.length vl /\ SZ.v nn <= Seq.length vc)
returns nc: SZ.t
ensures exists* vc'. A.pts_to lvl #pl vl ** A.pts_to ck vc' **
  pure (Seq.length vc' == Seq.length vc /\ SZ.v nc <= SZ.v nn /\ SZ.v nn <= Seq.length vl /\
        SZ.v nn <= Seq.length vc /\ prefix vc' (SZ.v nc) == W.carried_siblings (prefix vl (SZ.v nn)))
{
  A.pts_to_len ck;
  let nodes : erased (Seq.seq nat) = hide (prefix vl (SZ.v nn));
  let mut r = 0sz;
  let mut c = 0sz;
  assert (pure (Seq.equal (Seq.slice nodes 0 0) Seq.empty));
  while (let vr = !r; SZ.lt vr nn)
  invariant exists* (vr vc_: SZ.t) (v: Seq.seq U64.t).
    R.pts_to r vr ** R.pts_to c vc_ ** A.pts_to lvl #pl vl ** A.pts_to ck v **
    pure (SZ.v vc_ <= SZ.v vr /\ SZ.v vr <= SZ.v nn /\ Seq.length v == Seq.length vc /\
          SZ.v nn <= Seq.length vl /\ Seq.length nodes == SZ.v nn /\
          Seq.length (W.filter (W.unpaired nodes) (Seq.slice nodes 0 (SZ.v vr))) == SZ.v vc_ /\
          (forall (j: nat). j < SZ.v vc_ ==>
             U64.v (Seq.index v j) == Seq.index (W.filter (W.unpaired nodes) (Seq.slice nodes 0 (SZ.v vr))) j))
  decreases (SZ.v nn - SZ.v (!r))
  {
    let vr = !r;
    let vc_ = !c;
    let x = A.(lvl.(vr));
    let j = find lvl nn (xor1_u64 x);
    find_mem vl (SZ.v nn) (xor1_u64 x) (SZ.v j);
    assert (pure (Seq.equal (Seq.slice nodes 0 (SZ.v vr + 1)) (Seq.snoc (Seq.slice nodes 0 (SZ.v vr)) (U64.v x))));
    W.filter_snoc (W.unpaired nodes) (Seq.slice nodes 0 (SZ.v vr)) (U64.v x);
    if (j = nn) {
      A.(ck.(vc_) <- x);
      c := SZ.add vc_ 1sz;
      r := SZ.add vr 1sz;
    } else {
      r := SZ.add vr 1sz;
    }
  };
  with v. assert (A.pts_to ck v);
  let vc_ = !c;
  assert (pure (Seq.equal (Seq.slice nodes 0 (SZ.v nn)) nodes));
  prefix_eq v (SZ.v vc_) (W.carried_siblings nodes);
  vc_
}
#pop-options

/// The carried keys of level `level`, through both steps.
fn carried_keys_impl (pos: A.array U64.t) (n: SZ.t) (level: U32.t) (lvl ck: A.array U64.t)
                     (#pp: perm) (#vpos: erased (Seq.seq U64.t)) (#vl: erased (Seq.seq U64.t))
                     (#vc: erased (Seq.seq U64.t))
requires A.pts_to pos #pp vpos ** A.pts_to lvl vl ** A.pts_to ck vc **
         pure (SZ.v n <= Seq.length vpos /\ SZ.v n <= Seq.length vl /\ SZ.v n <= Seq.length vc /\ U32.v level < 64)
returns nc: SZ.t
ensures exists* vl' vc'. A.pts_to pos #pp vpos ** A.pts_to lvl vl' ** A.pts_to ck vc' **
  pure (Seq.length vl' == Seq.length vl /\ Seq.length vc' == Seq.length vc /\ SZ.v nc <= SZ.v n /\
        SZ.v n <= Seq.length vpos /\ SZ.v n <= Seq.length vc /\
        prefix vc' (SZ.v nc) == W.carried_keys (prefix vpos (SZ.v n)) (U32.v level))
{
  let nn = level_nodes_impl pos n level lvl;
  carried_impl lvl nn ck
}

/// {2 The leaves}

/// The leaf words the scratch holds: leaf `d` at `leaves[64 d, 64 d + lw)`.
let leaf_seq (vl: Seq.seq U64.t) (lw: nat { lw <= 64 }) (n: nat { 64 * n <= Seq.length vl }) : Seq.seq (Seq.seq U64.t) =
  Seq.init n (fun d -> Seq.slice vl (64 * d) (64 * d + lw))

let read_leaf_eq (v: Seq.seq U64.t) (vb: W.bytes) (ro rw lw lb: nat)
  : Lemma (requires rw <= lw /\ ro + 8 * rw <= Seq.length vb /\ lb + lw <= Seq.length v /\
                    (forall (k: nat). k < lw ==>
                       Seq.index v (lb + k) == (if k < lw - rw then 0uL else W.word_at vb (ro + 8 * (k - (lw - rw))))))
          (ensures Seq.slice v lb (lb + lw) == W.pad_to lw (W.words_at vb ro rw))
  = let row = W.words_at vb ro rw in
    let aux (k: nat { k < lw }) : Lemma (Seq.index (Seq.slice v lb (lb + lw)) k == Seq.index (W.pad_to lw row) k) =
      W.padded_leaf_index row lw k;
      assert (Seq.index (Seq.slice v lb (lb + lw)) k == Seq.index v (lb + k));
      if k < lw - rw then ()
      else W.words_at_index vb ro rw (k - (lw - rw))
    in
    FStar.Classical.forall_intro aux;
    if lw > 0 then W.padded_leaf_index row lw 0;
    assert (Seq.length (W.pad_to lw row) == lw);
    assert (Seq.equal (Seq.slice v lb (lb + lw)) (W.pad_to lw row))

/// Word `i` of a leaf whose row starts at `b[ro]` after `z` zero words.
fn leaf_word (b: A.array U8.t) (ro z i: SZ.t) (#p: perm) (#vb: erased W.bytes)
requires A.pts_to b #p vb ** pure (SZ.v i < SZ.v z \/ SZ.v ro + 8 * (SZ.v i - SZ.v z) + 8 <= Seq.length vb)
returns w: U64.t
ensures A.pts_to b #p vb **
  pure ((SZ.v i < SZ.v z \/ SZ.v ro + 8 * (SZ.v i - SZ.v z) + 8 <= Seq.length vb) /\
        w == (if SZ.v i < SZ.v z then 0uL else W.word_at vb (SZ.v ro + 8 * (SZ.v i - SZ.v z))))
{
  if (SZ.lt i z) {
    0uL
  } else {
    array_fits b;
    SZ.fits_lte (SZ.v ro + 8 * (SZ.v i - SZ.v z)) (Seq.length vb);
    load_word b (SZ.add ro (SZ.mul 8sz (SZ.sub i z)))
  }
}

#push-options "--z3rlimit 160"
/// `leaves[lb, lb + lw)` gets the row `b[ro, ro + 8 rw)` padded to `lw` words; nothing else changes.
fn read_leaf (b: A.array U8.t) (ro: SZ.t) (rw lw: SZ.t) (leaves: A.array U64.t) (lb: SZ.t)
             (#p: perm) (#vb: erased W.bytes) (#vl: erased (Seq.seq U64.t))
requires A.pts_to b #p vb ** A.pts_to leaves vl **
         pure (SZ.v rw <= SZ.v lw /\ SZ.v lw <= 64 /\ SZ.v ro + 8 * SZ.v rw <= Seq.length vb /\
               SZ.v lb + SZ.v lw <= Seq.length vl)
ensures exists* vl'. A.pts_to b #p vb ** A.pts_to leaves vl' **
  pure (Seq.length vl' == Seq.length vl /\ SZ.v ro + 8 * SZ.v rw <= Seq.length vb /\
        SZ.v lb + SZ.v lw <= Seq.length vl /\
        Seq.slice vl' (SZ.v lb) (SZ.v lb + SZ.v lw) == W.pad_to (SZ.v lw) (W.words_at vb (SZ.v ro) (SZ.v rw)) /\
        (forall (i: nat). i < Seq.length vl /\ (i < SZ.v lb \/ SZ.v lb + SZ.v lw <= i) ==>
           Seq.index vl' i == Seq.index vl i))
{
  array_fits b;
  array_fits leaves;
  let z = SZ.sub lw rw;
  let mut i = 0sz;
  while (let vi = !i; SZ.lt vi lw)
  invariant exists* (vi: SZ.t) (v: Seq.seq U64.t).
    R.pts_to i vi ** A.pts_to b #p vb ** A.pts_to leaves v **
    pure (SZ.v vi <= SZ.v lw /\ Seq.length v == Seq.length vl /\ SZ.fits (Seq.length vb) /\
          SZ.fits (Seq.length vl) /\ SZ.v ro + 8 * SZ.v rw <= Seq.length vb /\ SZ.v lb + SZ.v lw <= Seq.length vl /\
          (forall (k: nat). k < SZ.v vi ==>
             Seq.index v (SZ.v lb + k) ==
             (if k < SZ.v z then 0uL else W.word_at vb (SZ.v ro + 8 * (k - SZ.v z)))) /\
          (forall (k: nat). k < Seq.length vl /\ (k < SZ.v lb \/ SZ.v lb + SZ.v lw <= k) ==>
             Seq.index v k == Seq.index vl k))
  decreases (SZ.v lw - SZ.v (!i))
  {
    let vi = !i;
    SZ.fits_lte (SZ.v lb + SZ.v vi) (Seq.length vl);
    let w = leaf_word b ro z vi;
    A.(leaves.(SZ.add lb vi) <- w);
    i := SZ.add vi 1sz;
  };
  with v. assert (A.pts_to leaves v);
  read_leaf_eq v vb (SZ.v ro) (SZ.v rw) (SZ.v lw) (SZ.v lb);
  ()
}
#pop-options

/// Whether some leaf's first row word is nonzero fails: every leaf `d < n` has a zero at `lw - rw`.
fn rows_zero (leaves: A.array U64.t) (n lw rw: SZ.t) (#pl: perm) (#vl: erased (Seq.seq U64.t))
requires A.pts_to leaves #pl vl **
         pure (0 < SZ.v rw /\ SZ.v rw <= SZ.v lw /\ SZ.v lw <= 64 /\ 64 * SZ.v n <= Seq.length vl)
returns z: bool
ensures A.pts_to leaves #pl vl **
  pure (64 * SZ.v n <= Seq.length vl /\ SZ.v rw <= SZ.v lw /\ SZ.v lw <= 64 /\
        z == W.all_zero_at (SZ.v lw - SZ.v rw) (leaf_seq vl (SZ.v lw) (SZ.v n)))
{
  array_fits leaves;
  let k = SZ.sub lw rw;
  let mut d = 0sz;
  let mut lb = 0sz;
  let mut z = true;
  while (let vd = !d; SZ.lt vd n)
  invariant exists* (vd vlb: SZ.t) (vz: bool).
    R.pts_to d vd ** R.pts_to lb vlb ** R.pts_to z vz ** A.pts_to leaves #pl vl **
    pure (SZ.v vd <= SZ.v n /\ SZ.v vlb == 64 * SZ.v vd /\ 64 * SZ.v n <= Seq.length vl /\ SZ.fits (Seq.length vl) /\
          (vz <==> (forall (d': nat). d' < SZ.v vd ==> Seq.index vl (64 * d' + SZ.v k) == 0uL)))
  decreases (SZ.v n - SZ.v (!d))
  {
    let vd = !d;
    let vlb = !lb;
    let x = A.(leaves.(SZ.add vlb k));
    let vz = !z;
    z := (vz && x = 0uL);
    d := SZ.add vd 1sz;
    SZ.fits_lte (SZ.v vlb + 64) (Seq.length vl);
    lb := SZ.add vlb 64sz;
  };
  let ls : erased (Seq.seq (Seq.seq U64.t)) = hide (leaf_seq vl (SZ.v lw) (SZ.v n));
  W.all_zero_at_iff (SZ.v k) ls;
  assert (pure (forall (d': nat). d' < SZ.v n ==>
                  W.get_d (Seq.index ls d') (SZ.v k) 0uL == Seq.index vl (64 * d' + SZ.v k)));
  !z
}

/// {2 Nodes in memory}

/// The nodes `m` keys and `m` digests hold: key `i` at `vk[i]`, digest `i` at `vh[32 i, 32 i + 32)`.
let nodes_of (vk: Seq.seq U64.t) (vh: Seq.seq U8.t) (m: nat { m <= Seq.length vk /\ 32 * m <= Seq.length vh })
  : Seq.seq (nat & digest)
  = Seq.init m (fun i -> ((U64.v (Seq.index vk i) <: nat), (Seq.slice vh (32 * i) (32 * i + 32) <: digest)))

let nodes_of_index (vk: Seq.seq U64.t) (vh: Seq.seq U8.t) (m: nat { m <= Seq.length vk /\ 32 * m <= Seq.length vh })
                   (i: nat { i < m })
  : Lemma (Seq.index (nodes_of vk vh m) i == ((U64.v (Seq.index vk i) <: nat), Seq.slice vh (32 * i) (32 * i + 32)))
          [SMTPat (Seq.index (nodes_of vk vh m) i)]
  = ()

/// Arrays equal below a bound have the same slices there.
let kept_below (#a: Type) (v v': Seq.seq a) (lim: nat)
  : Lemma (requires Seq.length v' == Seq.length v /\ lim <= Seq.length v /\
                    (forall (i: nat). i < lim ==> Seq.index v' i == Seq.index v i))
          (ensures forall (x y: nat). {:pattern (Seq.slice v' x y)} x <= y /\ y <= lim ==> Seq.slice v' x y == Seq.slice v x y)
  = let aux (x y: nat) : Lemma (x <= y /\ y <= lim ==> Seq.slice v' x y == Seq.slice v x y) =
      if x <= y && y <= lim then assert (Seq.equal (Seq.slice v' x y) (Seq.slice v x y))
    in
    FStar.Classical.forall_intro_2 aux

let nodes_of_snoc (vk vk': Seq.seq U64.t) (vh vh': Seq.seq U8.t) (np: nat) (e: nat & digest)
  : Lemma (requires np <= Seq.length vk /\ 32 * np <= Seq.length vh /\ np < Seq.length vk' /\
                    32 * np + 32 <= Seq.length vh' /\
                    (forall (i: nat). i < np ==> Seq.index vk' i == Seq.index vk i) /\
                    (forall (i: nat). i < 32 * np ==> Seq.index vh' i == Seq.index vh i) /\
                    U64.v (Seq.index vk' np) == fst e /\ Seq.slice vh' (32 * np) (32 * np + 32) == snd e)
          (ensures nodes_of vk' vh' (np + 1) == Seq.snoc (nodes_of vk vh np) e)
  = let aux (i: nat { i < np }) : Lemma (Seq.slice vh' (32 * i) (32 * i + 32) == Seq.slice vh (32 * i) (32 * i + 32)) =
      assert (Seq.equal (Seq.slice vh' (32 * i) (32 * i + 32)) (Seq.slice vh (32 * i) (32 * i + 32)))
    in
    FStar.Classical.forall_intro aux;
    assert (Seq.equal (nodes_of vk' vh' (np + 1)) (Seq.snoc (nodes_of vk vh np) e))

let nodes_of_same (vk vk': Seq.seq U64.t) (vh vh': Seq.seq U8.t) (m: nat)
  : Lemma (requires m <= Seq.length vk /\ 32 * m <= Seq.length vh /\ m <= Seq.length vk' /\ 32 * m <= Seq.length vh' /\
                    (forall (i: nat). i < m ==> Seq.index vk' i == Seq.index vk i) /\
                    (forall (i: nat). i < 32 * m ==> Seq.index vh' i == Seq.index vh i))
          (ensures nodes_of vk' vh' m == nodes_of vk vh m)
  = let aux (i: nat { i < m }) : Lemma (Seq.slice vh' (32 * i) (32 * i + 32) == Seq.slice vh (32 * i) (32 * i + 32)) =
      assert (Seq.equal (Seq.slice vh' (32 * i) (32 * i + 32)) (Seq.slice vh (32 * i) (32 * i + 32)))
    in
    FStar.Classical.forall_intro aux;
    assert (Seq.equal (nodes_of vk' vh' m) (nodes_of vk vh m))

#push-options "--z3rlimit 200"
/// Level 0: node `d` is position `pos[d]` with its leaf's hash.
fn hash_leaves (leaves: A.array U64.t) (n lw: SZ.t) (pos nk: A.array U64.t) (nh buf node: A.array U8.t)
               (#pl: perm) (#vl: erased (Seq.seq U64.t)) (#pp: perm) (#vpos: erased (Seq.seq U64.t))
               (#vk: erased (Seq.seq U64.t)) (#vh: erased (Seq.seq U8.t)) (#vbuf: erased (Seq.seq U8.t))
               (#vnode: erased (Seq.seq U8.t))
requires A.pts_to leaves #pl vl ** A.pts_to pos #pp vpos ** A.pts_to nk vk ** A.pts_to nh vh **
         A.pts_to buf vbuf ** A.pts_to node vnode **
         pure (64 * SZ.v n <= Seq.length vl /\ SZ.v lw <= 64 /\ SZ.v n <= Seq.length vpos /\ SZ.v n <= Seq.length vk /\
               32 * SZ.v n <= Seq.length vh /\ 512 <= Seq.length vbuf /\ Seq.length vnode == 32)
ensures exists* vk' vh' vbuf' vnode'. A.pts_to leaves #pl vl ** A.pts_to pos #pp vpos ** A.pts_to nk vk' **
  A.pts_to nh vh' ** A.pts_to buf vbuf' ** A.pts_to node vnode' **
  pure (Seq.length vk' == Seq.length vk /\ Seq.length vh' == Seq.length vh /\ Seq.length vbuf' == Seq.length vbuf /\
        Seq.length vnode' == 32 /\ 64 * SZ.v n <= Seq.length vl /\ SZ.v lw <= 64 /\ SZ.v n <= Seq.length vpos /\
        SZ.v n <= Seq.length vk /\ 32 * SZ.v n <= Seq.length vh /\
        nodes_of vk' vh' (SZ.v n) ==
        W.zip (prefix vpos (SZ.v n)) (W.map W.leaf_digest (leaf_seq vl (SZ.v lw) (SZ.v n))))
{
  array_fits leaves;
  array_fits nh;
  let mut d = 0sz;
  let mut lb = 0sz;
  let mut hb = 0sz;
  while (let vd = !d; SZ.lt vd n)
  invariant exists* (vd vlb vhb: SZ.t) (k: Seq.seq U64.t) (h: Seq.seq U8.t) (bf nd: Seq.seq U8.t).
    R.pts_to d vd ** R.pts_to lb vlb ** R.pts_to hb vhb **
    A.pts_to leaves #pl vl ** A.pts_to pos #pp vpos ** A.pts_to nk k ** A.pts_to nh h **
    A.pts_to buf bf ** A.pts_to node nd **
    pure (SZ.v vd <= SZ.v n /\ SZ.v vlb == 64 * SZ.v vd /\ SZ.v vhb == 32 * SZ.v vd /\
          Seq.length k == Seq.length vk /\ Seq.length h == Seq.length vh /\ Seq.length bf == Seq.length vbuf /\
          Seq.length nd == 32 /\ SZ.fits (Seq.length vl) /\ SZ.fits (Seq.length vh) /\
          (forall (i: nat). i < SZ.v vd ==> Seq.index k i == Seq.index vpos i) /\
          (forall (i: nat). i < SZ.v vd ==>
             Seq.slice h (32 * i) (32 * i + 32) == W.leaf_digest (Seq.slice vl (64 * i) (64 * i + SZ.v lw))))
  decreases (SZ.v n - SZ.v (!d))
  {
    let vd = !d;
    let vlb = !lb;
    let vhb = !hb;
    let x = A.(pos.(vd));
    A.(nk.(vd) <- x);
    M.hash_leaf node buf leaves vlb lw;
    with h0. assert (A.pts_to nh h0);
    M.copy32 nh vhb node 0sz;
    with h1. assert (A.pts_to nh h1);
    kept_below h0 h1 (32 * SZ.v vd);
    assert (pure (Seq.equal (Seq.slice h1 (32 * SZ.v vd) (32 * SZ.v vd + 32)) (Seq.slice h1 (SZ.v vhb) (SZ.v vhb + 32))));
    d := SZ.add vd 1sz;
    SZ.fits_lte (SZ.v vlb + 64) (Seq.length vl);
    lb := SZ.add vlb 64sz;
    SZ.fits_lte (SZ.v vhb + 32) (Seq.length vh);
    hb := SZ.add vhb 32sz;
  };
  with k h. assert (A.pts_to nk k ** A.pts_to nh h);
  assert (pure (Seq.equal (nodes_of k h (SZ.v n))
                          (W.zip (prefix vpos (SZ.v n)) (W.map W.leaf_digest (leaf_seq vl (SZ.v lw) (SZ.v n))))));
  ()
}
#pop-options

/// {2 One level of the climb}

/// `dst[at, at + 32)` gets zeros (the default digest).
fn zero32 (dst: A.array U8.t) (at: SZ.t) (#vd: erased (Seq.seq U8.t))
requires A.pts_to dst vd ** pure (SZ.v at + 32 <= Seq.length vd)
ensures exists* vd'. A.pts_to dst vd' **
  pure (Seq.length vd' == Seq.length vd /\ SZ.v at + 32 <= Seq.length vd /\
        Seq.slice vd' (SZ.v at) (SZ.v at + 32) == W.zero_digest /\
        (forall (i: nat). i < Seq.length vd /\ (i < SZ.v at \/ SZ.v at + 32 <= i) ==> Seq.index vd' i == Seq.index vd i))
{
  array_fits dst;
  let mut i = 0sz;
  while (let vi = !i; SZ.lt vi 32sz)
  invariant exists* (vi: SZ.t) (v: Seq.seq U8.t).
    R.pts_to i vi ** A.pts_to dst v **
    pure (SZ.v vi <= 32 /\ Seq.length v == Seq.length vd /\ SZ.fits (Seq.length vd) /\
          (forall (k: nat). k < SZ.v vi ==> Seq.index v (SZ.v at + k) == 0uy) /\
          (forall (k: nat). k < Seq.length vd /\ (k < SZ.v at \/ SZ.v at + 32 <= k) ==> Seq.index v k == Seq.index vd k))
  decreases (32 - SZ.v (!i))
  {
    let vi = !i;
    SZ.fits_lte (SZ.v at + SZ.v vi) (Seq.length vd);
    A.(dst.(SZ.add at vi) <- 0uy);
    i := SZ.add vi 1sz;
  };
  with v. assert (A.pts_to dst v);
  assert (pure (Seq.equal (Seq.slice v (SZ.v at) (SZ.v at + 32)) W.zero_digest));
  ()
}

/// The carried siblings of a level as the spec keys them: key `k` is `ck[k]`, its digest `b[coff + 32 k, +32)`.
let carried_of (vc: Seq.seq U64.t) (nc: nat { nc <= Seq.length vc }) (vb: W.bytes)
               (coff: nat { coff + 32 * nc <= Seq.length vb })
  : Seq.seq (nat & digest)
  = W.zip (prefix vc nc) (W.digests_at vb coff nc)

let carried_of_index (vc: Seq.seq U64.t) (nc: nat { nc <= Seq.length vc }) (vb: W.bytes)
                     (coff: nat { coff + 32 * nc <= Seq.length vb }) (k: nat { k < nc })
  : Lemma (Seq.length (carried_of vc nc vb coff) == nc /\
           Seq.index (carried_of vc nc vb coff) k ==
           ((U64.v (Seq.index vc k) <: nat), Seq.slice vb (coff + 32 * k) (coff + 32 * k + 32)))
          [SMTPat (Seq.index (carried_of vc nc vb coff) k)]
  = W.digests_at_index vb coff nc k

let carried_of_length (vc: Seq.seq U64.t) (nc: nat { nc <= Seq.length vc }) (vb: W.bytes)
                      (coff: nat { coff + 32 * nc <= Seq.length vb })
  : Lemma (Seq.length (carried_of vc nc vb coff) == nc) [SMTPat (Seq.length (carried_of vc nc vb coff))]
  = ()

#push-options "--z3rlimit 200"
/// `sh[at, at + 32)` gets the sibling of `key` (`sibling_of`); returns whether `key ^^^ 1` is a node.
fn sibling_into (nk: A.array U64.t) (nh: A.array U8.t) (m: SZ.t) (ck: A.array U64.t) (nc: SZ.t)
                (b: A.array U8.t) (coff: SZ.t) (key: U64.t) (sh: A.array U8.t) (at: SZ.t)
                (#pk: perm) (#vk: erased (Seq.seq U64.t)) (#ph: perm) (#vh: erased (Seq.seq U8.t))
                (#pc: perm) (#vc: erased (Seq.seq U64.t)) (#pb: perm) (#vb: erased W.bytes)
                (#vs: erased (Seq.seq U8.t))
requires A.pts_to nk #pk vk ** A.pts_to nh #ph vh ** A.pts_to ck #pc vc ** A.pts_to b #pb vb ** A.pts_to sh vs **
         pure (SZ.v m <= Seq.length vk /\ 32 * SZ.v m <= Seq.length vh /\ SZ.v nc <= Seq.length vc /\
               SZ.v coff + 32 * SZ.v nc <= Seq.length vb /\ SZ.v at + 32 <= Seq.length vs)
returns pair: bool
ensures exists* vs'. A.pts_to nk #pk vk ** A.pts_to nh #ph vh ** A.pts_to ck #pc vc ** A.pts_to b #pb vb **
  A.pts_to sh vs' **
  pure (SZ.v m <= Seq.length vk /\ 32 * SZ.v m <= Seq.length vh /\ SZ.v nc <= Seq.length vc /\
        SZ.v coff + 32 * SZ.v nc <= Seq.length vb /\ SZ.v at + 32 <= Seq.length vs /\
        Seq.length vs' == Seq.length vs /\
        Seq.slice vs' (SZ.v at) (SZ.v at + 32) ==
          W.sibling_of (nodes_of vk vh (SZ.v m)) (carried_of vc (SZ.v nc) vb (SZ.v coff)) (U64.v key) /\
        (forall (i: nat). i < Seq.length vs /\ (i < SZ.v at \/ SZ.v at + 32 <= i) ==> Seq.index vs' i == Seq.index vs i) /\
        pair == W.mem (W.xor1 (U64.v key)) (W.keys (nodes_of vk vh (SZ.v m))))
{
  array_fits nh;
  array_fits b;
  let nodes : erased (Seq.seq (nat & digest)) = hide (nodes_of vk vh (SZ.v m));
  let cl : erased (Seq.seq (nat & digest)) = hide (carried_of vc (SZ.v nc) vb (SZ.v coff));
  let y = xor1_u64 key;
  let j = find nk m y;
  W.lookup_first (U64.v y) nodes (SZ.v j);
  W.lookup_mem (U64.v y) nodes;
  if (SZ.lt j m) {
    SZ.fits_lte (32 * SZ.v j) (Seq.length vh);
    M.copy32 sh at nh (SZ.mul 32sz j);
    true
  } else {
    let k = find ck nc key;
    W.lookup_first (U64.v key) cl (SZ.v k);
    if (SZ.lt k nc) {
      SZ.fits_lte (SZ.v coff + 32 * SZ.v k) (Seq.length vb);
      M.copy32 sh at b (SZ.add coff (SZ.mul 32sz k));
      false
    } else {
      zero32 sh at;
      false
    }
  }
}
#pop-options

#push-options "--z3rlimit 120"
/// `ph[at, at + 32)` gets the hash of `l[lp, lp + 32)` then `r[rp, rp + 32)`.
fn hash_pair_into (l: A.array U8.t) (lp: SZ.t) (r: A.array U8.t) (rp: SZ.t) (ph: A.array U8.t) (at: SZ.t)
                  (pair node: A.array U8.t)
                  (#pl: perm) (#vl: erased (Seq.seq U8.t)) (#pr: perm) (#vr: erased (Seq.seq U8.t))
                  (#vph: erased (Seq.seq U8.t)) (#vpair: erased (Seq.seq U8.t)) (#vnode: erased (Seq.seq U8.t))
requires A.pts_to l #pl vl ** A.pts_to r #pr vr ** A.pts_to ph vph ** A.pts_to pair vpair ** A.pts_to node vnode **
         pure (SZ.v lp + 32 <= Seq.length vl /\ SZ.v rp + 32 <= Seq.length vr /\ SZ.v at + 32 <= Seq.length vph /\
               64 <= Seq.length vpair /\ Seq.length vnode == 32)
ensures exists* vph' vpair' vnode'. A.pts_to l #pl vl ** A.pts_to r #pr vr ** A.pts_to ph vph' **
  A.pts_to pair vpair' ** A.pts_to node vnode' **
  pure (SZ.v lp + 32 <= Seq.length vl /\ SZ.v rp + 32 <= Seq.length vr /\ SZ.v at + 32 <= Seq.length vph /\
        Seq.length vph' == Seq.length vph /\ Seq.length vpair' == Seq.length vpair /\ Seq.length vnode' == 32 /\
        Seq.slice vph' (SZ.v at) (SZ.v at + 32) ==
          hash (Seq.append (Seq.slice vl (SZ.v lp) (SZ.v lp + 32)) (Seq.slice vr (SZ.v rp) (SZ.v rp + 32))) /\
        (forall (i: nat). i < Seq.length vph /\ (i < SZ.v at \/ SZ.v at + 32 <= i) ==> Seq.index vph' i == Seq.index vph i))
{
  M.copy32 pair 0sz l lp;
  M.copy32 pair 32sz r rp;
  with vp. assert (A.pts_to pair vp);
  assert (pure (Seq.equal (Seq.slice vp 0 64)
                          (Seq.append (Seq.slice vl (SZ.v lp) (SZ.v lp + 32)) (Seq.slice vr (SZ.v rp) (SZ.v rp + 32)))));
  M.hash_prefix node pair 64sz;
  M.copy32 ph at node 0sz;
  with vn. assert (A.pts_to node vn);
  assert (pure (Seq.equal (Seq.slice vn 0 32) vn));
  ()
}
#pop-options

#push-options "--z3rlimit 120"
/// `ph[at, at + 32)` gets the parent digest of a child at `key` with digest `nh[ip, +32)` and sibling `sh[ip, +32)`.
fn parent_hash_into (key: U64.t) (nh sh: A.array U8.t) (ip: SZ.t) (ph: A.array U8.t) (at: SZ.t) (pair node: A.array U8.t)
                    (#pnh: perm) (#vh: erased (Seq.seq U8.t)) (#psh: perm) (#vs: erased (Seq.seq U8.t))
                    (#vph: erased (Seq.seq U8.t)) (#vpair: erased (Seq.seq U8.t)) (#vnode: erased (Seq.seq U8.t))
requires A.pts_to nh #pnh vh ** A.pts_to sh #psh vs ** A.pts_to ph vph ** A.pts_to pair vpair ** A.pts_to node vnode **
         pure (SZ.v ip + 32 <= Seq.length vh /\ SZ.v ip + 32 <= Seq.length vs /\ SZ.v at + 32 <= Seq.length vph /\
               64 <= Seq.length vpair /\ Seq.length vnode == 32)
ensures exists* vph' vpair' vnode'. A.pts_to nh #pnh vh ** A.pts_to sh #psh vs ** A.pts_to ph vph' **
  A.pts_to pair vpair' ** A.pts_to node vnode' **
  pure (SZ.v ip + 32 <= Seq.length vh /\ SZ.v ip + 32 <= Seq.length vs /\ SZ.v at + 32 <= Seq.length vph /\
        Seq.length vph' == Seq.length vph /\ Seq.length vpair' == Seq.length vpair /\ Seq.length vnode' == 32 /\
        Seq.slice vph' (SZ.v at) (SZ.v at + 32) ==
          snd (W.parent_of_digests (U64.v key) (Seq.slice vh (SZ.v ip) (SZ.v ip + 32))
                                   (Seq.slice vs (SZ.v ip) (SZ.v ip + 32))) /\
        (forall (i: nat). i < Seq.length vph /\ (i < SZ.v at \/ SZ.v at + 32 <= i) ==> Seq.index vph' i == Seq.index vph i))
{
  if (U64.rem key 2uL = 0uL) {
    hash_pair_into nh ip sh ip ph at pair node;
  } else {
    hash_pair_into sh ip nh ip ph at pair node;
  }
}
#pop-options

#push-options "--z3rlimit 200"
/// Append node `i`'s parent to `pk, ph` when it is a first child; returns the new parent count.
fn add_parent (first: bool) (key: U64.t) (nh sh: A.array U8.t) (i: SZ.t) (pk: A.array U64.t) (ph: A.array U8.t)
              (np: SZ.t) (pair node: A.array U8.t)
              (#pnh: perm) (#vh: erased (Seq.seq U8.t)) (#psh: perm) (#vs: erased (Seq.seq U8.t))
              (#vpk: erased (Seq.seq U64.t)) (#vph: erased (Seq.seq U8.t))
              (#vpair: erased (Seq.seq U8.t)) (#vnode: erased (Seq.seq U8.t))
requires A.pts_to nh #pnh vh ** A.pts_to sh #psh vs ** A.pts_to pk vpk ** A.pts_to ph vph **
         A.pts_to pair vpair ** A.pts_to node vnode **
         pure (32 * SZ.v i + 32 <= Seq.length vh /\ 32 * SZ.v i + 32 <= Seq.length vs /\
               SZ.v np < Seq.length vpk /\ 32 * SZ.v np + 32 <= Seq.length vph /\
               64 <= Seq.length vpair /\ Seq.length vnode == 32)
returns np': SZ.t
ensures exists* vpk' vph' vpair' vnode'. A.pts_to nh #pnh vh ** A.pts_to sh #psh vs ** A.pts_to pk vpk' **
  A.pts_to ph vph' ** A.pts_to pair vpair' ** A.pts_to node vnode' **
  pure (Seq.length vpk' == Seq.length vpk /\ Seq.length vph' == Seq.length vph /\
        Seq.length vpair' == Seq.length vpair /\ Seq.length vnode' == 32 /\
        SZ.v np < Seq.length vpk /\ 32 * SZ.v np + 32 <= Seq.length vph /\
        32 * SZ.v i + 32 <= Seq.length vh /\ 32 * SZ.v i + 32 <= Seq.length vs /\
        SZ.v np' == (if first then SZ.v np + 1 else SZ.v np) /\
        nodes_of vpk' vph' (SZ.v np') ==
        (if first
         then Seq.snoc (nodes_of vpk vph (SZ.v np))
                (W.parent_of_digests (U64.v key) (Seq.slice vh (32 * SZ.v i) (32 * SZ.v i + 32))
                                     (Seq.slice vs (32 * SZ.v i) (32 * SZ.v i + 32)))
         else nodes_of vpk vph (SZ.v np)))
{
  array_fits nh;
  array_fits ph;
  if (first) {
    SZ.fits_lte (32 * SZ.v i) (Seq.length vh);
    SZ.fits_lte (32 * SZ.v np) (Seq.length vph);
    parent_hash_into key nh sh (SZ.mul 32sz i) ph (SZ.mul 32sz np) pair node;
    A.(pk.(np) <- U64.div key 2uL);
    with vpk' vph'. assert (A.pts_to pk vpk' ** A.pts_to ph vph');
    nodes_of_snoc vpk vpk' vph vph' (SZ.v np)
      (W.parent_of_digests (U64.v key) (Seq.slice vh (32 * SZ.v i) (32 * SZ.v i + 32))
                           (Seq.slice vs (32 * SZ.v i) (32 * SZ.v i + 32)));
    SZ.add np 1sz
  } else {
    np
  }
}
#pop-options

#push-options "--z3rlimit 400"
/// `climb_level`: node `i`'s sibling into `sh[32 i, +32)`, the parents into `pk, ph`; returns their count.
fn climb_level_impl (nk: A.array U64.t) (nh: A.array U8.t) (m: SZ.t) (ck: A.array U64.t) (nc: SZ.t)
                    (b: A.array U8.t) (coff: SZ.t) (sh: A.array U8.t) (pk: A.array U64.t) (ph: A.array U8.t)
                    (pair node: A.array U8.t)
                    (#pk_: perm) (#vk: erased (Seq.seq U64.t)) (#ph_: perm) (#vh: erased (Seq.seq U8.t))
                    (#pc: perm) (#vc: erased (Seq.seq U64.t)) (#pb: perm) (#vb: erased W.bytes)
                    (#vs: erased (Seq.seq U8.t)) (#vpk: erased (Seq.seq U64.t)) (#vph: erased (Seq.seq U8.t))
                    (#vpair: erased (Seq.seq U8.t)) (#vnode: erased (Seq.seq U8.t))
requires A.pts_to nk #pk_ vk ** A.pts_to nh #ph_ vh ** A.pts_to ck #pc vc ** A.pts_to b #pb vb **
         A.pts_to sh vs ** A.pts_to pk vpk ** A.pts_to ph vph ** A.pts_to pair vpair ** A.pts_to node vnode **
         pure (SZ.v m <= Seq.length vk /\ 32 * SZ.v m <= Seq.length vh /\ SZ.v nc <= Seq.length vc /\
               SZ.v coff + 32 * SZ.v nc <= Seq.length vb /\ 32 * SZ.v m <= Seq.length vs /\
               SZ.v m <= Seq.length vpk /\ 32 * SZ.v m <= Seq.length vph /\
               64 <= Seq.length vpair /\ Seq.length vnode == 32)
returns np: SZ.t
ensures exists* vs' vpk' vph' vpair' vnode'.
  A.pts_to nk #pk_ vk ** A.pts_to nh #ph_ vh ** A.pts_to ck #pc vc ** A.pts_to b #pb vb **
  A.pts_to sh vs' ** A.pts_to pk vpk' ** A.pts_to ph vph' ** A.pts_to pair vpair' ** A.pts_to node vnode' **
  pure (SZ.v m <= Seq.length vk /\ 32 * SZ.v m <= Seq.length vh /\ SZ.v nc <= Seq.length vc /\
        SZ.v coff + 32 * SZ.v nc <= Seq.length vb /\
        Seq.length vs' == Seq.length vs /\ Seq.length vpk' == Seq.length vpk /\ Seq.length vph' == Seq.length vph /\
        Seq.length vpair' == Seq.length vpair /\ Seq.length vnode' == 32 /\
        SZ.v np <= SZ.v m /\ 32 * SZ.v m <= Seq.length vs /\ SZ.v m <= Seq.length vpk /\ 32 * SZ.v m <= Seq.length vph /\
        nodes_of vk vs' (SZ.v m) ==
          fst (W.climb_level (nodes_of vk vh (SZ.v m)) (carried_of vc (SZ.v nc) vb (SZ.v coff))) /\
        nodes_of vpk' vph' (SZ.v np) ==
          snd (W.climb_level (nodes_of vk vh (SZ.v m)) (carried_of vc (SZ.v nc) vb (SZ.v coff))))
{
  array_fits sh;
  let nodes : erased (Seq.seq (nat & digest)) = hide (nodes_of vk vh (SZ.v m));
  let cl : erased (Seq.seq (nat & digest)) = hide (carried_of vc (SZ.v nc) vb (SZ.v coff));
  let mut i = 0sz;
  let mut np = 0sz;
  assert (pure (Seq.length (W.filter (W.first_child nodes) (Seq.slice nodes 0 0)) == 0));
  assert (pure (Seq.equal (W.map (W.parent_of nodes cl) (W.filter (W.first_child nodes) (Seq.slice nodes 0 0)))
                          (nodes_of vpk vph 0)));
  while (let vi = !i; SZ.lt vi m)
  invariant exists* (vi vnp: SZ.t) (s1: Seq.seq U8.t) (k1: Seq.seq U64.t) (h1 pr nd: Seq.seq U8.t).
    R.pts_to i vi ** R.pts_to np vnp **
    A.pts_to nk #pk_ vk ** A.pts_to nh #ph_ vh ** A.pts_to ck #pc vc ** A.pts_to b #pb vb **
    A.pts_to sh s1 ** A.pts_to pk k1 ** A.pts_to ph h1 ** A.pts_to pair pr ** A.pts_to node nd **
    pure (SZ.v vnp <= SZ.v vi /\ SZ.v vi <= SZ.v m /\
          Seq.length s1 == Seq.length vs /\ Seq.length k1 == Seq.length vpk /\ Seq.length h1 == Seq.length vph /\
          Seq.length pr == Seq.length vpair /\ Seq.length nd == 32 /\ SZ.fits (Seq.length vs) /\
          SZ.v m <= Seq.length vk /\ 32 * SZ.v m <= Seq.length vh /\ SZ.v nc <= Seq.length vc /\
          SZ.v coff + 32 * SZ.v nc <= Seq.length vb /\ Seq.length nodes == SZ.v m /\
          (forall (i': nat). i' < SZ.v vi ==>
             Seq.slice s1 (32 * i') (32 * i' + 32) == W.sibling_of nodes cl (U64.v (Seq.index vk i'))) /\
          nodes_of k1 h1 (SZ.v vnp) ==
            W.map (W.parent_of nodes cl) (W.filter (W.first_child nodes) (Seq.slice nodes 0 (SZ.v vi))))
  decreases (SZ.v m - SZ.v (!i))
  {
    let vi = !i;
    let vnp = !np;
    let key = A.(nk.(vi));
    with s0. assert (A.pts_to sh s0);
    SZ.fits_lte (32 * SZ.v vi) (Seq.length vs);
    let isn = sibling_into nk nh m ck nc b coff key sh (SZ.mul 32sz vi);
    with s1. assert (A.pts_to sh s1);
    kept_below s0 s1 (32 * SZ.v vi);
    let first = (U64.rem key 2uL = 0uL || not isn);
    let nd : erased (nat & digest) = hide (Seq.index nodes (SZ.v vi));
    assert (pure (first == W.first_child nodes nd));
    W.parent_of_eq nodes cl nd;
    assert (pure (Seq.equal (Seq.slice nodes 0 (SZ.v vi + 1)) (Seq.snoc (Seq.slice nodes 0 (SZ.v vi)) nd)));
    W.filter_snoc (W.first_child nodes) (Seq.slice nodes 0 (SZ.v vi)) nd;
    W.map_snoc (W.parent_of nodes cl) (W.filter (W.first_child nodes) (Seq.slice nodes 0 (SZ.v vi))) nd;
    let vnp' = add_parent first key nh sh vi pk ph vnp pair node;
    np := vnp';
    i := SZ.add vi 1sz;
  };
  with s1. assert (A.pts_to sh s1);
  assert (pure (Seq.equal (Seq.slice nodes 0 (SZ.v m)) nodes));
  assert (pure (Seq.equal (nodes_of vk s1 (SZ.v m)) (fst (W.climb_level nodes cl))));
  !np
}
#pop-options

/// {2 Copies}

#push-options "--z3rlimit 80"
/// `dst[dpos, dpos + n)` gets `src[spos, spos + n)`; nothing else changes.
fn copy_into (#t: Type0) (dst: A.array t) (dpos: SZ.t) (src: A.array t) (spos n: SZ.t)
             (#vd: erased (Seq.seq t)) (#ps: perm) (#vs: erased (Seq.seq t))
requires A.pts_to dst vd ** A.pts_to src #ps vs **
         pure (SZ.v dpos + SZ.v n <= Seq.length vd /\ SZ.v spos + SZ.v n <= Seq.length vs)
ensures exists* vd'. A.pts_to dst vd' ** A.pts_to src #ps vs **
  pure (Seq.length vd' == Seq.length vd /\ SZ.v dpos + SZ.v n <= Seq.length vd /\
        SZ.v spos + SZ.v n <= Seq.length vs /\
        Seq.slice vd' (SZ.v dpos) (SZ.v dpos + SZ.v n) == Seq.slice vs (SZ.v spos) (SZ.v spos + SZ.v n) /\
        (forall (i: nat). i < Seq.length vd /\ (i < SZ.v dpos \/ SZ.v dpos + SZ.v n <= i) ==>
           Seq.index vd' i == Seq.index vd i))
{
  array_fits dst;
  array_fits src;
  let mut i = 0sz;
  while (let vi = !i; SZ.lt vi n)
  invariant exists* (vi: SZ.t) (v: Seq.seq t).
    R.pts_to i vi ** A.pts_to dst v ** A.pts_to src #ps vs **
    pure (SZ.v vi <= SZ.v n /\ Seq.length v == Seq.length vd /\ SZ.fits (Seq.length vd) /\ SZ.fits (Seq.length vs) /\
          SZ.v dpos + SZ.v n <= Seq.length vd /\ SZ.v spos + SZ.v n <= Seq.length vs /\
          (forall (k: nat). k < SZ.v vi ==> Seq.index v (SZ.v dpos + k) == Seq.index vs (SZ.v spos + k)) /\
          (forall (k: nat). k < Seq.length vd /\ (k < SZ.v dpos \/ SZ.v dpos + SZ.v n <= k) ==>
             Seq.index v k == Seq.index vd k))
  decreases (SZ.v n - SZ.v (!i))
  {
    let vi = !i;
    SZ.fits_lte (SZ.v spos + SZ.v vi) (Seq.length vs);
    SZ.fits_lte (SZ.v dpos + SZ.v vi) (Seq.length vd);
    let x = A.(src.(SZ.add spos vi));
    A.(dst.(SZ.add dpos vi) <- x);
    i := SZ.add vi 1sz;
  };
  with v. assert (A.pts_to dst v);
  assert (pure (Seq.equal (Seq.slice v (SZ.v dpos) (SZ.v dpos + SZ.v n)) (Seq.slice vs (SZ.v spos) (SZ.v spos + SZ.v n))));
  ()
}
#pop-options

/// {2 The siblings of the distinct positions, level by level}

/// The sibling the distinct position `d` gets at `level`: `paths[8192 level + 32 d, +32)`.
let slot (vp: Seq.seq U8.t) (level d: nat) : Seq.seq U8.t =
  if 8192 * level + 32 * d + 32 <= Seq.length vp then Seq.slice vp (8192 * level + 32 * d) (8192 * level + 32 * d + 32)
  else Seq.empty

let slots_keep (v0 v1: Seq.seq U8.t) (l k: nat)
  : Lemma (requires Seq.length v1 == Seq.length v0 /\ 8192 * l + 32 * k <= Seq.length v0 /\
                    (forall (i: nat). i < 8192 * l + 32 * k ==> Seq.index v1 i == Seq.index v0 i))
          (ensures forall (d: nat). d < k ==> slot v1 l d == slot v0 l d)
  = let aux (d: nat) : Lemma (d < k ==> slot v1 l d == slot v0 l d) =
      if d < k then assert (Seq.equal (slot v1 l d) (slot v0 l d))
    in
    FStar.Classical.forall_intro aux

/// The sibling a node at `key` gets at a level whose siblings are `sibs`: the lookup, or the default.
let sibling_at (sibs: Seq.seq (nat & digest)) (key: nat) : digest = W.get_or (W.lookup key sibs) W.zero_digest

#push-options "--z3rlimit 200"
/// `paths[at, at + 32)` gets the sibling of the node at `key` among `nk[0, m)`, `sh`: the lookup, or zeros.
fn put_sibling (nk: A.array U64.t) (sh: A.array U8.t) (m: SZ.t) (key: U64.t) (paths: A.array U8.t) (at: SZ.t)
               (#pk: perm) (#vk: erased (Seq.seq U64.t)) (#ps: perm) (#vs: erased (Seq.seq U8.t))
               (#vp: erased (Seq.seq U8.t))
requires A.pts_to nk #pk vk ** A.pts_to sh #ps vs ** A.pts_to paths vp **
         pure (SZ.v m <= Seq.length vk /\ 32 * SZ.v m <= Seq.length vs /\ SZ.v at + 32 <= Seq.length vp)
ensures exists* vp'. A.pts_to nk #pk vk ** A.pts_to sh #ps vs ** A.pts_to paths vp' **
  pure (Seq.length vp' == Seq.length vp /\ SZ.v m <= Seq.length vk /\ 32 * SZ.v m <= Seq.length vs /\
        SZ.v at + 32 <= Seq.length vp /\
        Seq.slice vp' (SZ.v at) (SZ.v at + 32) == sibling_at (nodes_of vk vs (SZ.v m)) (U64.v key) /\
        (forall (i: nat). i < Seq.length vp /\ (i < SZ.v at \/ SZ.v at + 32 <= i) ==> Seq.index vp' i == Seq.index vp i))
{
  array_fits sh;
  let j = find nk m key;
  W.lookup_first (U64.v key) (nodes_of vk vs (SZ.v m)) (SZ.v j);
  if (SZ.lt j m) {
    SZ.fits_lte (32 * SZ.v j) (Seq.length vs);
    M.copy32 paths at sh (SZ.mul 32sz j);
  } else {
    zero32 paths at;
  }
}
#pop-options

#push-options "--z3rlimit 200"
/// Each distinct position's sibling at `level`, from the level's nodes `nk[0, m)` and their siblings `sh`.
fn record_level (pos: A.array U64.t) (n: SZ.t) (nk: A.array U64.t) (sh: A.array U8.t) (m: SZ.t) (level: U32.t)
                (paths: A.array U8.t)
                (#pp: perm) (#vpos: erased (Seq.seq U64.t)) (#pk: perm) (#vk: erased (Seq.seq U64.t))
                (#ps: perm) (#vs: erased (Seq.seq U8.t)) (#vp: erased (Seq.seq U8.t))
requires A.pts_to pos #pp vpos ** A.pts_to nk #pk vk ** A.pts_to sh #ps vs ** A.pts_to paths vp **
         pure (SZ.v n <= 256 /\ SZ.v n <= Seq.length vpos /\ SZ.v m <= Seq.length vk /\ 32 * SZ.v m <= Seq.length vs /\
               U32.v level < 32 /\ 262144 <= Seq.length vp)
ensures exists* vp'. A.pts_to pos #pp vpos ** A.pts_to nk #pk vk ** A.pts_to sh #ps vs ** A.pts_to paths vp' **
  pure (Seq.length vp' == Seq.length vp /\ SZ.v n <= 256 /\ SZ.v n <= Seq.length vpos /\
        SZ.v m <= Seq.length vk /\ 32 * SZ.v m <= Seq.length vs /\ 262144 <= Seq.length vp /\
        (forall (d: nat). d < SZ.v n ==>
           slot vp' (U32.v level) d ==
           sibling_at (nodes_of vk vs (SZ.v m)) (W.shift (U64.v (Seq.index vpos d)) (U32.v level))) /\
        (forall (i: nat). i < Seq.length vp /\ i < 8192 * U32.v level ==> Seq.index vp' i == Seq.index vp i))
{
  array_fits paths;
  array_fits sh;
  let base = SZ.mul 8192sz (SZ.uint32_to_sizet level);
  let mut d = 0sz;
  while (let vd = !d; SZ.lt vd n)
  invariant exists* (vd: SZ.t) (v: Seq.seq U8.t).
    R.pts_to d vd ** A.pts_to pos #pp vpos ** A.pts_to nk #pk vk ** A.pts_to sh #ps vs ** A.pts_to paths v **
    pure (SZ.v vd <= SZ.v n /\ Seq.length v == Seq.length vp /\ SZ.fits (Seq.length vp) /\ SZ.fits (Seq.length vs) /\
          SZ.v base == 8192 * U32.v level /\
          (forall (d': nat). d' < SZ.v vd ==>
             slot v (U32.v level) d' == sibling_at (nodes_of vk vs (SZ.v m)) (W.shift (U64.v (Seq.index vpos d')) (U32.v level))) /\
          (forall (i: nat). i < Seq.length vp /\ (i < SZ.v base \/ SZ.v base + 32 * SZ.v vd <= i) ==>
             Seq.index v i == Seq.index vp i))
  decreases (SZ.v n - SZ.v (!d))
  {
    let vd = !d;
    let p = A.(pos.(vd));
    let key = shift_u64 p level;
    let at = SZ.add base (SZ.mul 32sz vd);
    with v0. assert (A.pts_to paths v0);
    put_sibling nk sh m key paths at;
    with v1. assert (A.pts_to paths v1);
    slots_keep v0 v1 (U32.v level) (SZ.v vd);
    assert (pure (slot v1 (U32.v level) (SZ.v vd) ==
                  sibling_at (nodes_of vk vs (SZ.v m)) (W.shift (U64.v (Seq.index vpos (SZ.v vd))) (U32.v level))));
    d := SZ.add vd 1sz;
  };
  ()
}
#pop-options

/// What `slot` holds at the end: every level's sibling of every distinct position.
[@@"opaque_to_smt"]
let paths_ok (vp: Seq.seq U8.t) (ps: Seq.seq nat) (siblings: Seq.seq (Seq.seq (nat & digest))) (levels: nat) : prop =
  262144 <= Seq.length vp /\ levels <= 32 /\ Seq.length ps <= 256 /\
  (forall (l: nat) (d: nat). l < levels /\ d < Seq.length ps ==>
     slot vp l d == W.path_at siblings (Seq.index ps d) l)

let paths_ok_elim (vp: Seq.seq U8.t) (ps: Seq.seq nat) (siblings: Seq.seq (Seq.seq (nat & digest))) (levels l d: nat)
  : Lemma (requires paths_ok vp ps siblings levels /\ l < levels /\ d < Seq.length ps)
          (ensures slot vp l d == W.path_at siblings (Seq.index ps d) l)
  = reveal_opaque (`%paths_ok) paths_ok

let paths_ok_intro (vp: Seq.seq U8.t) (ps: Seq.seq nat) (siblings: Seq.seq (Seq.seq (nat & digest))) (levels: nat)
  : Lemma (requires 262144 <= Seq.length vp /\ levels <= 32 /\ Seq.length ps <= 256 /\
                    (forall (l: nat) (d: nat). l < levels /\ d < Seq.length ps ==>
                       slot vp l d == W.path_at siblings (Seq.index ps d) l))
          (ensures paths_ok vp ps siblings levels)
  = reveal_opaque (`%paths_ok) paths_ok

let paths_ok_zero (vp: Seq.seq U8.t) (ps: Seq.seq nat) (siblings: Seq.seq (Seq.seq (nat & digest)))
  : Lemma (requires 262144 <= Seq.length vp /\ Seq.length ps <= 256) (ensures paths_ok vp ps siblings 0)
  = paths_ok_intro vp ps siblings 0

/// A level's siblings, as `path_at` reads them.
let path_at_level (siblings: Seq.seq (Seq.seq (nat & digest))) (l: nat) (q: nat)
  : Lemma (requires l < Seq.length siblings)
          (ensures W.path_at siblings q l == sibling_at (Seq.index siblings l) (W.shift q l))
  = ()

let slot_keep_one (vp vp': Seq.seq U8.t) (l l' d: nat)
  : Lemma (requires l' < l /\ d < 256 /\ l <= 32 /\ 262144 <= Seq.length vp /\ Seq.length vp' == Seq.length vp /\
                    (forall (i: nat). i < Seq.length vp /\ i < 8192 * l ==> Seq.index vp' i == Seq.index vp i))
          (ensures slot vp' l' d == slot vp l' d)
  = FStar.Math.Lemmas.lemma_mult_le_left 8192 (l' + 1) l;
    assert (Seq.equal (slot vp' l' d) (slot vp l' d))

#push-options "--fuel 0 --ifuel 0 --z3rlimit 80"
let paths_step (vp vp': Seq.seq U8.t) (ps: Seq.seq nat) (siblings: Seq.seq (Seq.seq (nat & digest)))
               (sibs: Seq.seq (nat & digest)) (l: nat)
  : Lemma (requires paths_ok vp ps siblings l /\ l < 32 /\ l < Seq.length siblings /\ Seq.index siblings l == sibs /\
                    262144 <= Seq.length vp /\ Seq.length ps <= 256 /\ Seq.length vp' == Seq.length vp /\
                    (forall (d: nat). d < Seq.length ps ==> slot vp' l d == sibling_at sibs (W.shift (Seq.index ps d) l)) /\
                    (forall (i: nat). i < Seq.length vp /\ i < 8192 * l ==> Seq.index vp' i == Seq.index vp i))
          (ensures paths_ok vp' ps siblings (l + 1))
  = let aux (l': nat) (d: nat) : Lemma (l' < l + 1 /\ d < Seq.length ps ==>
                                         slot vp' l' d == W.path_at siblings (Seq.index ps d) l') =
      if l' < l + 1 && d < Seq.length ps then begin
        if l' = l then path_at_level siblings l (Seq.index ps d)
        else begin
          paths_ok_elim vp ps siblings l l' d;
          slot_keep_one vp vp' l l' d
        end
      end
    in
    FStar.Classical.forall_intro_2 aux;
    paths_ok_intro vp' ps siblings (l + 1)
#pop-options

#push-options "--z3rlimit 200"
/// `nk[0, np)` and `nh[0, 32 np)` get the parents.
fn take_parents (pk: A.array U64.t) (ph: A.array U8.t) (np: SZ.t) (nk: A.array U64.t) (nh: A.array U8.t)
                (#vpk: erased (Seq.seq U64.t)) (#vph: erased (Seq.seq U8.t))
                (#vk: erased (Seq.seq U64.t)) (#vh: erased (Seq.seq U8.t))
requires A.pts_to pk vpk ** A.pts_to ph vph ** A.pts_to nk vk ** A.pts_to nh vh **
         pure (SZ.v np <= Seq.length vpk /\ 32 * SZ.v np <= Seq.length vph /\ SZ.v np <= Seq.length vk /\
               32 * SZ.v np <= Seq.length vh)
ensures exists* vk' vh'. A.pts_to pk vpk ** A.pts_to ph vph ** A.pts_to nk vk' ** A.pts_to nh vh' **
  pure (Seq.length vk' == Seq.length vk /\ Seq.length vh' == Seq.length vh /\
        SZ.v np <= Seq.length vpk /\ 32 * SZ.v np <= Seq.length vph /\ SZ.v np <= Seq.length vk /\
        32 * SZ.v np <= Seq.length vh /\
        nodes_of vk' vh' (SZ.v np) == nodes_of vpk vph (SZ.v np))
{
  array_fits ph;
  copy_into nk 0sz pk 0sz np;
  SZ.fits_lte (32 * SZ.v np) (Seq.length vph);
  copy_into nh 0sz ph 0sz (SZ.mul 32sz np);
  with vk' vh'. assert (A.pts_to nk vk' ** A.pts_to nh vh');
  assert (pure (forall (i: nat). i < SZ.v np ==> Seq.index vk' i == Seq.index (Seq.slice vk' 0 (SZ.v np)) i));
  assert (pure (forall (i: nat). i < 32 * SZ.v np ==> Seq.index vh' i == Seq.index (Seq.slice vh' 0 (32 * SZ.v np)) i));
  nodes_of_same vpk vk' vph vh' (SZ.v np);
  ()
}
#pop-options

#push-options "--z3rlimit 400"
/// The climb from the leaves' nodes `nk, nh` (`n` of them) up `height` levels, the carried siblings read from
/// `b[co]`: every level's sibling of every distinct position into `paths`.
fn climb_all (pos: A.array U64.t) (n: SZ.t) (height: U32.t) (b: A.array U8.t) (co: SZ.t)
             (lvl ck nk pk: A.array U64.t) (nh ph sh paths pair node: A.array U8.t)
             (#pp: perm) (#vpos: erased (Seq.seq U64.t)) (#pb: perm) (#vb: erased W.bytes)
             (#vl: erased (Seq.seq U64.t)) (#vc: erased (Seq.seq U64.t)) (#vk: erased (Seq.seq U64.t))
             (#vpk: erased (Seq.seq U64.t)) (#vh: erased (Seq.seq U8.t)) (#vph: erased (Seq.seq U8.t))
             (#vs: erased (Seq.seq U8.t)) (#vp: erased (Seq.seq U8.t)) (#vpair: erased (Seq.seq U8.t))
             (#vnode: erased (Seq.seq U8.t))
requires A.pts_to pos #pp vpos ** A.pts_to b #pb vb ** A.pts_to lvl vl ** A.pts_to ck vc ** A.pts_to nk vk **
         A.pts_to pk vpk ** A.pts_to nh vh ** A.pts_to ph vph ** A.pts_to sh vs ** A.pts_to paths vp **
         A.pts_to pair vpair ** A.pts_to node vnode **
         pure (SZ.v n <= 256 /\ SZ.v n <= Seq.length vpos /\ U32.v height <= 32 /\
               SZ.v co + W.level_total (prefix vpos (SZ.v n)) 0 (U32.v height) <= Seq.length vb /\
               256 <= Seq.length vl /\ 256 <= Seq.length vc /\ 256 <= Seq.length vk /\ 256 <= Seq.length vpk /\
               8192 <= Seq.length vh /\ 8192 <= Seq.length vph /\ 8192 <= Seq.length vs /\
               262144 <= Seq.length vp /\ 64 <= Seq.length vpair /\ Seq.length vnode == 32)
ensures exists* vl' vc' vk' vpk' vh' vph' vs' vp' vpair' vnode'.
  A.pts_to pos #pp vpos ** A.pts_to b #pb vb ** A.pts_to lvl vl' ** A.pts_to ck vc' ** A.pts_to nk vk' **
  A.pts_to pk vpk' ** A.pts_to nh vh' ** A.pts_to ph vph' ** A.pts_to sh vs' ** A.pts_to paths vp' **
  A.pts_to pair vpair' ** A.pts_to node vnode' **
  pure (Seq.length vl' == Seq.length vl /\ Seq.length vc' == Seq.length vc /\ Seq.length vk' == Seq.length vk /\
        Seq.length vpk' == Seq.length vpk /\ Seq.length vh' == Seq.length vh /\ Seq.length vph' == Seq.length vph /\
        Seq.length vs' == Seq.length vs /\ Seq.length vp' == Seq.length vp /\ Seq.length vpair' == Seq.length vpair /\
        Seq.length vnode' == 32 /\ SZ.v n <= 256 /\ SZ.v n <= Seq.length vpos /\ U32.v height <= 32 /\
        SZ.v co + W.level_total (prefix vpos (SZ.v n)) 0 (U32.v height) <= Seq.length vb /\
        SZ.v n <= Seq.length vk /\ 32 * SZ.v n <= Seq.length vh /\
        paths_ok vp' (prefix vpos (SZ.v n))
          (W.climb_levels (W.carried_at vb (SZ.v co) (prefix vpos (SZ.v n)) 0 (U32.v height)) (nodes_of vk vh (SZ.v n)))
          (U32.v height))
{
  array_fits b;
  let ps : erased (Seq.seq nat) = hide (prefix vpos (SZ.v n));
  let carried : erased (Seq.seq (Seq.seq (nat & digest))) = hide (W.carried_at vb (SZ.v co) ps 0 (U32.v height));
  let nodes0 : erased (Seq.seq (nat & digest)) = hide (nodes_of vk vh (SZ.v n));
  let siblings : erased (Seq.seq (Seq.seq (nat & digest))) = hide (W.climb_levels carried nodes0);
  W.carried_at_length vb (SZ.v co) ps 0 (U32.v height);
  W.climb_levels_length carried nodes0;
  paths_ok_zero vp ps siblings;
  let mut l = 0ul;
  let mut m = n;
  let mut coff = co;
  while (let vl_ = !l; U32.lt vl_ height)
  invariant exists* (vl_: U32.t) (vm vcoff: SZ.t) (l1 c1 k1 pk1: Seq.seq U64.t) (h1 ph1 s1 p1 pr1 nd1: Seq.seq U8.t).
    R.pts_to l vl_ ** R.pts_to m vm ** R.pts_to coff vcoff **
    A.pts_to pos #pp vpos ** A.pts_to b #pb vb ** A.pts_to lvl l1 ** A.pts_to ck c1 ** A.pts_to nk k1 **
    A.pts_to pk pk1 ** A.pts_to nh h1 ** A.pts_to ph ph1 ** A.pts_to sh s1 ** A.pts_to paths p1 **
    A.pts_to pair pr1 ** A.pts_to node nd1 **
    pure (U32.v vl_ <= U32.v height /\ SZ.v vm <= SZ.v n /\
          Seq.length l1 == Seq.length vl /\ Seq.length c1 == Seq.length vc /\ Seq.length k1 == Seq.length vk /\
          Seq.length pk1 == Seq.length vpk /\ Seq.length h1 == Seq.length vh /\ Seq.length ph1 == Seq.length vph /\
          Seq.length s1 == Seq.length vs /\ Seq.length p1 == Seq.length vp /\ Seq.length pr1 == Seq.length vpair /\
          Seq.length nd1 == 32 /\ SZ.fits (Seq.length vb) /\
          Seq.length ps == SZ.v n /\ Seq.length (reveal carried) == U32.v height /\ Seq.length (reveal siblings) == U32.v height /\
          SZ.v vcoff == SZ.v co + W.level_total ps 0 (U32.v vl_) /\
          nodes_of k1 h1 (SZ.v vm) == W.nodes_after carried nodes0 (U32.v vl_) /\
          paths_ok p1 ps siblings (U32.v vl_))
  decreases (U32.v height - U32.v (!l))
  {
    let vl_ = !l;
    let vm = !m;
    let vcoff = !coff;
    let nc = carried_keys_impl pos n vl_ lvl ck;
    with c1. assert (A.pts_to ck c1);
    W.carried_at_index vb (SZ.v co) ps 0 (U32.v height) (U32.v vl_);
    W.carried_keys_length ps (U32.v vl_);
    assert (pure (Seq.equal (carried_of c1 (SZ.v nc) vb (SZ.v vcoff)) (Seq.index carried (U32.v vl_))));
    let np = climb_level_impl nk nh vm ck nc b vcoff sh pk ph pair node;
    W.climb_levels_index carried nodes0 (U32.v vl_);
    W.nodes_after_step carried nodes0 (U32.v vl_);
    with k1 s1. assert (A.pts_to nk k1 ** A.pts_to sh s1);
    with p0. assert (A.pts_to paths p0);
    record_level pos n nk sh vm vl_ paths;
    with p1. assert (A.pts_to paths p1);
    paths_step p0 p1 ps siblings (nodes_of k1 s1 (SZ.v vm)) (U32.v vl_);
    take_parents pk ph np nk nh;
    W.level_total_step ps 0 (U32.v vl_);
    W.level_total_mono ps 0 (U32.v vl_ + 1) (U32.v height);
    SZ.fits_lte (SZ.v vcoff + 32 * SZ.v nc) (Seq.length vb);
    coff := SZ.add vcoff (SZ.mul 32sz nc);
    m := np;
    l := U32.add vl_ 1ul;
  };
  ()
}
#pop-options

/// {2 The openings, written}

#push-options "--z3rlimit 120"
/// `sb[at + 32 l, +32)` gets distinct position `d`'s sibling at level `l`, for every `l < height`.
fn write_path (paths: A.array U8.t) (d height: SZ.t) (sb: A.array U8.t) (at: SZ.t)
              (#pp: perm) (#vp: erased (Seq.seq U8.t)) (#vs: erased (Seq.seq U8.t))
requires A.pts_to paths #pp vp ** A.pts_to sb vs **
         pure (SZ.v d < 256 /\ SZ.v height <= 32 /\ 262144 <= Seq.length vp /\ SZ.v at + 32 * SZ.v height <= Seq.length vs)
ensures exists* vs'. A.pts_to paths #pp vp ** A.pts_to sb vs' **
  pure (Seq.length vs' == Seq.length vs /\ SZ.v d < 256 /\ SZ.v height <= 32 /\ 262144 <= Seq.length vp /\
        SZ.v at + 32 * SZ.v height <= Seq.length vs /\
        (forall (l: nat). l < SZ.v height ==>
           Seq.slice vs' (SZ.v at + 32 * l) (SZ.v at + 32 * l + 32) == slot vp l (SZ.v d)) /\
        (forall (i: nat). i < Seq.length vs /\ (i < SZ.v at \/ SZ.v at + 32 * SZ.v height <= i) ==>
           Seq.index vs' i == Seq.index vs i))
{
  array_fits sb;
  array_fits paths;
  let mut l = 0sz;
  while (let vl = !l; SZ.lt vl height)
  invariant exists* (vl: SZ.t) (v: Seq.seq U8.t).
    R.pts_to l vl ** A.pts_to paths #pp vp ** A.pts_to sb v **
    pure (SZ.v vl <= SZ.v height /\ Seq.length v == Seq.length vs /\ SZ.fits (Seq.length vs) /\
          SZ.fits (Seq.length vp) /\
          (forall (l': nat). l' < SZ.v vl ==>
             Seq.slice v (SZ.v at + 32 * l') (SZ.v at + 32 * l' + 32) == slot vp l' (SZ.v d)) /\
          (forall (i: nat). i < Seq.length vs /\ (i < SZ.v at \/ SZ.v at + 32 * SZ.v vl <= i) ==>
             Seq.index v i == Seq.index vs i))
  decreases (SZ.v height - SZ.v (!l))
  {
    let vl = !l;
    with v0. assert (A.pts_to sb v0);
    let dst = SZ.add at (SZ.mul 32sz vl);
    M.copy32 sb dst paths (SZ.add (SZ.mul 8192sz vl) (SZ.mul 32sz d));
    with v1. assert (A.pts_to sb v1);
    kept_below v0 v1 (SZ.v dst);
    l := SZ.add vl 1sz;
  };
  ()
}
#pop-options

#push-options "--fuel 0 --ifuel 1"
/// Opening `j` of a phase written flat: its leaf at `lv[lo + j lw]`, its path at `sb[so + j 32 h]`, as the spec's.
let query_ok (vl: Seq.seq U64.t) (vs: Seq.seq U8.t) (lo lw so h: nat) (pp: W.pruned_phase)
             (siblings: Seq.seq (Seq.seq (nat & digest))) (j: nat) : prop =
  lo + j * lw + lw <= Seq.length vl /\ so + j * (32 * h) + 32 * h <= Seq.length vs /\ j < Seq.length pp.queries /\
  M.opening_of vl (lo + j * lw) lw vs (so + j * (32 * h)) h (Seq.index pp.queries j) ==
  W.opening_for pp siblings (Seq.index pp.queries j)

/// Writing at or above the `j`-th opening leaves the earlier ones.
let query_ok_keep (vl vl': Seq.seq U64.t) (vs vs': Seq.seq U8.t) (lo lw so h: nat) (pp: W.pruned_phase)
                  (siblings: Seq.seq (Seq.seq (nat & digest))) (j j': nat)
  : Lemma (requires query_ok vl vs lo lw so h pp siblings j' /\ j' < j /\
                    Seq.length vl' == Seq.length vl /\ Seq.length vs' == Seq.length vs /\
                    lo + j * lw <= Seq.length vl /\ so + j * (32 * h) <= Seq.length vs /\
                    (forall (i: nat). i < lo + j * lw ==> Seq.index vl' i == Seq.index vl i) /\
                    (forall (i: nat). i < so + j * (32 * h) ==> Seq.index vs' i == Seq.index vs i))
          (ensures query_ok vl' vs' lo lw so h pp siblings j')
  = mul_succ_le lw j' j;
    mul_succ_le (32 * h) j' j;
    leaf_frame vl vl' (lo + j' * lw) lw (lo + j * lw);
    path_frame vs vs' (so + j' * (32 * h)) h (so + j * (32 * h))

/// The opening written for a query: its leaf and, level by level, its siblings.
let query_ok_new (vl: Seq.seq U64.t) (vs: Seq.seq U8.t) (lo lw so h: nat) (pp: W.pruned_phase)
                 (siblings: Seq.seq (Seq.seq (nat & digest))) (j: nat)
  : Lemma (requires lo + j * lw + lw <= Seq.length vl /\ so + j * (32 * h) + 32 * h <= Seq.length vs /\
                    j < Seq.length pp.queries /\ h == pp.height /\
                    Seq.slice vl (lo + j * lw) (lo + j * lw + lw) ==
                      W.get_or (W.lookup (Seq.index pp.queries j) (W.zip pp.positions pp.leaves)) Seq.empty /\
                    (forall (l: nat). l < h ==>
                       Seq.slice vs (so + j * (32 * h) + 32 * l) (so + j * (32 * h) + 32 * l + 32) ==
                       W.path_at siblings (Seq.index pp.queries j) l))
          (ensures query_ok vl vs lo lw so h pp siblings j)
  = let q = Seq.index pp.queries j in
    let sb = so + j * (32 * h) in
    let aux (l: nat { l < h }) : Lemma (Seq.index (M.path_of vs sb h) l == Seq.index (Seq.init h (W.path_at siblings q)) l) =
      ()
    in
    FStar.Classical.forall_intro aux;
    assert (Seq.equal (M.path_of vs sb h) (Seq.init h (W.path_at siblings q)))

let queries_keep (vl vl': Seq.seq U64.t) (vs vs': Seq.seq U8.t) (lo lw so h: nat) (pp: W.pruned_phase)
                 (siblings: Seq.seq (Seq.seq (nat & digest))) (j: nat)
  : Lemma (requires (forall (j': nat). j' < j ==> query_ok vl vs lo lw so h pp siblings j') /\
                    Seq.length vl' == Seq.length vl /\ Seq.length vs' == Seq.length vs /\
                    lo + j * lw <= Seq.length vl /\ so + j * (32 * h) <= Seq.length vs /\
                    (forall (i: nat). i < lo + j * lw ==> Seq.index vl' i == Seq.index vl i) /\
                    (forall (i: nat). i < so + j * (32 * h) ==> Seq.index vs' i == Seq.index vs i))
          (ensures forall (j': nat). j' < j ==> query_ok vl' vs' lo lw so h pp siblings j')
  = let aux (j': nat) : Lemma (j' < j ==> query_ok vl' vs' lo lw so h pp siblings j') =
      if j' < j then query_ok_keep vl vl' vs vs' lo lw so h pp siblings j j'
    in
    FStar.Classical.forall_intro aux

let phase_eq (vi vl: Seq.seq U64.t) (vs: Seq.seq U8.t) (io lo lw so h count: nat) (pp: W.pruned_phase)
             (siblings: Seq.seq (Seq.seq (nat & digest)))
  : Lemma (requires io + count <= Seq.length vi /\ lo + count * lw <= Seq.length vl /\
                    so + count * (32 * h) <= Seq.length vs /\ Seq.length pp.queries == count /\
                    (forall (j: nat). j < count ==> U64.v (Seq.index vi (io + j)) == Seq.index pp.queries j) /\
                    (forall (j: nat). j < count ==> query_ok vl vs lo lw so h pp siblings j))
          (ensures M.phase_of vi io vl lo lw vs so h count == W.map (W.opening_for pp siblings) pp.queries)
  = assert (Seq.equal (M.phase_of vi io vl lo lw vs so h count) (W.map (W.opening_for pp siblings) pp.queries))

#pop-options

let fits_mul (a j c lim: nat) : Lemma (requires j <= c /\ c * a <= lim /\ SZ.fits lim) (ensures SZ.fits (j * a) /\ j * a <= c * a) =
  FStar.Math.Lemmas.lemma_mult_le_right a j c;
  SZ.fits_lte (j * a) lim

#push-options "--fuel 0 --ifuel 1"
let paths_row (vs vp: Seq.seq U8.t) (at h d q: nat) (ps: Seq.seq nat) (siblings: Seq.seq (Seq.seq (nat & digest)))
  : Lemma (requires paths_ok vp ps siblings h /\ d < Seq.length ps /\ Seq.index ps d == q /\
                    at + 32 * h <= Seq.length vs /\
                    (forall (l: nat). l < h ==> Seq.slice vs (at + 32 * l) (at + 32 * l + 32) == slot vp l d))
          (ensures forall (l: nat). l < h ==> Seq.slice vs (at + 32 * l) (at + 32 * l + 32) == W.path_at siblings q l)
  = let aux (l: nat) : Lemma (l < h ==> Seq.slice vs (at + 32 * l) (at + 32 * l + 32) == W.path_at siblings q l) =
      if l < h then paths_ok_elim vp ps siblings h l d
    in
    FStar.Classical.forall_intro aux

let leaf_found (pp: W.pruned_phase) (vpos: Seq.seq U64.t) (n: nat) (vleaves: Seq.seq U64.t) (lw: nat) (q: U64.t)
               (j d: nat)
  : Lemma (requires n <= Seq.length vpos /\ 64 * n <= Seq.length vleaves /\ lw <= 64 /\
                    pp.positions == prefix vpos n /\ pp.positions == W.distinct_positions pp.queries /\
                    pp.leaves == leaf_seq vleaves lw n /\ j < Seq.length pp.queries /\
                    Seq.index pp.queries j == U64.v q /\ d <= n /\ (d < n ==> Seq.index vpos d == q) /\
                    (forall (i: nat). i < d ==> Seq.index vpos i <> q))
          (ensures d < n /\ Seq.index pp.positions d == U64.v q /\
                   W.get_or (W.lookup (U64.v q) (W.zip pp.positions pp.leaves)) Seq.empty ==
                   Seq.slice vleaves (64 * d) (64 * d + lw))
  = find_mem vpos n q d;
    W.mem_at (U64.v q) pp.queries j;
    W.mem_distinct (U64.v q) pp.queries;
    W.lookup_first (U64.v q) (W.zip pp.positions pp.leaves) d
#pop-options

/// The facts about the phase `write_query` and `write_queries` rely on.
let phase_facts (pp: W.pruned_phase) (siblings: Seq.seq (Seq.seq (nat & digest))) (vi: Seq.seq U64.t) (io count: nat)
                (vpos: Seq.seq U64.t) (n: nat) (vleaves: Seq.seq U64.t) (lw: nat) (vp: Seq.seq U8.t) (h: nat) : prop =
  io + count <= Seq.length vi /\ n <= 256 /\ n <= Seq.length vpos /\ lw <= 64 /\ 64 * n <= Seq.length vleaves /\
  h <= 32 /\ Seq.length pp.queries == count /\
  (forall (j: nat). j < count ==> U64.v (Seq.index vi (io + j)) == Seq.index pp.queries j) /\
  pp.positions == prefix vpos n /\ pp.positions == W.distinct_positions pp.queries /\
  pp.leaves == leaf_seq vleaves lw n /\ pp.height == h /\ 262144 <= Seq.length vp /\
  paths_ok vp pp.positions siblings h

#push-options "--z3rlimit 200"
/// Query `j`'s opening into `lv` and `sb`: the leaf and the siblings of its distinct position.
fn write_query (idx: A.array U64.t) (io count: SZ.t) (pos: A.array U64.t) (n: SZ.t) (leaves: A.array U64.t)
               (lw: SZ.t) (paths: A.array U8.t) (height: SZ.t) (lv: A.array U64.t) (lo: SZ.t)
               (sb: A.array U8.t) (so: SZ.t) (j: SZ.t)
               (pp: erased W.pruned_phase) (siblings: erased (Seq.seq (Seq.seq (nat & digest))))
               (#pi: perm) (#vi: erased (Seq.seq U64.t)) (#ppos: perm) (#vpos: erased (Seq.seq U64.t))
               (#pl: perm) (#vleaves: erased (Seq.seq U64.t)) (#pp_: perm) (#vp: erased (Seq.seq U8.t))
               (#vl: erased (Seq.seq U64.t)) (#vs: erased (Seq.seq U8.t))
requires A.pts_to idx #pi vi ** A.pts_to pos #ppos vpos ** A.pts_to leaves #pl vleaves ** A.pts_to paths #pp_ vp **
         A.pts_to lv vl ** A.pts_to sb vs **
         pure (phase_facts pp siblings vi (SZ.v io) (SZ.v count) vpos (SZ.v n) vleaves (SZ.v lw) vp (SZ.v height) /\
               SZ.v j < SZ.v count /\
               SZ.v lo + SZ.v count * SZ.v lw <= Seq.length vl /\
               SZ.v so + SZ.v count * (32 * SZ.v height) <= Seq.length vs)
ensures exists* vl' vs'. A.pts_to idx #pi vi ** A.pts_to pos #ppos vpos ** A.pts_to leaves #pl vleaves **
  A.pts_to paths #pp_ vp ** A.pts_to lv vl' ** A.pts_to sb vs' **
  pure (Seq.length vl' == Seq.length vl /\ Seq.length vs' == Seq.length vs /\
        SZ.v lo + SZ.v j * SZ.v lw <= Seq.length vl /\ SZ.v so + SZ.v j * (32 * SZ.v height) <= Seq.length vs /\
        (forall (i: nat). i < SZ.v lo + SZ.v j * SZ.v lw ==> Seq.index vl' i == Seq.index vl i) /\
        (forall (i: nat). i < SZ.v so + SZ.v j * (32 * SZ.v height) ==> Seq.index vs' i == Seq.index vs i) /\
        query_ok vl' vs' (SZ.v lo) (SZ.v lw) (SZ.v so) (SZ.v height) pp siblings (SZ.v j))
{
  array_fits idx;
  array_fits lv;
  array_fits sb;
  let q = A.(idx.(SZ.add io j));
  assert (pure (U64.v q == Seq.index (reveal pp).W.queries (SZ.v j)));
  let d = find pos n q;
  leaf_found pp vpos (SZ.v n) vleaves (SZ.v lw) q (SZ.v j) (SZ.v d);
  fits_mul (SZ.v lw) (SZ.v j) (SZ.v count) (Seq.length vl);
  fits_mul (32 * SZ.v height) (SZ.v j) (SZ.v count) (Seq.length vs);
  mul_succ_le (SZ.v lw) (SZ.v j) (SZ.v count);
  mul_succ_le (32 * SZ.v height) (SZ.v j) (SZ.v count);
  let lb = add_mul lo j lw (Seq.length vl);
  let sbo = add_mul32 so j height (Seq.length vs);
  assert (pure (SZ.v lb == SZ.v lo + SZ.v j * SZ.v lw));
  assert (pure (SZ.v sbo == SZ.v so + SZ.v j * (32 * SZ.v height)));
  let ds = SZ.mul 64sz d;
  copy_into lv lb leaves ds lw;
  with l1. assert (A.pts_to lv l1);
  assert (pure (Seq.slice l1 (SZ.v lb) (SZ.v lb + SZ.v lw) == Seq.slice vleaves (64 * SZ.v d) (64 * SZ.v d + SZ.v lw)));
  write_path paths d height sb sbo;
  with l2 s2. assert (A.pts_to lv l2 ** A.pts_to sb s2);
  paths_row s2 vp (SZ.v sbo) (SZ.v height) (SZ.v d) (U64.v q) (reveal pp).W.positions siblings;
  assert (pure (Seq.slice l2 (SZ.v lo + SZ.v j * SZ.v lw) (SZ.v lo + SZ.v j * SZ.v lw + SZ.v lw) ==
                W.get_or (W.lookup (Seq.index (reveal pp).W.queries (SZ.v j))
                                   (W.zip (reveal pp).W.positions (reveal pp).W.leaves)) Seq.empty));
  assert (pure (forall (l: nat). l < SZ.v height ==>
                  Seq.slice s2 (SZ.v so + SZ.v j * (32 * SZ.v height) + 32 * l)
                               (SZ.v so + SZ.v j * (32 * SZ.v height) + 32 * l + 32) ==
                  W.path_at siblings (Seq.index (reveal pp).W.queries (SZ.v j)) l));
  query_ok_new l2 s2 (SZ.v lo) (SZ.v lw) (SZ.v so) (SZ.v height) pp siblings (SZ.v j);
  ()
}
#pop-options

#push-options "--z3rlimit 200"
/// Every query's opening into `lv` and `sb`.
fn write_queries (idx: A.array U64.t) (io count: SZ.t) (pos: A.array U64.t) (n: SZ.t) (leaves: A.array U64.t)
                 (lw: SZ.t) (paths: A.array U8.t) (height: SZ.t) (lv: A.array U64.t) (lo: SZ.t)
                 (sb: A.array U8.t) (so: SZ.t)
                 (pp: erased W.pruned_phase) (siblings: erased (Seq.seq (Seq.seq (nat & digest))))
                 (#pi: perm) (#vi: erased (Seq.seq U64.t)) (#ppos: perm) (#vpos: erased (Seq.seq U64.t))
                 (#pl: perm) (#vleaves: erased (Seq.seq U64.t)) (#pp_: perm) (#vp: erased (Seq.seq U8.t))
                 (#vl: erased (Seq.seq U64.t)) (#vs: erased (Seq.seq U8.t))
requires A.pts_to idx #pi vi ** A.pts_to pos #ppos vpos ** A.pts_to leaves #pl vleaves ** A.pts_to paths #pp_ vp **
         A.pts_to lv vl ** A.pts_to sb vs **
         pure (phase_facts pp siblings vi (SZ.v io) (SZ.v count) vpos (SZ.v n) vleaves (SZ.v lw) vp (SZ.v height) /\
               SZ.v lo + SZ.v count * SZ.v lw <= Seq.length vl /\
               SZ.v so + SZ.v count * (32 * SZ.v height) <= Seq.length vs)
ensures exists* vl' vs'. A.pts_to idx #pi vi ** A.pts_to pos #ppos vpos ** A.pts_to leaves #pl vleaves **
  A.pts_to paths #pp_ vp ** A.pts_to lv vl' ** A.pts_to sb vs' **
  pure (Seq.length vl' == Seq.length vl /\ Seq.length vs' == Seq.length vs /\
        SZ.v io + SZ.v count <= Seq.length vi /\ SZ.v lo + SZ.v count * SZ.v lw <= Seq.length vl /\
        SZ.v so + SZ.v count * (32 * SZ.v height) <= Seq.length vs /\
        (forall (i: nat). i < SZ.v lo ==> Seq.index vl' i == Seq.index vl i) /\
        (forall (i: nat). i < SZ.v so ==> Seq.index vs' i == Seq.index vs i) /\
        M.phase_of vi (SZ.v io) vl' (SZ.v lo) (SZ.v lw) vs' (SZ.v so) (SZ.v height) (SZ.v count) ==
        W.map (W.opening_for pp siblings) (reveal pp).W.queries)
{
  let mut j = 0sz;
  while (let vj = !j; SZ.lt vj count)
  invariant exists* (vj: SZ.t) (l1: Seq.seq U64.t) (s1: Seq.seq U8.t).
    R.pts_to j vj ** A.pts_to idx #pi vi ** A.pts_to pos #ppos vpos ** A.pts_to leaves #pl vleaves **
    A.pts_to paths #pp_ vp ** A.pts_to lv l1 ** A.pts_to sb s1 **
    pure (SZ.v vj <= SZ.v count /\ Seq.length l1 == Seq.length vl /\ Seq.length s1 == Seq.length vs /\
          (forall (i: nat). i < SZ.v lo ==> Seq.index l1 i == Seq.index vl i) /\
          (forall (i: nat). i < SZ.v so ==> Seq.index s1 i == Seq.index vs i) /\
          (forall (j': nat). j' < SZ.v vj ==>
             query_ok l1 s1 (SZ.v lo) (SZ.v lw) (SZ.v so) (SZ.v height) pp siblings j'))
  decreases (SZ.v count - SZ.v (!j))
  {
    let vj = !j;
    with l1 s1. assert (A.pts_to lv l1 ** A.pts_to sb s1);
    write_query idx io count pos n leaves lw paths height lv lo sb so vj pp siblings;
    with l2 s2. assert (A.pts_to lv l2 ** A.pts_to sb s2);
    queries_keep l1 l2 s1 s2 (SZ.v lo) (SZ.v lw) (SZ.v so) (SZ.v height) pp siblings (SZ.v vj);
    j := SZ.add vj 1sz;
  };
  with l1 s1. assert (A.pts_to lv l1 ** A.pts_to sb s1);
  phase_eq vi l1 s1 (SZ.v io) (SZ.v lo) (SZ.v lw) (SZ.v so) (SZ.v height) (SZ.v count) pp siblings;
  ()
}
#pop-options

#push-options "--fuel 0 --ifuel 1"

/// {2 The rows}

/// Leaf `d` holds row `d` padded: `leaves[64 d, 64 d + lw)`.
let leaf_ok (v: Seq.seq U64.t) (vb: W.bytes) (ro rw lw d: nat) : prop =
  ro + (8 * rw) * d + 8 * rw <= Seq.length vb /\ 64 * d + lw <= Seq.length v /\ rw <= lw /\
  Seq.slice v (64 * d) (64 * d + lw) == W.pad_to lw (W.words_at vb (ro + (8 * rw) * d) rw)

#push-options "--z3rlimit 200"
/// The `n` rows from `b[ro]`, each `rw` words, padded to `lw` words into `leaves[64 d, 64 d + lw)`.
fn read_leaves (b: A.array U8.t) (ro rw lw n: SZ.t) (leaves: A.array U64.t)
               (#p: perm) (#vb: erased W.bytes) (#vl: erased (Seq.seq U64.t))
requires A.pts_to b #p vb ** A.pts_to leaves vl **
         pure (SZ.v rw <= SZ.v lw /\ SZ.v lw <= 64 /\ SZ.v n <= 256 /\
               SZ.v ro + (8 * SZ.v rw) * SZ.v n <= Seq.length vb /\ 16384 <= Seq.length vl)
ensures exists* vl'. A.pts_to b #p vb ** A.pts_to leaves vl' **
  pure (Seq.length vl' == Seq.length vl /\ SZ.v ro + (8 * SZ.v rw) * SZ.v n <= Seq.length vb /\
        64 * SZ.v n <= Seq.length vl /\ SZ.v lw <= 64 /\
        leaf_seq vl' (SZ.v lw) (SZ.v n) == W.map (W.pad_to (SZ.v lw)) (W.rows_at vb (SZ.v ro) (SZ.v rw) (SZ.v n)))
{
  array_fits b;
  array_fits leaves;
  let mut d = 0sz;
  while (let vd = !d; SZ.lt vd n)
  invariant exists* (vd: SZ.t) (v: Seq.seq U64.t).
    R.pts_to d vd ** A.pts_to b #p vb ** A.pts_to leaves v **
    pure (SZ.v vd <= SZ.v n /\ Seq.length v == Seq.length vl /\ SZ.fits (Seq.length vb) /\
          SZ.fits (Seq.length vl) /\
          (forall (d': nat). d' < SZ.v vd ==> leaf_ok v vb (SZ.v ro) (SZ.v rw) (SZ.v lw) d'))
  decreases (SZ.v n - SZ.v (!d))
  {
    let vd = !d;
    W.row_bound (8 * SZ.v rw) (SZ.v vd) (SZ.v n);
    SZ.fits_lte ((8 * SZ.v rw) * SZ.v vd) (Seq.length vb);
    let rb = SZ.add ro (SZ.mul (SZ.mul 8sz rw) vd);
    with v0. assert (A.pts_to leaves v0);
    read_leaf b rb rw lw leaves (SZ.mul 64sz vd);
    with v1. assert (A.pts_to leaves v1);
    kept_below v0 v1 (64 * SZ.v vd);
    d := SZ.add vd 1sz;
  };
  with v. assert (A.pts_to leaves v);
  assert (pure (forall (d': nat). d' < SZ.v n ==> leaf_ok v vb (SZ.v ro) (SZ.v rw) (SZ.v lw) d'));
  assert (pure (Seq.equal (leaf_seq v (SZ.v lw) (SZ.v n))
                          (W.map (W.pad_to (SZ.v lw)) (W.rows_at vb (SZ.v ro) (SZ.v rw) (SZ.v n)))));
  ()
}
#pop-options

/// Whether the carried siblings fit, and their bytes.
type fit = { fok: bool; fused: SZ.t }

#push-options "--z3rlimit 160 --fuel 1"
/// Whether the carried siblings of `height` levels fit in `avail` bytes (`level_total positions 0 height`), and
/// then how many bytes they take.
fn carried_fits (pos: A.array U64.t) (n: SZ.t) (height: U32.t) (lvl ck: A.array U64.t) (avail: SZ.t)
                (#pp: perm) (#vpos: erased (Seq.seq U64.t)) (#vl: erased (Seq.seq U64.t)) (#vc: erased (Seq.seq U64.t))
requires A.pts_to pos #pp vpos ** A.pts_to lvl vl ** A.pts_to ck vc **
         pure (SZ.v n <= 256 /\ SZ.v n <= Seq.length vpos /\ SZ.v n <= Seq.length vl /\ SZ.v n <= Seq.length vc /\
               U32.v height <= 32)
returns r: fit
ensures exists* vl' vc'. A.pts_to pos #pp vpos ** A.pts_to lvl vl' ** A.pts_to ck vc' **
  pure (Seq.length vl' == Seq.length vl /\ Seq.length vc' == Seq.length vc /\ SZ.v n <= Seq.length vpos /\
        r.fok == (W.level_total (prefix vpos (SZ.v n)) 0 (U32.v height) <= SZ.v avail) /\
        (r.fok ==> SZ.v r.fused == W.level_total (prefix vpos (SZ.v n)) 0 (U32.v height)))
{
  let ps : erased (Seq.seq nat) = hide (prefix vpos (SZ.v n));
  let mut l = 0ul;
  let mut rem = avail;
  let mut good = true;
  while (let vl_ = !l; let g = !good; g && U32.lt vl_ height)
  invariant exists* (vl_: U32.t) (vrem: SZ.t) (g: bool) (v1 v2: Seq.seq U64.t).
    R.pts_to l vl_ ** R.pts_to rem vrem ** R.pts_to good g **
    A.pts_to pos #pp vpos ** A.pts_to lvl v1 ** A.pts_to ck v2 **
    pure (U32.v vl_ <= U32.v height /\ Seq.length v1 == Seq.length vl /\ Seq.length v2 == Seq.length vc /\
          SZ.v n <= Seq.length vpos /\ Seq.length ps == SZ.v n /\ SZ.v vrem <= SZ.v avail /\
          (g ==> W.level_total ps 0 (U32.v vl_) + SZ.v vrem == SZ.v avail) /\
          (not g ==> W.level_total ps 0 (U32.v height) > SZ.v avail))
  decreases (U32.v height - U32.v (!l) + (if !good then 1 else 0))
  {
    let vl_ = !l;
    let vrem = !rem;
    let nc = carried_keys_impl pos n vl_ lvl ck;
    W.carried_keys_length ps (U32.v vl_);
    W.level_total_step ps 0 (U32.v vl_);
    let c = SZ.mul 32sz nc;
    if (SZ.lt vrem c) {
      W.level_total_mono ps 0 (U32.v vl_ + 1) (U32.v height);
      good := false;
    } else {
      rem := SZ.sub vrem c;
      l := U32.add vl_ 1ul;
    }
  };
  let g = !good;
  let vrem = !rem;
  Mkfit g (SZ.sub avail vrem)
}
#pop-options

/// {2 A phase}

/// The header's result: its checks passed, the query count, the distinct positions, the height, leaf and row widths.
type hdr = { hok: bool; hcount: SZ.t; hn: SZ.t; hh: SZ.t; hlw: SZ.t; hrw: SZ.t }

inline_for_extraction
let hdr_fail : hdr = { hok = false; hcount = 0sz; hn = 0sz; hh = 0sz; hlw = 0sz; hrw = 0sz }

/// `last_fits`: some distinct position, and the last below `2^height`.
fn last_fits_impl (pos: A.array U64.t) (n: SZ.t) (height: U32.t) (#pp: perm) (#vpos: erased (Seq.seq U64.t))
requires A.pts_to pos #pp vpos ** pure (SZ.v n <= Seq.length vpos /\ U32.v height < 64)
returns r: bool
ensures A.pts_to pos #pp vpos ** pure (SZ.v n <= Seq.length vpos /\ r == W.last_fits (prefix vpos (SZ.v n)) (U32.v height))
{
  if (SZ.gt n 0sz) {
    let last = A.(pos.(SZ.sub n 1sz));
    (shift_u64 last height = 0uL)
  } else {
    false
  }
}

let header_facts (vb: W.bytes) (off count h lw rw n: nat) (vi: Seq.seq U64.t) (io: nat) (vpos: Seq.seq U64.t) : prop =
  header_ok vb off count /\
  (let ho = off + 4 + 4 * count in
   h == W.u32_at vb ho /\ lw == W.u32_at vb (ho + 4) /\ rw == W.u32_at vb (ho + 8) /\
   h <= 32 /\ lw <= 64 /\ rw <= lw /\ n <= count /\ n <= Seq.length vpos /\ io + count <= Seq.length vi /\
   prefix vpos n == W.distinct_positions (W.u32s_at vb (off + 4) count) /\
   W.last_fits (prefix vpos n) h /\
   (forall (j: nat). j < count ==> U64.v (Seq.index vi (io + j)) == Seq.index (W.u32s_at vb (off + 4) count) j))

let slice_frame (#t: Type) (v v': Seq.seq t) (k: nat)
  : Lemma (requires k <= Seq.length v /\ k <= Seq.length v' /\ Seq.slice v' 0 k == Seq.slice v 0 k)
          (ensures forall (i: nat). i < k ==> Seq.index v' i == Seq.index v i)
  = let aux (i: nat) : Lemma (i < k ==> Seq.index v' i == Seq.index v i) =
      if i < k then begin Seq.lemma_index_slice v' 0 k i; Seq.lemma_index_slice v 0 k i end
    in
    FStar.Classical.forall_intro aux

let phase_c_short (b: W.bytes) (off: nat)
  : Lemma (requires off + 4 > Seq.length b) (ensures W.phase_c b off == None) = ()

let phase_c_many (b: W.bytes) (off: nat)
  : Lemma (requires off + 4 <= Seq.length b /\ W.u32_at b off > W.max_queries) (ensures W.phase_c b off == None) = ()

let phase_c_cut (b: W.bytes) (off: nat)
  : Lemma (requires off + 4 <= Seq.length b /\ W.u32_at b off <= W.max_queries /\
                    off + 4 + 4 * W.u32_at b off + 12 > Seq.length b)
          (ensures W.phase_c b off == None) = ()

#push-options "--z3rlimit 400"
/// A phase's header: the queries into `idx[io, io + count)`, their distinct positions into `pos[0, n)`, the
/// height and the widths, and every check before the rows.
fn phase_head (b: A.array U8.t) (len off: SZ.t) (idx: A.array U64.t) (io: SZ.t) (pos: A.array U64.t)
              (#p: perm) (#vb: erased W.bytes) (#vi: erased (Seq.seq U64.t)) (#vpos: erased (Seq.seq U64.t))
requires A.pts_to b #p vb ** A.pts_to idx vi ** A.pts_to pos vpos **
         pure (SZ.v len == Seq.length vb /\ SZ.v off <= SZ.v len /\ SZ.v io + 256 <= Seq.length vi /\
               256 <= Seq.length vpos)
returns r: hdr
ensures exists* vi' vpos'. A.pts_to b #p vb ** A.pts_to idx vi' ** A.pts_to pos vpos' **
  pure (Seq.length vi' == Seq.length vi /\ Seq.length vpos' == Seq.length vpos /\
        (forall (i: nat). i < SZ.v io /\ i < Seq.length vi ==> Seq.index vi' i == Seq.index vi i) /\
        (not r.hok ==> W.phase_c vb (SZ.v off) == None) /\
        (r.hok ==> header_facts vb (SZ.v off) (SZ.v r.hcount) (SZ.v r.hh) (SZ.v r.hlw) (SZ.v r.hrw) (SZ.v r.hn)
                                vi' (SZ.v io) vpos'))
{
  array_fits b;
  array_fits idx;
  if (SZ.lt (SZ.sub len off) 4sz) {
    phase_c_short vb (SZ.v off);
    hdr_fail
  } else {
    let c64 = load_u32 b off;
    if (U64.gt c64 256uL) {
      phase_c_many vb (SZ.v off);
      hdr_fail
    } else {
      let count = SZ.uint64_to_sizet c64;
      let qo = SZ.add off 4sz;
      let need = SZ.add (SZ.mul 4sz count) 12sz;
      if (SZ.lt (SZ.sub len qo) need) {
        phase_c_cut vb (SZ.v off);
        hdr_fail
      } else {
        let ho = SZ.add qo (SZ.mul 4sz count);
        assert (pure (SZ.v ho + 12 <= SZ.v len /\ SZ.v ho == SZ.v off + 4 + 4 * SZ.v count));
        assert (pure (header_ok vb (SZ.v off) (SZ.v count)));
        let h64 = load_u32 b ho;
        let lw64 = load_u32 b (SZ.add ho 4sz);
        let rw64 = load_u32 b (SZ.add ho 8sz);
        read_queries b qo idx io count;
        with vi1. assert (A.pts_to idx vi1);
        slice_frame vi vi1 (SZ.v io);
        let queries : erased (Seq.seq nat) = hide (W.u32s_at vb (SZ.v qo) (SZ.v count));
        assert (pure (Seq.equal (Seq.slice (prefix vi1 (SZ.v io + SZ.v count)) (SZ.v io) (SZ.v io + SZ.v count))
                                queries));
        sort_queries idx io count pos;
        let n = dedup_in_place pos count;
        with vpos1. assert (A.pts_to pos vpos1);
        assert (pure (prefix vpos1 (SZ.v n) == W.distinct_positions queries));
        phase_c_head vb (SZ.v off) (SZ.v count);
        if (U64.gt h64 32uL || U64.gt lw64 64uL || U64.gt rw64 lw64) {
          hdr_fail
        } else {
          FStar.Math.Lemmas.small_mod (U64.v h64) (pow2 32);
          let fits = last_fits_impl pos n (Cast.uint64_to_uint32 h64);
          if (not fits) {
            hdr_fail
          } else {
            Mkhdr true count n (SZ.uint64_to_sizet h64) (SZ.uint64_to_sizet lw64) (SZ.uint64_to_sizet rw64)
          }
        }
      }
    }
  }
}
#pop-options

/// Whether the row width is not the least: it is positive and every leaf's first row word is zero.
fn leading_zero (leaves: A.array U64.t) (n lw rw: SZ.t) (#pl: perm) (#vl: erased (Seq.seq U64.t))
requires A.pts_to leaves #pl vl ** pure (SZ.v rw <= SZ.v lw /\ SZ.v lw <= 64 /\ 64 * SZ.v n <= Seq.length vl)
returns z: bool
ensures A.pts_to leaves #pl vl **
  pure (64 * SZ.v n <= Seq.length vl /\ SZ.v rw <= SZ.v lw /\ SZ.v lw <= 64 /\
        z == (0 < SZ.v rw && W.all_zero_at (SZ.v lw - SZ.v rw) (leaf_seq vl (SZ.v lw) (SZ.v n))))
{
  if (SZ.gt rw 0sz) {
    rows_zero leaves n lw rw
  } else {
    false
  }
}

/// The rows' check, the carried siblings' bytes, and where the phase ends.
type rows_res = { rok: bool; rco: SZ.t; rnext: SZ.t }

inline_for_extraction
let rows_fail : rows_res = { rok = false; rco = 0sz; rnext = 0sz }

let rows_fit_iff (x rw n: nat)
  : Lemma ((if rw = 0 then true else not (x / (8 * rw) < n)) == ((8 * rw) * n <= x))
  = if rw > 0 then div_lt x (8 * rw) n

#push-options "--z3rlimit 400"
/// After the header: the rows into `leaves`, the leading-zero check, and the carried siblings' bytes.
fn phase_rows_impl (b: A.array U8.t) (len ro rw lw h n: SZ.t) (pos leaves lvl ck: A.array U64.t)
                   (queries: erased (Seq.seq nat))
                   (#p: perm) (#vb: erased W.bytes) (#pp: perm) (#vpos: erased (Seq.seq U64.t))
                   (#vl: erased (Seq.seq U64.t)) (#vlv: erased (Seq.seq U64.t)) (#vc: erased (Seq.seq U64.t))
requires A.pts_to b #p vb ** A.pts_to pos #pp vpos ** A.pts_to leaves vl ** A.pts_to lvl vlv ** A.pts_to ck vc **
         pure (SZ.v len == Seq.length vb /\ SZ.v ro <= SZ.v len /\ SZ.v rw <= SZ.v lw /\ SZ.v lw <= 64 /\
               SZ.v h <= 32 /\ SZ.v n <= 256 /\ SZ.v n <= Seq.length vpos /\ 16384 <= Seq.length vl /\
               256 <= Seq.length vlv /\ 256 <= Seq.length vc)
returns r: rows_res
ensures exists* vl' vlv' vc'. A.pts_to b #p vb ** A.pts_to pos #pp vpos ** A.pts_to leaves vl' **
  A.pts_to lvl vlv' ** A.pts_to ck vc' **
  pure (Seq.length vl' == Seq.length vl /\ Seq.length vlv' == Seq.length vlv /\ Seq.length vc' == Seq.length vc /\
        SZ.v n <= Seq.length vpos /\ 64 * SZ.v n <= Seq.length vl /\ SZ.v rw <= SZ.v lw /\ SZ.v lw <= 64 /\
        r.rok == Some? (phase_rows vb queries (prefix vpos (SZ.v n)) (SZ.v h) (SZ.v lw) (SZ.v rw) (SZ.v ro)) /\
        (r.rok ==>
          SZ.v ro + (8 * SZ.v rw) * SZ.v n <= Seq.length vb /\ SZ.v r.rco == SZ.v ro + (8 * SZ.v rw) * SZ.v n /\
          SZ.v r.rco + W.level_total (prefix vpos (SZ.v n)) 0 (SZ.v h) <= Seq.length vb /\
          SZ.v r.rnext == SZ.v r.rco + W.level_total (prefix vpos (SZ.v n)) 0 (SZ.v h) /\
          leaf_seq vl' (SZ.v lw) (SZ.v n) == W.map (W.pad_to (SZ.v lw)) (W.rows_at vb (SZ.v ro) (SZ.v rw) (SZ.v n))))
{
  array_fits b;
  rows_fit_iff (SZ.v len - SZ.v ro) (SZ.v rw) (SZ.v n);
  let rows_fit = (if (SZ.eq rw 0sz) then true else not (SZ.lt (SZ.div (SZ.sub len ro) (SZ.mul 8sz rw)) n));
  if (not rows_fit) {
    rows_fail
  } else {
    SZ.fits_lte ((8 * SZ.v rw) * SZ.v n) (SZ.v len);
    let co = SZ.add ro (SZ.mul (SZ.mul 8sz rw) n);
    read_leaves b ro rw lw n leaves;
    let zero = leading_zero leaves n lw rw;
    if (zero) {
      rows_fail
    } else {
      FStar.Math.Lemmas.small_mod (SZ.v h) (pow2 32);
      let f = carried_fits pos n (SZ.sizet_to_uint32 h) lvl ck (SZ.sub len co);
      if (not f.fok) {
        rows_fail
      } else {
        Mkrows_res true co (SZ.add co f.fused)
      }
    }
  }
}
#pop-options

/// One phase's result: it decoded, where the next starts, its query count, height and leaf width.
type phase_res = { pok: bool; pnext: SZ.t; pcount: SZ.t; pheight: SZ.t; pwidth: SZ.t }

inline_for_extraction
let phase_fail : phase_res = { pok = false; pnext = 0sz; pcount = 0sz; pheight = 0sz; pwidth = 0sz }

/// What `read_phase_core` gives: success exactly when `phase_c` does, and then the phase's openings, flat.
let phase_post (vb: W.bytes) (off: nat) (r: phase_res) (vi vl: Seq.seq U64.t) (vs: Seq.seq U8.t) (io lo so: nat) : prop =
  r.pok == Some? (W.phase_c vb off) /\
  (r.pok ==>
    (let pp = fst (Some?.v (W.phase_c vb off)) in
     let count = SZ.v r.pcount in
     let h = SZ.v r.pheight in
     let w = SZ.v r.pwidth in
     SZ.v r.pnext == snd (Some?.v (W.phase_c vb off)) /\ SZ.v r.pnext <= Seq.length vb /\
     count == Seq.length pp.queries /\ h == pp.height /\ w == pp.leaf_words /\
     count <= 256 /\ h <= 32 /\ w <= 64 /\
     io + count <= Seq.length vi /\ lo + count * w <= Seq.length vl /\ so + count * (32 * h) <= Seq.length vs /\
     M.phase_of vi io vl lo w vs so h count == W.unprune_phase pp))

let scratch_lens (v1 v2 v3 v4 v5 v6: Seq.seq U64.t) (v7 v8 v9 v10 v11 v12 v13: Seq.seq U8.t) : prop =
  Seq.length v1 == 256 /\ Seq.length v2 == 16384 /\ Seq.length v3 == 256 /\ Seq.length v4 == 256 /\
  Seq.length v5 == 256 /\ Seq.length v6 == 256 /\ Seq.length v7 == 8192 /\ Seq.length v8 == 8192 /\
  Seq.length v9 == 8192 /\ Seq.length v10 == 262144 /\ Seq.length v11 == 64 /\ Seq.length v12 == 32 /\
  Seq.length v13 == 512

let mul_le (a b c d: nat) : Lemma (requires a <= c /\ b <= d) (ensures a * b <= c * d) =
  FStar.Math.Lemmas.lemma_mult_le_right b a c;
  FStar.Math.Lemmas.lemma_mult_le_left c b d

#push-options "--z3rlimit 400"
/// The phase's openings from its parsed parts: the leaves hashed, the climb, every query's opening written.
fn phase_out (b: A.array U8.t) (co: SZ.t) (idx: A.array U64.t) (io count: SZ.t) (pos: A.array U64.t) (n: SZ.t)
             (leaves: A.array U64.t) (lw h: SZ.t) (lv: A.array U64.t) (lo: SZ.t) (sb: A.array U8.t) (so: SZ.t)
             (lvl ck nk pk: A.array U64.t) (nh ph sh paths pair node buf: A.array U8.t)
             (pp: erased W.pruned_phase)
             (#p: perm) (#vb: erased W.bytes) (#pi: perm) (#vi: erased (Seq.seq U64.t)) (#ppos: perm)
             (#vpos: erased (Seq.seq U64.t)) (#pl: perm) (#vleaves: erased (Seq.seq U64.t))
             (#vl: erased (Seq.seq U64.t)) (#vs: erased (Seq.seq U8.t))
             (#v3 #v4 #v5 #v6: erased (Seq.seq U64.t)) (#v7 #v8 #v9 #v10 #v11 #v12 #v13: erased (Seq.seq U8.t))
requires A.pts_to b #p vb ** A.pts_to idx #pi vi ** A.pts_to pos #ppos vpos ** A.pts_to leaves #pl vleaves **
         A.pts_to lv vl ** A.pts_to sb vs **
         A.pts_to lvl v3 ** A.pts_to ck v4 ** A.pts_to nk v5 ** A.pts_to pk v6 ** A.pts_to nh v7 ** A.pts_to ph v8 **
         A.pts_to sh v9 ** A.pts_to paths v10 ** A.pts_to pair v11 ** A.pts_to node v12 ** A.pts_to buf v13 **
         pure (SZ.v io + SZ.v count <= Seq.length vi /\ SZ.v n <= 256 /\ SZ.v n <= Seq.length vpos /\
               SZ.v lw <= 64 /\ 64 * SZ.v n <= Seq.length vleaves /\ SZ.v h <= 32 /\
               SZ.v lo + SZ.v count * SZ.v lw <= Seq.length vl /\
               SZ.v so + SZ.v count * (32 * SZ.v h) <= Seq.length vs /\
               SZ.v co + W.level_total (prefix vpos (SZ.v n)) 0 (SZ.v h) <= Seq.length vb /\
               Seq.length (reveal pp).W.queries == SZ.v count /\
               (forall (j: nat). j < SZ.v count ==> U64.v (Seq.index vi (SZ.v io + j)) == Seq.index (reveal pp).W.queries j) /\
               (reveal pp).W.positions == prefix vpos (SZ.v n) /\
               (reveal pp).W.positions == W.distinct_positions (reveal pp).W.queries /\
               (reveal pp).W.leaves == leaf_seq vleaves (SZ.v lw) (SZ.v n) /\ (reveal pp).W.height == SZ.v h /\
               (reveal pp).W.carried == W.carried_at vb (SZ.v co) (prefix vpos (SZ.v n)) 0 (SZ.v h) /\
               Seq.length v3 == 256 /\ Seq.length v4 == 256 /\ Seq.length v5 == 256 /\ Seq.length v6 == 256 /\
               Seq.length v7 == 8192 /\ Seq.length v8 == 8192 /\ Seq.length v9 == 8192 /\ Seq.length v10 == 262144 /\
               Seq.length v11 == 64 /\ Seq.length v12 == 32 /\ Seq.length v13 == 512)
ensures exists* vl' vs' v3' v4' v5' v6' v7' v8' v9' v10' v11' v12' v13'.
  A.pts_to b #p vb ** A.pts_to idx #pi vi ** A.pts_to pos #ppos vpos ** A.pts_to leaves #pl vleaves **
  A.pts_to lv vl' ** A.pts_to sb vs' **
  A.pts_to lvl v3' ** A.pts_to ck v4' ** A.pts_to nk v5' ** A.pts_to pk v6' ** A.pts_to nh v7' ** A.pts_to ph v8' **
  A.pts_to sh v9' ** A.pts_to paths v10' ** A.pts_to pair v11' ** A.pts_to node v12' ** A.pts_to buf v13' **
  pure (Seq.length vl' == Seq.length vl /\ Seq.length vs' == Seq.length vs /\
        Seq.length v3' == 256 /\ Seq.length v4' == 256 /\ Seq.length v5' == 256 /\ Seq.length v6' == 256 /\
        Seq.length v7' == 8192 /\ Seq.length v8' == 8192 /\ Seq.length v9' == 8192 /\ Seq.length v10' == 262144 /\
        Seq.length v11' == 64 /\ Seq.length v12' == 32 /\ Seq.length v13' == 512 /\
        SZ.v io + SZ.v count <= Seq.length vi /\ SZ.v lo + SZ.v count * SZ.v lw <= Seq.length vl /\
        SZ.v so + SZ.v count * (32 * SZ.v h) <= Seq.length vs /\
        (forall (i: nat). i < SZ.v lo /\ i < Seq.length vl ==> Seq.index vl' i == Seq.index vl i) /\
        (forall (i: nat). i < SZ.v so /\ i < Seq.length vs ==> Seq.index vs' i == Seq.index vs i) /\
        M.phase_of vi (SZ.v io) vl' (SZ.v lo) (SZ.v lw) vs' (SZ.v so) (SZ.v h) (SZ.v count) == W.unprune_phase pp)
{
  hash_leaves leaves n lw pos nk nh buf node;
  with vk1 vh1. assert (A.pts_to nk vk1 ** A.pts_to nh vh1);
  let siblings : erased (Seq.seq (Seq.seq (nat & digest))) =
    hide (W.climb_levels (reveal pp).W.carried (W.zip (reveal pp).W.positions (W.map W.leaf_digest (reveal pp).W.leaves)));
  assert (pure (nodes_of vk1 vh1 (SZ.v n) == W.zip (reveal pp).W.positions (W.map W.leaf_digest (reveal pp).W.leaves)));
  FStar.Math.Lemmas.small_mod (SZ.v h) (pow2 32);
  let h32 = SZ.sizet_to_uint32 h;
  assert (pure (U32.v h32 == SZ.v h));
  climb_all pos n h32 b co lvl ck nk pk nh ph sh paths pair node;
  with vp2. assert (A.pts_to paths vp2);
  assert (pure (paths_ok vp2 (reveal pp).W.positions siblings (SZ.v h)));
  write_queries idx io count pos n leaves lw paths h lv lo sb so pp siblings;
  ()
}
#pop-options

#push-options "--z3rlimit 400"
/// One phase from `b[off]`: its queries into `idx[io]`, its openings' leaves into `lv[lo]` and siblings into
/// `sb[so]`, through the scratch arrays.
fn read_phase_core (b: A.array U8.t) (len off: SZ.t) (idx: A.array U64.t) (io: SZ.t) (lv: A.array U64.t) (lo: SZ.t)
                   (sb: A.array U8.t) (so: SZ.t)
                   (pos leaves lvl ck nk pk: A.array U64.t) (nh ph sh paths pair node buf: A.array U8.t)
                   (#p: perm) (#vb: erased W.bytes) (#vi #vl: erased (Seq.seq U64.t)) (#vs: erased (Seq.seq U8.t))
                   (#v1 #v2 #v3 #v4 #v5 #v6: erased (Seq.seq U64.t))
                   (#v7 #v8 #v9 #v10 #v11 #v12 #v13: erased (Seq.seq U8.t))
requires A.pts_to b #p vb ** A.pts_to idx vi ** A.pts_to lv vl ** A.pts_to sb vs **
         A.pts_to pos v1 ** A.pts_to leaves v2 ** A.pts_to lvl v3 ** A.pts_to ck v4 ** A.pts_to nk v5 **
         A.pts_to pk v6 ** A.pts_to nh v7 ** A.pts_to ph v8 ** A.pts_to sh v9 ** A.pts_to paths v10 **
         A.pts_to pair v11 ** A.pts_to node v12 ** A.pts_to buf v13 **
         pure (SZ.v len == Seq.length vb /\ SZ.v off <= SZ.v len /\ SZ.v io + 256 <= Seq.length vi /\
               SZ.v lo + 16384 <= Seq.length vl /\ SZ.v so + 262144 <= Seq.length vs /\
               scratch_lens v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13)
returns r: phase_res
ensures exists* vi' vl' vs' v1' v2' v3' v4' v5' v6' v7' v8' v9' v10' v11' v12' v13'.
  A.pts_to b #p vb ** A.pts_to idx vi' ** A.pts_to lv vl' ** A.pts_to sb vs' **
  A.pts_to pos v1' ** A.pts_to leaves v2' ** A.pts_to lvl v3' ** A.pts_to ck v4' ** A.pts_to nk v5' **
  A.pts_to pk v6' ** A.pts_to nh v7' ** A.pts_to ph v8' ** A.pts_to sh v9' ** A.pts_to paths v10' **
  A.pts_to pair v11' ** A.pts_to node v12' ** A.pts_to buf v13' **
  pure (Seq.length vi' == Seq.length vi /\ Seq.length vl' == Seq.length vl /\ Seq.length vs' == Seq.length vs /\
        scratch_lens v1' v2' v3' v4' v5' v6' v7' v8' v9' v10' v11' v12' v13' /\
        (forall (i: nat). i < SZ.v io /\ i < Seq.length vi ==> Seq.index vi' i == Seq.index vi i) /\
        (forall (i: nat). i < SZ.v lo /\ i < Seq.length vl ==> Seq.index vl' i == Seq.index vl i) /\
        (forall (i: nat). i < SZ.v so /\ i < Seq.length vs ==> Seq.index vs' i == Seq.index vs i) /\
        phase_post vb (SZ.v off) r vi' vl' vs' (SZ.v io) (SZ.v lo) (SZ.v so))
{
  let hd = phase_head b len off idx io pos;
  if (not hd.hok) {
    phase_fail
  } else {
    with vi1. assert (A.pts_to idx vi1);
    with vpos1. assert (A.pts_to pos vpos1);
    let count = hd.hcount;
    let n = hd.hn;
    let h = hd.hh;
    let lw = hd.hlw;
    let rw = hd.hrw;
    let ro = SZ.add (SZ.add off 4sz) (SZ.add (SZ.mul 4sz count) 12sz);
    let queries : erased (Seq.seq nat) = hide (W.u32s_at vb (SZ.v off + 4) (SZ.v count));
    phase_c_head vb (SZ.v off) (SZ.v count);
    let rr = phase_rows_impl b len ro rw lw h n pos leaves lvl ck queries;
    if (not rr.rok) {
      phase_fail
    } else {
      with vleaves. assert (A.pts_to leaves vleaves);
      let co = rr.rco;
      let ps : erased (Seq.seq nat) = hide (prefix vpos1 (SZ.v n));
      let pp : erased W.pruned_phase =
        hide (W.Mkpruned_phase queries (SZ.v h) (SZ.v lw) ps
                (W.map (W.pad_to (SZ.v lw)) (W.rows_at vb (SZ.v ro) (SZ.v rw) (SZ.v n)))
                (W.carried_at vb (SZ.v co) ps 0 (SZ.v h)));
      assert (pure (W.phase_c vb (SZ.v off) == Some (reveal pp, SZ.v rr.rnext)));
      mul_le (SZ.v count) (SZ.v lw) 256 64;
      mul_le (SZ.v count) (32 * SZ.v h) 256 1024;
      phase_out b co idx io count pos n leaves lw h lv lo sb so lvl ck nk pk nh ph sh paths pair node buf pp;
      Mkphase_res true rr.rnext count h lw
    }
  }
}
#pop-options

/// {2 The stream}

type sres = { sok: bool; slen: SZ.t }

inline_for_extraction
let sres_fail : sres = { sok = false; slen = 0sz }

let stream_ok (vb: W.bytes) (cap: nat) : bool =
  4 <= Seq.length vb && 4 + 8 * (2 * W.u32_at vb 0) <= Seq.length vb && W.u32_at vb 0 <= cap

/// Element `i` of the stream: words `4 + 16 i` and `4 + 16 i + 8`.
let elem_ok (vb: W.bytes) (v: Seq.seq e) (i: nat) : prop =
  4 + 16 * i + 16 <= Seq.length vb /\ i < Seq.length v /\
  Seq.index v i == { c0 = W.word_at vb (4 + 16 * i); c1 = W.word_at vb (4 + 16 * i + 8) }

#push-options "--z3rlimit 200"
/// The stream's length and elements into `stream[0, slen)`, refused past `cap` or the bytes.
fn read_stream (b: A.array U8.t) (len cap: SZ.t) (stream: A.array e)
               (#p: perm) (#vb: erased W.bytes) (#vst: erased (Seq.seq e))
requires A.pts_to b #p vb ** A.pts_to stream vst **
         pure (SZ.v len == Seq.length vb /\ SZ.v len < pow2 64 /\ Seq.length vst == SZ.v cap)
returns r: sres
ensures exists* vst'. A.pts_to b #p vb ** A.pts_to stream vst' **
  pure (Seq.length vst' == Seq.length vst /\ SZ.v len == Seq.length vb /\ Seq.length vst == SZ.v cap /\
        r.sok == stream_ok vb (SZ.v cap) /\
        (r.sok ==> 4 <= Seq.length vb /\ SZ.v r.slen == W.u32_at vb 0 /\ SZ.v r.slen <= SZ.v cap /\
                   4 + 8 * (2 * SZ.v r.slen) <= Seq.length vb /\
                   Seq.slice vst' 0 (SZ.v r.slen) == W.stream_of (W.words_at vb 4 (2 * SZ.v r.slen)) (SZ.v r.slen)))
{
  array_fits b;
  array_fits stream;
  if (SZ.lt len 4sz) {
    sres_fail
  } else {
    let l64 = load_u32 b 0sz;
    let avail = SZ.div (SZ.sub len 4sz) 16sz;
    FStar.Math.Lemmas.small_mod (SZ.v avail) (pow2 64);
    div_lt (SZ.v len - 4) 16 (U64.v l64);
    if (U64.lt (SZ.sizet_to_uint64 avail) l64) {
      sres_fail
    } else {
      SZ.fits_lte (U64.v l64) (SZ.v len);
      let l = SZ.uint64_to_sizet l64;
      if (SZ.gt l cap) {
        sres_fail
      } else {
        let mut i = 0sz;
        while (let vi = !i; SZ.lt vi l)
        invariant exists* (vi: SZ.t) (v: Seq.seq e).
          R.pts_to i vi ** A.pts_to b #p vb ** A.pts_to stream v **
          pure (SZ.v vi <= SZ.v l /\ Seq.length v == Seq.length vst /\ 4 + 16 * SZ.v l <= Seq.length vb /\
                SZ.fits (Seq.length vb) /\
                (forall (i': nat). i' < SZ.v vi ==> elem_ok vb v i'))
        decreases (SZ.v l - SZ.v (!i))
        {
          let vi = !i;
          let at = SZ.add 4sz (SZ.mul 16sz vi);
          let w0 = load_word b at;
          let w1 = load_word b (SZ.add at 8sz);
          A.(stream.(vi) <- Mke w0 w1);
          i := SZ.add vi 1sz;
        };
        with v. assert (A.pts_to stream v);
        let words : erased (Seq.seq U64.t) = hide (W.words_at vb 4 (2 * SZ.v l));
        assert (pure (forall (i': nat). i' < SZ.v l ==> elem_ok vb v i'));
        assert (pure (forall (i': nat). i' < SZ.v l ==>
                        W.get_d words (2 * i') 0uL == W.word_at vb (4 + 16 * i') /\
                        W.get_d words (2 * i' + 1) 0uL == W.word_at vb (4 + 16 * i' + 8)));
        assert (pure (Seq.equal (Seq.slice v 0 (SZ.v l)) (W.stream_of words (SZ.v l))));
        Mksres true l
      }
    }
  }
}
#pop-options

/// {2 Phases}

/// The scratch a phase needs: the positions, the leaves, two key lists, two node lists, their digests, each
/// node's sibling, the distinct positions' siblings level by level, and the hashing buffers.
let scratch (pos leaves lvl ck nk pk: A.array U64.t) (nh ph sh paths pair node buf: A.array U8.t) : slprop =
  exists* (v1 v2 v3 v4 v5 v6: Seq.seq U64.t) (v7 v8 v9 v10 v11 v12 v13: Seq.seq U8.t).
    A.pts_to pos v1 ** A.pts_to leaves v2 ** A.pts_to lvl v3 ** A.pts_to ck v4 ** A.pts_to nk v5 **
    A.pts_to pk v6 ** A.pts_to nh v7 ** A.pts_to ph v8 ** A.pts_to sh v9 ** A.pts_to paths v10 **
    A.pts_to pair v11 ** A.pts_to node v12 ** A.pts_to buf v13 **
    pure (scratch_lens v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13)

fn read_phase_impl (b: A.array U8.t) (len off: SZ.t) (idx: A.array U64.t) (io: SZ.t) (lv: A.array U64.t) (lo: SZ.t)
                   (sb: A.array U8.t) (so: SZ.t)
                   (pos leaves lvl ck nk pk: A.array U64.t) (nh ph sh paths pair node buf: A.array U8.t)
                   (#p: perm) (#vb: erased W.bytes) (#vi #vl: erased (Seq.seq U64.t)) (#vs: erased (Seq.seq U8.t))
requires A.pts_to b #p vb ** A.pts_to idx vi ** A.pts_to lv vl ** A.pts_to sb vs **
         scratch pos leaves lvl ck nk pk nh ph sh paths pair node buf **
         pure (SZ.v len == Seq.length vb /\ SZ.v off <= SZ.v len /\ SZ.v io + 256 <= Seq.length vi /\
               SZ.v lo + 16384 <= Seq.length vl /\ SZ.v so + 262144 <= Seq.length vs)
returns r: phase_res
ensures exists* vi' vl' vs'. A.pts_to b #p vb ** A.pts_to idx vi' ** A.pts_to lv vl' ** A.pts_to sb vs' **
  scratch pos leaves lvl ck nk pk nh ph sh paths pair node buf **
  pure (Seq.length vi' == Seq.length vi /\ Seq.length vl' == Seq.length vl /\ Seq.length vs' == Seq.length vs /\
        (forall (i: nat). i < SZ.v io /\ i < Seq.length vi ==> Seq.index vi' i == Seq.index vi i) /\
        (forall (i: nat). i < SZ.v lo /\ i < Seq.length vl ==> Seq.index vl' i == Seq.index vl i) /\
        (forall (i: nat). i < SZ.v so /\ i < Seq.length vs ==> Seq.index vs' i == Seq.index vs i) /\
        phase_post vb (SZ.v off) r vi' vl' vs' (SZ.v io) (SZ.v lo) (SZ.v so))
{
  unfold (scratch pos leaves lvl ck nk pk nh ph sh paths pair node buf);
  let r = read_phase_core b len off idx io lv lo sb so pos leaves lvl ck nk pk nh ph sh paths pair node buf;
  fold (scratch pos leaves lvl ck nk pk nh ph sh paths pair node buf);
  r
}

#push-options "--z3rlimit 120"
/// Phase `p`'s six words.
fn store_phase (pm: A.array U32.t) (p count h w io lo so: SZ.t) (#vpm: erased (Seq.seq U32.t))
requires A.pts_to pm vpm **
         pure (6 * SZ.v p + 6 <= Seq.length vpm /\ SZ.v count < pow2 32 /\ SZ.v h < pow2 32 /\ SZ.v w < pow2 32 /\
               SZ.v io < pow2 32 /\ SZ.v lo < pow2 32 /\ SZ.v so < pow2 32)
ensures exists* vpm'. A.pts_to pm vpm' **
  pure (Seq.length vpm' == Seq.length vpm /\ 6 * SZ.v p + 6 <= Seq.length vpm /\
        (forall (i: nat). i < 6 * SZ.v p /\ i < Seq.length vpm ==> Seq.index vpm' i == Seq.index vpm i) /\
        U32.v (Seq.index vpm' (6 * SZ.v p)) == SZ.v count /\ U32.v (Seq.index vpm' (6 * SZ.v p + 1)) == SZ.v h /\
        U32.v (Seq.index vpm' (6 * SZ.v p + 2)) == SZ.v w /\ U32.v (Seq.index vpm' (6 * SZ.v p + 3)) == SZ.v io /\
        U32.v (Seq.index vpm' (6 * SZ.v p + 4)) == SZ.v lo /\ U32.v (Seq.index vpm' (6 * SZ.v p + 5)) == SZ.v so)
{
  array_fits pm;
  FStar.Math.Lemmas.small_mod (SZ.v count) (pow2 32);
  FStar.Math.Lemmas.small_mod (SZ.v h) (pow2 32);
  FStar.Math.Lemmas.small_mod (SZ.v w) (pow2 32);
  FStar.Math.Lemmas.small_mod (SZ.v io) (pow2 32);
  FStar.Math.Lemmas.small_mod (SZ.v lo) (pow2 32);
  FStar.Math.Lemmas.small_mod (SZ.v so) (pow2 32);
  let m = SZ.mul 6sz p;
  A.(pm.(m) <- SZ.sizet_to_uint32 count);
  A.(pm.(SZ.add m 1sz) <- SZ.sizet_to_uint32 h);
  A.(pm.(SZ.add m 2sz) <- SZ.sizet_to_uint32 w);
  A.(pm.(SZ.add m 3sz) <- SZ.sizet_to_uint32 io);
  A.(pm.(SZ.add m 4sz) <- SZ.sizet_to_uint32 lo);
  A.(pm.(SZ.add m 5sz) <- SZ.sizet_to_uint32 so);
  ()
}
#pop-options

/// {2 The proof}

#push-options "--fuel 0 --ifuel 1"

/// What `decode` gives: success exactly when `from_bytes` succeeds with a stream of at most `cap` elements, and
/// then the stream in `stream[0, slen)` and the openings as `nph` flat phases.
let decode_post (vb: W.bytes) (cap: nat) (ok: bool) (vst: Seq.seq e) (slen: nat)
                (vpm: Seq.seq U32.t) (vi vl: Seq.seq U64.t) (vs: Seq.seq U8.t) (nph: nat) : prop =
  ok == (Some? (W.from_bytes vb) && Seq.length (Some?.v (W.from_bytes vb)).stream <= cap) /\
  (ok ==>
    (let pf = Some?.v (W.from_bytes vb) in
     slen == Seq.length pf.stream /\ slen <= Seq.length vst /\ Seq.slice vst 0 slen == pf.stream /\
     nph <= W.max_phases /\ O.flat_ok vpm vi vl vs nph /\ O.openings_from vpm vi vl vs nph 0 == pf.openings))

let decode_fail_stream (vb: W.bytes) (cap: nat)
  : Lemma (requires not (stream_ok vb cap))
          (ensures not (Some? (W.from_bytes vb) && Seq.length (Some?.v (W.from_bytes vb)).stream <= cap))
  = W.read_proof_c vb

/// The phases read so far, and those still to read from `off`.
let phases_inv (vb: W.bytes) (start pcount: nat) (going: bool) (acc: Seq.seq W.pruned_phase) (p off: nat)
               (vpm: Seq.seq U32.t) (vi vl: Seq.seq U64.t) (vs: Seq.seq U8.t) (io lo so: nat) : prop =
  start <= Seq.length vb /\ off <= Seq.length vb /\ p <= pcount /\
  (going ==>
     Seq.length acc == p /\ flat_prefix vpm vi vl vs p io lo so /\
     O.openings_from vpm vi vl vs p 0 == W.map W.unprune_phase acc /\
     W.read_phases pcount (W.rest_at vb start) ==
     W.prepend acc (W.read_phases (pcount - p) (W.rest_at vb off))) /\
  (not going ==> W.read_phases pcount (W.rest_at vb start) == None)

let phases_start (vb: W.bytes) (start pcount: nat) (vpm: Seq.seq U32.t) (vi vl: Seq.seq U64.t) (vs: Seq.seq U8.t)
  : Lemma (requires start <= Seq.length vb)
          (ensures phases_inv vb start pcount true Seq.empty 0 start vpm vi vl vs 0 0 0)
  = W.prepend_empty (W.read_phases pcount (W.rest_at vb start));
    assert (Seq.equal (O.openings_from vpm vi vl vs 0 0) (W.map W.unprune_phase Seq.empty))

#push-options "--z3rlimit 200"
let phases_fail (vb: W.bytes) (start pcount: nat) (acc: Seq.seq W.pruned_phase) (p off: nat)
                (vpm: Seq.seq U32.t) (vi vl: Seq.seq U64.t) (vs: Seq.seq U8.t) (io lo so: nat)
  : Lemma (requires phases_inv vb start pcount true acc p off vpm vi vl vs io lo so /\ p < pcount /\
                    W.phase_c vb off == None)
          (ensures phases_inv vb start pcount false acc p off vpm vi vl vs io lo so)
  = W.read_phase_c vb off;
    W.read_phases_step acc (pcount - p) (W.rest_at vb off)

let phases_step (vb: W.bytes) (start pcount: nat) (acc: Seq.seq W.pruned_phase) (p off: nat)
                (vpm vpm': Seq.seq U32.t) (vi vi' vl vl': Seq.seq U64.t) (vs vs': Seq.seq U8.t) (io lo so: nat)
                (r: phase_res) (ph: W.pruned_phase) (np nio nlo nso: nat)
  : Lemma (requires phases_inv vb start pcount true acc p off vpm vi vl vs io lo so /\ p < pcount /\
                    Some? (W.phase_c vb off) /\ ph == fst (Some?.v (W.phase_c vb off)) /\ np == p + 1 /\
                    nio == io + SZ.v r.pcount /\ nlo == lo + SZ.v r.pcount * SZ.v r.pwidth /\
                    nso == so + SZ.v r.pcount * (32 * SZ.v r.pheight) /\
                    r.pok /\ phase_post vb off r vi' vl' vs' io lo so /\
                    Seq.length vpm' == Seq.length vpm /\ Seq.length vi' == Seq.length vi /\
                    Seq.length vl' == Seq.length vl /\ Seq.length vs' == Seq.length vs /\
                    6 * p + 6 <= Seq.length vpm /\
                    (forall (i: nat). i < 6 * p /\ i < Seq.length vpm ==> Seq.index vpm' i == Seq.index vpm i) /\
                    (forall (i: nat). i < io /\ i < Seq.length vi ==> Seq.index vi' i == Seq.index vi i) /\
                    (forall (i: nat). i < lo /\ i < Seq.length vl ==> Seq.index vl' i == Seq.index vl i) /\
                    (forall (i: nat). i < so /\ i < Seq.length vs ==> Seq.index vs' i == Seq.index vs i) /\
                    U32.v (Seq.index vpm' (6 * p)) == SZ.v r.pcount /\
                    U32.v (Seq.index vpm' (6 * p + 1)) == SZ.v r.pheight /\
                    U32.v (Seq.index vpm' (6 * p + 2)) == SZ.v r.pwidth /\
                    U32.v (Seq.index vpm' (6 * p + 3)) == io /\ U32.v (Seq.index vpm' (6 * p + 4)) == lo /\
                    U32.v (Seq.index vpm' (6 * p + 5)) == so /\
                    SZ.fits (Seq.length vi) /\ SZ.fits (Seq.length vl) /\ SZ.fits (Seq.length vs))
          (ensures phases_inv vb start pcount true (Seq.snoc acc ph) np (SZ.v r.pnext) vpm' vi' vl' vs' nio nlo nso)
  = let count = SZ.v r.pcount in
    let h = SZ.v r.pheight in
    let w = SZ.v r.pwidth in
    flat_frame vpm vpm' vi vi' vl vl' vs vs' p io lo so;
    SZ.fits_lte (io + count) (Seq.length vi);
    SZ.fits_lte (lo + count * w) (Seq.length vl);
    SZ.fits_lte (so + count * (32 * h)) (Seq.length vs);
    flat_snoc vpm' vi' vl' vs' p io lo so acc ph;
    let aux (q: nat) : Lemma (q < p ==> phase_end_ok vpm' q (io + count) (lo + count * w) (so + count * (32 * h))) =
      ()
    in
    FStar.Classical.forall_intro aux;
    W.read_phase_c vb off;
    W.read_phases_step acc (pcount - p) (W.rest_at vb off)
#pop-options

#push-options "--fuel 1"
let phases_done (vb: W.bytes) (start pcount: nat) (acc: Seq.seq W.pruned_phase) (off: nat)
                (vpm: Seq.seq U32.t) (vi vl: Seq.seq U64.t) (vs: Seq.seq U8.t) (io lo so: nat)
  : Lemma (requires phases_inv vb start pcount true acc pcount off vpm vi vl vs io lo so)
          (ensures W.read_phases pcount (W.rest_at vb start) == Some (acc, W.rest_at vb off))
  = Seq.append_empty_r acc
#pop-options

#push-options "--z3rlimit 200"
let decode_done (vb: W.bytes) (cap: nat) (sl start pcount: nat) (acc: Seq.seq W.pruned_phase) (off: nat)
                (vst: Seq.seq e) (vpm: Seq.seq U32.t) (vi vl: Seq.seq U64.t) (vs: Seq.seq U8.t) (io lo so: nat)
  : Lemma (requires stream_ok vb cap /\ sl == W.u32_at vb 0 /\ sl <= Seq.length vst /\
                    Seq.slice vst 0 sl == W.stream_of (W.words_at vb 4 (2 * sl)) sl /\
                    start == 4 + 8 * (2 * sl) + 4 /\ start <= Seq.length vb /\
                    pcount == W.u32_at vb (4 + 8 * (2 * sl)) /\ pcount <= W.max_phases /\
                    phases_inv vb start pcount true acc pcount off vpm vi vl vs io lo so)
          (ensures decode_post vb cap (off = Seq.length vb) vst sl vpm vi vl vs pcount)
  = W.read_proof_c vb;
    phases_done vb start pcount acc off vpm vi vl vs io lo so

let decode_fail_phases (vb: W.bytes) (cap: nat) (sl start pcount: nat)
  : Lemma (requires stream_ok vb cap /\ sl == W.u32_at vb 0 /\ start == 4 + 8 * (2 * sl) + 4 /\
                    start <= Seq.length vb /\ pcount == W.u32_at vb (4 + 8 * (2 * sl)) /\ pcount <= W.max_phases /\
                    W.read_phases pcount (W.rest_at vb start) == None)
          (ensures W.from_bytes vb == None)
  = W.read_proof_c vb

let decode_fail_count (vb: W.bytes) (cap: nat) (sl: nat)
  : Lemma (requires stream_ok vb cap /\ sl == W.u32_at vb 0 /\
                    (4 + 8 * (2 * sl) + 4 > Seq.length vb \/ W.u32_at vb (4 + 8 * (2 * sl)) > W.max_phases))
          (ensures W.from_bytes vb == None)
  = W.read_proof_c vb
#pop-options

#pop-options

/// Where the next phase starts, the ends of the data so far, and the phase count.
type step_res = { snext: SZ.t; sio: SZ.t; slo: SZ.t; sso: SZ.t; sp: SZ.t }

#push-options "--z3rlimit 200"
/// Phase `vp`, just read into the flat arrays, recorded: its six words stored, the phases read one longer.
fn commit_phase (pm: A.array U32.t) (r: phase_res) (start pcount vp voff vio vlo vso: SZ.t)
                (vb: erased W.bytes) (acc: erased (Seq.seq W.pruned_phase))
                (vi vl vi2 vl2: erased (Seq.seq U64.t)) (vs vs2: erased (Seq.seq U8.t))
                (#vpm: erased (Seq.seq U32.t))
requires A.pts_to pm vpm **
         pure (phases_inv vb (SZ.v start) (SZ.v pcount) true acc (SZ.v vp) (SZ.v voff) vpm vi vl vs
                          (SZ.v vio) (SZ.v vlo) (SZ.v vso) /\
               SZ.v vp < SZ.v pcount /\ SZ.v pcount <= 8 /\
               r.pok /\ phase_post vb (SZ.v voff) r vi2 vl2 vs2 (SZ.v vio) (SZ.v vlo) (SZ.v vso) /\
               48 <= Seq.length vpm /\ 2048 <= Seq.length vi /\ 131072 <= Seq.length vl /\ 2097152 <= Seq.length vs /\
               Seq.length vi2 == Seq.length vi /\ Seq.length vl2 == Seq.length vl /\ Seq.length vs2 == Seq.length vs /\
               SZ.fits (Seq.length vi) /\ SZ.fits (Seq.length vl) /\ SZ.fits (Seq.length vs) /\
               SZ.v vio <= 256 * SZ.v vp /\ SZ.v vlo <= 16384 * SZ.v vp /\ SZ.v vso <= 262144 * SZ.v vp /\
               (forall (i: nat). i < SZ.v vio /\ i < Seq.length vi ==> Seq.index vi2 i == Seq.index vi i) /\
               (forall (i: nat). i < SZ.v vlo /\ i < Seq.length vl ==> Seq.index vl2 i == Seq.index vl i) /\
               (forall (i: nat). i < SZ.v vso /\ i < Seq.length vs ==> Seq.index vs2 i == Seq.index vs i))
returns s: step_res
ensures exists* vpm'. A.pts_to pm vpm' **
  pure (Seq.length vpm' == Seq.length vpm /\ SZ.v s.sp == SZ.v vp + 1 /\ s.snext == r.pnext /\
        SZ.v s.snext <= Seq.length vb /\
        SZ.v s.sio <= 256 * SZ.v s.sp /\ SZ.v s.slo <= 16384 * SZ.v s.sp /\ SZ.v s.sso <= 262144 * SZ.v s.sp /\
        Some? (W.phase_c vb (SZ.v voff)) /\
        phases_inv vb (SZ.v start) (SZ.v pcount) true (Seq.snoc acc (fst (Some?.v (W.phase_c vb (SZ.v voff)))))
                   (SZ.v s.sp) (SZ.v s.snext) vpm' vi2 vl2 vs2 (SZ.v s.sio) (SZ.v s.slo) (SZ.v s.sso))
{
  A.pts_to_len pm;
  assert_norm (pow2 32 == 4294967296);
  store_phase pm vp r.pcount r.pheight r.pwidth vio vlo vso;
  with vpm2. assert (A.pts_to pm vpm2);
  let ph : erased W.pruned_phase = hide (fst (Some?.v (W.phase_c vb (SZ.v voff))));
  mul_le (SZ.v r.pcount) (SZ.v r.pwidth) 256 64;
  mul_le (SZ.v r.pcount) (32 * SZ.v r.pheight) 256 1024;
  let nio = SZ.add vio r.pcount;
  let nlo = add_mul vlo r.pcount r.pwidth (Seq.length vl);
  let nso = add_mul32 vso r.pcount r.pheight (Seq.length vs);
  let np = SZ.add vp 1sz;
  phases_step vb (SZ.v start) (SZ.v pcount) acc (SZ.v vp) (SZ.v voff) vpm vpm2 vi vi2 vl vl2 vs vs2
              (SZ.v vio) (SZ.v vlo) (SZ.v vso) r ph (SZ.v np) (SZ.v nio) (SZ.v nlo) (SZ.v nso);
  Mkstep_res r.pnext nio nlo nso np
}
#pop-options

/// The phases' loop result: all read, where the bytes after them start, and the ends of their data.
type all_res = { aok: bool; aoff: SZ.t; aio: SZ.t; alo: SZ.t; aso: SZ.t }

#restart-solver
#push-options "--z3rlimit 400"
/// `pcount` phases from `b[start]`, one after another, into the flat arrays; `gacc` collects the spec's phases.
fn read_phases_impl (b: A.array U8.t) (len start pcount: SZ.t) (pm: A.array U32.t) (idx lv: A.array U64.t)
                    (sb: A.array U8.t)
                    (pos leaves lvl ck nk pk: A.array U64.t) (nh ph sh paths pair node buf: A.array U8.t)
                    (gacc: GR.ref (Seq.seq W.pruned_phase))
                    (#p: perm) (#vb: erased W.bytes) (#vpm: erased (Seq.seq U32.t))
                    (#vi #vl: erased (Seq.seq U64.t)) (#vs: erased (Seq.seq U8.t))
requires A.pts_to b #p vb ** A.pts_to pm vpm ** A.pts_to idx vi ** A.pts_to lv vl ** A.pts_to sb vs **
         scratch pos leaves lvl ck nk pk nh ph sh paths pair node buf ** GR.pts_to gacc Seq.empty **
         pure (SZ.v len == Seq.length vb /\ SZ.v start <= SZ.v len /\ SZ.v pcount <= 8 /\
               48 <= Seq.length vpm /\ 2048 <= Seq.length vi /\ 131072 <= Seq.length vl /\ 2097152 <= Seq.length vs /\
               SZ.fits (Seq.length vi) /\ SZ.fits (Seq.length vl) /\ SZ.fits (Seq.length vs))
returns r: all_res
ensures exists* vpm' vi' vl' vs' acc.
  A.pts_to b #p vb ** A.pts_to pm vpm' ** A.pts_to idx vi' ** A.pts_to lv vl' ** A.pts_to sb vs' **
  scratch pos leaves lvl ck nk pk nh ph sh paths pair node buf ** GR.pts_to gacc acc **
  pure (Seq.length vpm' == Seq.length vpm /\ Seq.length vi' == Seq.length vi /\ Seq.length vl' == Seq.length vl /\
        Seq.length vs' == Seq.length vs /\ SZ.v start <= Seq.length vb /\
        (r.aok ==> phases_inv vb (SZ.v start) (SZ.v pcount) true acc (SZ.v pcount) (SZ.v r.aoff) vpm' vi' vl' vs'
                              (SZ.v r.aio) (SZ.v r.alo) (SZ.v r.aso)) /\
        (not r.aok ==> W.read_phases (SZ.v pcount) (W.rest_at vb (SZ.v start)) == None))
{
  phases_start vb (SZ.v start) (SZ.v pcount) vpm vi vl vs;
        let mut cur = 0sz;
        let mut off = start;
        let mut io = 0sz;
        let mut lo = 0sz;
        let mut so = 0sz;
        let mut going = true;
        while (let g = !going; let vp = !cur; g && SZ.lt vp pcount)
        invariant exists* (vp voff vio vlo vso: SZ.t) (g: bool) (acc: Seq.seq W.pruned_phase)
                          (vpm1: Seq.seq U32.t) (vi1 vl1: Seq.seq U64.t) (vs1: Seq.seq U8.t).
          R.pts_to cur vp ** R.pts_to off voff ** R.pts_to io vio ** R.pts_to lo vlo ** R.pts_to so vso **
          R.pts_to going g ** GR.pts_to gacc acc **
          A.pts_to b #p vb ** A.pts_to pm vpm1 ** A.pts_to idx vi1 ** A.pts_to lv vl1 **
          A.pts_to sb vs1 ** scratch pos leaves lvl ck nk pk nh ph sh paths pair node buf **
          pure (SZ.v pcount <= 8 /\ SZ.v voff <= SZ.v len /\
                SZ.v vio <= 256 * SZ.v vp /\ SZ.v vlo <= 16384 * SZ.v vp /\ SZ.v vso <= 262144 * SZ.v vp /\
                Seq.length vpm1 == Seq.length vpm /\ Seq.length vi1 == Seq.length vi /\
                Seq.length vl1 == Seq.length vl /\ Seq.length vs1 == Seq.length vs /\
                (g ==> SZ.v vp <= SZ.v pcount) /\
                phases_inv vb (SZ.v start) (SZ.v pcount) g acc (SZ.v vp) (SZ.v voff) vpm1 vi1 vl1 vs1
                           (SZ.v vio) (SZ.v vlo) (SZ.v vso))
        decreases (SZ.v pcount - SZ.v (!cur) + (if !going then 1 else 0))
        {
          let vp = !cur;
          let gv = !going;
          assert (pure (gv == true));
          let voff = !off;
          let vio = !io;
          let vlo = !lo;
          let vso = !so;
          with acc. assert (GR.pts_to gacc acc);
          with vpm1 vi1 vl1 vs1. assert (A.pts_to pm vpm1 ** A.pts_to idx vi1 ** A.pts_to lv vl1 ** A.pts_to sb vs1);
          let r = read_phase_impl b len voff idx vio lv vlo sb vso pos leaves lvl ck nk pk nh ph sh paths pair node buf;
          if (not r.pok) {
            phases_fail vb (SZ.v start) (SZ.v pcount) acc (SZ.v vp) (SZ.v voff) vpm1 vi1 vl1 vs1
                        (SZ.v vio) (SZ.v vlo) (SZ.v vso);
            going := false;
          } else {
            with vi2 vl2 vs2. assert (A.pts_to idx vi2 ** A.pts_to lv vl2 ** A.pts_to sb vs2);
            let st = commit_phase pm r start pcount vp voff vio vlo vso vb acc vi1 vl1 vi2 vl2 vs1 vs2;
            GR.(gacc := Seq.snoc acc (fst (Some?.v (W.phase_c vb (SZ.v voff)))));
            off := st.snext;
            io := st.sio;
            lo := st.slo;
            so := st.sso;
            cur := st.sp;
          }
        };
  let g = !going;
  let voff = !off;
  let vio = !io;
  let vlo = !lo;
  let vso = !so;
  Mkall_res g voff vio vlo vso
}
#pop-options

#push-options "--z3rlimit 400"
/// The proof `b[0, len)` encodes, into the caller's arrays: the stream into `stream[0, slen)`, each phase's six
/// words into `pm`, the queries into `idx`, the openings' leaves into `lv` and siblings into `sb`, as
/// `LeanVm.Openings` reads them (and as the Low* `decode` lays them out). Accepts exactly when
/// `Proof.fromBytes` does and the stream has at most `cap` elements; a `cap` of `len / 16` refuses nothing.
fn decode (len: SZ.t) (b: A.array U8.t) (cap: SZ.t) (stream: A.array e) (pm: A.array U32.t)
          (idx lv: A.array U64.t) (sb: A.array U8.t) (slen nph: R.ref SZ.t)
          (pos leaves lvl ck nk pk: A.array U64.t) (nh ph sh paths pair node buf: A.array U8.t)
          (#p: perm) (#vb: erased W.bytes) (#vst: erased (Seq.seq e)) (#vpm: erased (Seq.seq U32.t))
          (#vi #vl: erased (Seq.seq U64.t)) (#vs: erased (Seq.seq U8.t)) (#vslen #vnph: erased SZ.t)
          (#v1 #v2 #v3 #v4 #v5 #v6: erased (Seq.seq U64.t))
          (#v7 #v8 #v9 #v10 #v11 #v12 #v13: erased (Seq.seq U8.t))
requires A.pts_to b #p vb ** A.pts_to stream vst ** A.pts_to pm vpm ** A.pts_to idx vi ** A.pts_to lv vl **
         A.pts_to sb vs ** R.pts_to slen vslen ** R.pts_to nph vnph **
         A.pts_to pos v1 ** A.pts_to leaves v2 ** A.pts_to lvl v3 ** A.pts_to ck v4 ** A.pts_to nk v5 **
         A.pts_to pk v6 ** A.pts_to nh v7 ** A.pts_to ph v8 ** A.pts_to sh v9 ** A.pts_to paths v10 **
         A.pts_to pair v11 ** A.pts_to node v12 ** A.pts_to buf v13 **
         pure (SZ.v len == Seq.length vb /\ SZ.v len < pow2 64 /\ Seq.length vst == SZ.v cap /\
               48 <= Seq.length vpm /\ 2048 <= Seq.length vi /\ 131072 <= Seq.length vl /\ 2097152 <= Seq.length vs /\
               scratch_lens v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13)
returns ok: bool
ensures exists* vst' vpm' vi' vl' vs' vslen' vnph' v1' v2' v3' v4' v5' v6' v7' v8' v9' v10' v11' v12' v13'.
  A.pts_to b #p vb ** A.pts_to stream vst' ** A.pts_to pm vpm' ** A.pts_to idx vi' ** A.pts_to lv vl' **
  A.pts_to sb vs' ** R.pts_to slen vslen' ** R.pts_to nph vnph' **
  A.pts_to pos v1' ** A.pts_to leaves v2' ** A.pts_to lvl v3' ** A.pts_to ck v4' ** A.pts_to nk v5' **
  A.pts_to pk v6' ** A.pts_to nh v7' ** A.pts_to ph v8' ** A.pts_to sh v9' ** A.pts_to paths v10' **
  A.pts_to pair v11' ** A.pts_to node v12' ** A.pts_to buf v13' **
  pure (Seq.length vst' == Seq.length vst /\ Seq.length vpm' == Seq.length vpm /\ Seq.length vi' == Seq.length vi /\
        Seq.length vl' == Seq.length vl /\ Seq.length vs' == Seq.length vs /\
        scratch_lens v1' v2' v3' v4' v5' v6' v7' v8' v9' v10' v11' v12' v13' /\
        decode_post vb (SZ.v cap) ok vst' (SZ.v vslen') vpm' vi' vl' vs' (SZ.v vnph'))
{
  array_fits b;
  array_fits idx;
  array_fits lv;
  array_fits sb;
  let sr = read_stream b len cap stream;
  if (not sr.sok) {
    decode_fail_stream vb (SZ.v cap);
    false
  } else {
    let sl = sr.slen;
    let po = SZ.add 4sz (SZ.mul 16sz sl);
    if (SZ.lt (SZ.sub len po) 4sz) {
      decode_fail_count vb (SZ.v cap) (SZ.v sl);
      false
    } else {
      let pc64 = load_u32 b po;
      if (U64.gt pc64 8uL) {
        decode_fail_count vb (SZ.v cap) (SZ.v sl);
        false
      } else {
        let pcount = SZ.uint64_to_sizet pc64;
        let start = SZ.add po 4sz;
        with vst1. assert (A.pts_to stream vst1);
        let gacc = GR.alloc #(Seq.seq W.pruned_phase) Seq.empty;
        fold (scratch pos leaves lvl ck nk pk nh ph sh paths pair node buf);
        let ra = read_phases_impl b len start pcount pm idx lv sb pos leaves lvl ck nk pk nh ph sh paths pair node buf gacc;
        unfold (scratch pos leaves lvl ck nk pk nh ph sh paths pair node buf);
        with acc. assert (GR.pts_to gacc acc);
        GR.free gacc;
        if (not ra.aok) {
          decode_fail_phases vb (SZ.v cap) (SZ.v sl) (SZ.v start) (SZ.v pcount);
          false
        } else {
          let voff = ra.aoff;
          with vpm1 vi1 vl1 vs1. assert (A.pts_to pm vpm1 ** A.pts_to idx vi1 ** A.pts_to lv vl1 ** A.pts_to sb vs1);
          decode_done vb (SZ.v cap) (SZ.v sl) (SZ.v start) (SZ.v pcount) acc (SZ.v voff) vst1 vpm1 vi1 vl1 vs1
                      (SZ.v ra.aio) (SZ.v ra.alo) (SZ.v ra.aso);
          slen := sl;
          nph := pcount;
          (voff = len)
        }
      }
    }
  }
}
#pop-options

#pop-options
