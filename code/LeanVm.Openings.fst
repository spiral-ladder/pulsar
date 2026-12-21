module LeanVm.Openings

/// The commitment and query steps of the verifier language in memory, proved against `run` of `read_commitment`
/// and `query_openings` (`LeanVm.Spec.Program`).
///
/// Roots read so far sit in three arrays: root `i`'s 32 bytes at `rb[32 i]`, its tree's height `rh[i]` and width
/// `rw[i]`. `roots_rep` ties them to the interpreter's `roots`. The transcript's own invariant (`pstate_rep`) is
/// unchanged: it speaks of the sponge and the stream, and the steps that do not commit or query leave the roots and
/// the openings alone (`run_no_merkle`).

#lang-pulse

open Pulse.Lib.Pervasives
open LeanVm.Field
open LeanVm.Spec.Sponge
open LeanVm.Spec.Merkle
open LeanVm.Spec.Program
open LeanVm.Transcript
open LeanVm.Merkle

module A = Pulse.Lib.Array
module SZ = FStar.SizeT
module Seq = FStar.Seq
module U8 = FStar.UInt8
module U64 = FStar.UInt64
module S64 = Hacl.Secret.UInt64
module R = Pulse.Lib.Reference

#set-options "--smtencoding.nl_arith_repr wrapped --smtencoding.l_arith_repr native --smtencoding.elim_box true"

/// Root `i` is `rb[32 i, 32 i + 32)` with height `rh[i]` and width `rw[i]`, for the `n` roots read so far.
let roots_rep (vrb: Seq.seq U8.t) (vrh vrw: Seq.seq U64.t) (n: nat) (roots: Seq.seq (digest & nat & nat)) : prop =
  Seq.length roots == n /\ 32 * n <= Seq.length vrb /\ n <= Seq.length vrh /\ n <= Seq.length vrw /\
  (forall (i: nat). i < n ==>
     Seq.index roots i == ((Seq.slice vrb (32 * i) (32 * i + 32) <: digest), U64.v (Seq.index vrh i),
                           U64.v (Seq.index vrw i)))

/// The four words of two scalars, as a sequence.
let halves_words (x0 x1: e) : Seq.seq U64.t = Seq.seq_of_list [x0.c0; x0.c1; x1.c0; x1.c1]

let halves_words_index (x0 x1: e) (vw: Seq.seq U64.t)
  : Lemma (requires Seq.length vw == 4 /\ Seq.index vw 0 == x0.c0 /\ Seq.index vw 1 == x0.c1 /\
                    Seq.index vw 2 == x1.c0 /\ Seq.index vw 3 == x1.c1)
          (ensures vw == halves_words x0 x1)
  = assert_norm (Seq.length (halves_words x0 x1) == 4);
    assert_norm (Seq.index (halves_words x0 x1) 0 == x0.c0);
    assert_norm (Seq.index (halves_words x0 x1) 1 == x0.c1);
    assert_norm (Seq.index (halves_words x0 x1) 2 == x1.c0);
    assert_norm (Seq.index (halves_words x0 x1) 3 == x1.c1);
    assert (Seq.equal vw (halves_words x0 x1))

/// After a root is appended at index `n`.
let roots_snoc (vrb0 vrb1: Seq.seq U8.t) (vrh0 vrh1 vrw0 vrw1: Seq.seq U64.t) (n: nat)
               (roots: Seq.seq (digest & nat & nat)) (d: digest) (h w: U64.t)
  : Lemma (requires roots_rep vrb0 vrh0 vrw0 n roots /\ 32 * n + 32 <= Seq.length vrb1 /\
                    Seq.length vrb1 == Seq.length vrb0 /\ n < Seq.length vrh1 /\ n < Seq.length vrw1 /\
                    Seq.slice vrb1 0 (32 * n) == Seq.slice vrb0 0 (32 * n) /\
                    Seq.slice vrb1 (32 * n) (32 * n + 32) == d /\
                    Seq.slice vrh1 0 n == Seq.slice vrh0 0 n /\ Seq.index vrh1 n == h /\
                    Seq.slice vrw1 0 n == Seq.slice vrw0 0 n /\ Seq.index vrw1 n == w)
          (ensures roots_rep vrb1 vrh1 vrw1 (n + 1) (Seq.snoc roots (d, U64.v h, U64.v w)))
  = let rs = Seq.snoc roots (d, U64.v h, U64.v w) in
    assert (Seq.length rs == n + 1);
    let aux (i: nat) : Lemma (requires i < n + 1 /\ i < Seq.length rs /\ i < Seq.length vrh1 /\ i < Seq.length vrw1 /\
                                        32 * i + 32 <= Seq.length vrb1)
                             (ensures Seq.index rs i ==
                                      ((Seq.slice vrb1 (32 * i) (32 * i + 32) <: digest),
                                       U64.v (Seq.index vrh1 i), U64.v (Seq.index vrw1 i))) =
      if i < n then begin
        assert (Seq.index (Seq.slice vrh1 0 n) i == Seq.index vrh1 i);
        assert (Seq.index (Seq.slice vrw1 0 n) i == Seq.index vrw1 i);
        assert (Seq.equal (Seq.slice vrb1 (32 * i) (32 * i + 32))
                          (Seq.slice (Seq.slice vrb1 0 (32 * n)) (32 * i) (32 * i + 32)));
        assert (Seq.equal (Seq.slice vrb0 (32 * i) (32 * i + 32))
                          (Seq.slice (Seq.slice vrb0 0 (32 * n)) (32 * i) (32 * i + 32)))
      end
    in
    let all (i: nat) : Lemma (i < n + 1 ==> Seq.index rs i ==
                                    ((Seq.slice vrb1 (32 * i) (32 * i + 32) <: digest),
                                     U64.v (Seq.index vrh1 i), U64.v (Seq.index vrw1 i))) =
      if i < n + 1 then aux i
    in
    FStar.Classical.forall_intro all

#push-options "--z3rlimit 200"
/// `readCommitment height width`: read two scalars, absorb them, record the root they encode.
fn commit (st: A.array S64.t) (meta: A.array U64.t) (stream: A.array e) (slen: SZ.t) (off: R.ref SZ.t)
          (rb: A.array U8.t) (rh rw: A.array U64.t) (nr: R.ref SZ.t)
          (pair: A.array e) (words: A.array U64.t) (dbuf: A.array U8.t)
          (height width: U64.t)
          (#vst: erased (Seq.seq S64.t)) (#vmeta: erased (Seq.seq U64.t))
          (#ps: perm) (#vs: erased (Seq.seq e)) (#voff: erased SZ.t)
          (#vrb: erased (Seq.seq U8.t)) (#vrh: erased (Seq.seq U64.t)) (#vrw: erased (Seq.seq U64.t)) (#vnr: erased SZ.t)
          (#vpair: erased (Seq.seq e)) (#vwords: erased (Seq.seq U64.t)) (#vd: erased (Seq.seq U8.t))
          (#s: erased pstate)
requires A.pts_to st vst ** A.pts_to meta vmeta ** A.pts_to stream #ps vs ** R.pts_to off voff **
         A.pts_to rb vrb ** A.pts_to rh vrh ** A.pts_to rw vrw ** R.pts_to nr vnr **
         A.pts_to pair vpair ** A.pts_to words vwords ** A.pts_to dbuf vd **
         pure (pstate_rep vst vmeta vs (SZ.v voff) s /\ SZ.v slen == Seq.length vs /\
               roots_rep vrb vrh vrw (SZ.v vnr) s.roots /\
               32 * SZ.v vnr + 32 <= Seq.length vrb /\ SZ.v vnr < Seq.length vrh /\ SZ.v vnr < Seq.length vrw /\
               SZ.fits (32 * SZ.v vnr + 32) /\
               Seq.length vpair == 2 /\ Seq.length vwords == 4 /\ Seq.length vd == 32)
returns ok: bool
ensures exists* vst' vmeta' voff' vrb' vrh' vrw' vnr' vpair' vwords' vd'.
  A.pts_to st vst' ** A.pts_to meta vmeta' ** A.pts_to stream #ps vs ** R.pts_to off voff' **
  A.pts_to rb vrb' ** A.pts_to rh vrh' ** A.pts_to rw vrw' ** R.pts_to nr vnr' **
  A.pts_to pair vpair' ** A.pts_to words vwords' ** A.pts_to dbuf vd' **
  pure (Seq.length vpair' == 2 /\ Seq.length vwords' == 4 /\ Seq.length vd' == 32 /\
        Seq.length vrb' == Seq.length vrb /\ Seq.length vrh' == Seq.length vrh /\ Seq.length vrw' == Seq.length vrw /\
        ran (read_commitment (U64.v height) (U64.v width)) s ok vst' vmeta' vs (SZ.v voff') /\
        (ok ==> roots_rep vrb' vrh' vrw' (SZ.v vnr')
                  (snd (Some?.v (run (read_commitment (U64.v height) (U64.v width)) s))).roots))
{
  A.pts_to_len pair;
  A.pts_to_len words;
  A.pts_to_len dbuf;
  A.pts_to_len rb;
  A.pts_to_len rh;
  A.pts_to_len rw;
  run_read_commitment (U64.v height) (U64.v width) s;
  run_read_scalars 2 s;
  let ok1 = read_many st meta stream slen off pair 0sz 2sz #_ #_ #_ #_ #_ #_ #s;
  if (not ok1) {
    false
  } else {
    with vpair1. assert (A.pts_to pair vpair1);
    assert (pure (Seq.index vpair1 0 == Seq.index s.stream 0 /\ Seq.index vpair1 1 == Seq.index s.stream 1));
    let x0 = A.(pair.(0sz));
    let x1 = A.(pair.(1sz));
    A.(words.(0sz) <- x0.c0);
    A.(words.(1sz) <- x0.c1);
    A.(words.(2sz) <- x1.c0);
    A.(words.(3sz) <- x1.c1);
    with vw. assert (A.pts_to words vw);
    halves_words_index x0 x1 vw;
    store_words dbuf words 0sz 4sz;
    with vd1. assert (A.pts_to dbuf vd1);
    assert (pure (Seq.equal (Seq.slice vw 0 4) vw));
    assert (pure (Seq.equal (Seq.slice vd1 0 32) vd1));
    let n = !nr;
    with vrb0. assert (A.pts_to rb vrb0);
    copy32 rb (SZ.mul 32sz n) dbuf 0sz;
    with vrb1. assert (A.pts_to rb vrb1);
    assert (pure (Seq.equal (Seq.slice vrb1 0 (32 * SZ.v n)) (Seq.slice vrb0 0 (32 * SZ.v n))));
    with vrh0. assert (A.pts_to rh vrh0);
    with vrw0. assert (A.pts_to rw vrw0);
    A.(rh.(n) <- height);
    A.(rw.(n) <- width);
    with vrh1. assert (A.pts_to rh vrh1);
    with vrw1. assert (A.pts_to rw vrw1);
    assert (pure (Seq.equal (Seq.slice vrh1 0 (SZ.v n)) (Seq.slice vrh0 0 (SZ.v n))));
    assert (pure (Seq.equal (Seq.slice vrw1 0 (SZ.v n)) (Seq.slice vrw0 0 (SZ.v n))));
    roots_snoc vrb0 vrb1 vrh0 vrh1 vrw0 vrw1 (SZ.v n) s.roots (digest_of_halves x0 x1) height width;
    nr := SZ.add n 1sz;
    true
  }
}
#pop-options

/// {2 The openings, flat}
///
/// Phase `p` is six words of `pm` (as the Low* port lays them out): the opening count, the path height, the leaf
/// width, and the offsets of its positions in `idx`, its leaf words in `lv`, its sibling bytes in `sb`.

module U32 = FStar.UInt32

[@@"opaque_to_smt"]
let phase_ok (vpm: Seq.seq U32.t) (vi vl: Seq.seq U64.t) (vs: Seq.seq U8.t) (p: nat) : prop =
  6 * p + 6 <= Seq.length vpm /\
  (let count = U32.v (Seq.index vpm (6 * p)) in
   let h = U32.v (Seq.index vpm (6 * p + 1)) in
   let w = U32.v (Seq.index vpm (6 * p + 2)) in
   let io = U32.v (Seq.index vpm (6 * p + 3)) in
   let lo = U32.v (Seq.index vpm (6 * p + 4)) in
   let so = U32.v (Seq.index vpm (6 * p + 5)) in
   w <= 64 /\ h <= 32 /\ io + count <= Seq.length vi /\ lo + count * w <= Seq.length vl /\
   so + count * (32 * h) <= Seq.length vs /\
   SZ.fits (lo + count * w) /\ SZ.fits (so + count * (32 * h)) /\ SZ.fits (io + count))

[@@"opaque_to_smt"]
let phase_at (vpm: Seq.seq U32.t) (vi vl: Seq.seq U64.t) (vs: Seq.seq U8.t) (p: nat { phase_ok vpm vi vl vs p })
  : Seq.seq opening
  = reveal_opaque (`%phase_ok) phase_ok;
    phase_of vi (U32.v (Seq.index vpm (6 * p + 3))) vl (U32.v (Seq.index vpm (6 * p + 4)))
             (U32.v (Seq.index vpm (6 * p + 2))) vs (U32.v (Seq.index vpm (6 * p + 5)))
             (U32.v (Seq.index vpm (6 * p + 1))) (U32.v (Seq.index vpm (6 * p)))

/// Every phase from `from` to `nph` is in bounds.
let flat_ok (vpm: Seq.seq U32.t) (vi vl: Seq.seq U64.t) (vs: Seq.seq U8.t) (nph: nat) : prop =
  forall (p: nat). p < nph ==> phase_ok vpm vi vl vs p

let openings_from (vpm: Seq.seq U32.t) (vi vl: Seq.seq U64.t) (vs: Seq.seq U8.t) (nph: nat { flat_ok vpm vi vl vs nph })
                  (from: nat { from <= nph })
  : Seq.seq (Seq.seq opening)
  = Seq.init (nph - from) (fun k -> phase_at vpm vi vl vs (from + k))

let openings_step (vpm: Seq.seq U32.t) (vi vl: Seq.seq U64.t) (vs: Seq.seq U8.t) (nph: nat { flat_ok vpm vi vl vs nph })
                  (from: nat { from < nph })
  : Lemma (Seq.length (openings_from vpm vi vl vs nph from) > 0 /\
           Seq.head (openings_from vpm vi vl vs nph from) == phase_at vpm vi vl vs from /\
           Seq.tail (openings_from vpm vi vl vs nph from) == openings_from vpm vi vl vs nph (from + 1))
  = let o = openings_from vpm vi vl vs nph from in
    let o' = openings_from vpm vi vl vs nph (from + 1) in
    assert (Seq.index o 0 == phase_at vpm vi vl vs from);
    let aux (k: nat { k < Seq.length o' }) : Lemma (Seq.index (Seq.tail o) k == Seq.index o' k) =
      assert (Seq.index (Seq.tail o) k == Seq.index o (k + 1));
      assert (Seq.index o (k + 1) == phase_at vpm vi vl vs (from + (k + 1)));
      assert (Seq.index o' k == phase_at vpm vi vl vs ((from + 1) + k))
    in
    FStar.Classical.forall_intro aux;
    assert (Seq.equal (Seq.tail o) o')

/// A flat phase is shaped for `height` and `width` when it is empty or declares them.
let phase_shaped_iff (vi: Seq.seq U64.t) (ioff: nat) (vl: Seq.seq U64.t) (loff width: nat) (vs: Seq.seq U8.t)
                     (soff height: nat)
                     (count: nat { ioff + count <= Seq.length vi /\ loff + count * width <= Seq.length vl /\
                                   soff + count * (32 * height) <= Seq.length vs })
                     (h w: nat)
  : Lemma (shaped h w (phase_of vi ioff vl loff width vs soff height count) <==>
           (count = 0 \/ (width == w /\ height == h)))
  = let ph = phase_of vi ioff vl loff width vs soff height count in
    if count > 0 then begin
      assert (Seq.length (Seq.index ph 0).leaf == width);
      assert (Seq.length (Seq.index ph 0).path == height)
    end

let slice_eq_iff (vi: Seq.seq U64.t) (ioff count: nat) (vp: Seq.seq U64.t)
  : Lemma (requires ioff + count <= Seq.length vi /\ Seq.length vp == count)
          (ensures Seq.eq (Seq.slice vi ioff (ioff + count)) vp <==>
                   (forall (j: nat). j < count ==> Seq.index vi (ioff + j) == Seq.index vp j))
  = let sl = Seq.slice vi ioff (ioff + count) in
    let fwd () : Lemma (requires forall (j: nat). j < count ==> Seq.index vi (ioff + j) == Seq.index vp j)
                       (ensures Seq.equal sl vp) = Seq.lemma_eq_intro sl vp in
    FStar.Classical.move_requires fwd ();
    if Seq.eq sl vp then Seq.lemma_eq_elim sl vp

/// What `open_phase` decides for a flat phase: shape, positions, then every path.
let open_phase_flat (root: digest) (h w: nat) (vp: Seq.seq U64.t)
                    (vi: Seq.seq U64.t) (ioff: nat) (vl: Seq.seq U64.t) (loff width: nat) (vs: Seq.seq U8.t)
                    (soff height: nat)
                    (count: nat { ioff + count <= Seq.length vi /\ loff + count * width <= Seq.length vl /\
                                  soff + count * (32 * height) <= Seq.length vs })
  : Lemma (let ph = phase_of vi ioff vl loff width vs soff height count in
           open_phase root h w (positions_nat vp) ph ==
           (if (count = 0 || (width = w && height = h)) && Seq.length vp = count &&
               Seq.eq (Seq.slice vi ioff (ioff + count)) vp
            then (if all_open root h w (positions_nat vp) ph 0 then Some (leaves_of ph) else None)
            else None))
  = let ph = phase_of vi ioff vl loff width vs soff height count in
    phase_shaped_iff vi ioff vl loff width vs soff height count h w;
    if Seq.length vp = count then begin
      indices_match vi ioff vl loff width vs soff height count vp;
      slice_eq_iff vi ioff count vp;
      open_all_suffix root h w (positions_nat vp) ph 0;
      assert (Seq.equal (Seq.slice (positions_nat vp) 0 count) (positions_nat vp));
      assert (Seq.equal (Seq.slice ph 0 count) ph)
    end
    else if Seq.eq (indices ph) (positions_nat vp) then Seq.lemma_eq_elim (indices ph) (positions_nat vp)

module Sub = Hacl.Impl.Sub
module Cast = FStar.Int.Cast

/// Whether `idx[io, io + count)` equals `positions`.
fn indices_eq (idx: A.array U64.t) (io: SZ.t) (positions: A.array U64.t) (count: SZ.t)
              (#pi: perm) (#vi: erased (Seq.seq U64.t)) (#pp: perm) (#vp: erased (Seq.seq U64.t))
requires A.pts_to idx #pi vi ** A.pts_to positions #pp vp **
         pure (SZ.v io + SZ.v count <= Seq.length vi /\ Seq.length vp == SZ.v count /\ SZ.fits (SZ.v io + SZ.v count))
returns r: bool
ensures A.pts_to idx #pi vi ** A.pts_to positions #pp vp **
  pure (SZ.v io + SZ.v count <= Seq.length vi /\ Seq.length vp == SZ.v count /\
        r == Seq.eq (Seq.slice vi (SZ.v io) (SZ.v io + SZ.v count)) vp)
{
  slice_eq_iff vi (SZ.v io) (SZ.v count) vp;
  let mut j = 0sz;
  let mut same = true;
  while (let vj = !j; let v = !same; v && SZ.lt vj count)
  invariant exists* (vj: SZ.t) (v: bool).
    R.pts_to j vj ** R.pts_to same v ** A.pts_to idx #pi vi ** A.pts_to positions #pp vp **
    pure (SZ.v vj <= SZ.v count /\ SZ.fits (SZ.v io + SZ.v count) /\ SZ.v io + SZ.v count <= Seq.length vi /\
          Seq.length vp == SZ.v count /\
          (v ==> (forall (k: nat). k < SZ.v vj ==> Seq.index vi (SZ.v io + k) == Seq.index vp k)) /\
          (not v ==> SZ.v vj < SZ.v count /\ Seq.index vi (SZ.v io + SZ.v vj) =!= Seq.index vp (SZ.v vj)))
  decreases (SZ.v count - SZ.v (!j) + (if !same then 1 else 0))
  {
    let vj = !j;
    let a = A.(idx.(SZ.add io vj));
    let b = A.(positions.(vj));
    if (U64.eq a b) { j := SZ.add vj 1sz } else { same := false }
  };
  !same
}

/// What `run` does on a query, when the roots and the openings come from the arrays.
let run_query (i: nat) (vp: Seq.seq U64.t) (s: pstate)
              (vrb: Seq.seq U8.t) (vrh vrw: Seq.seq U64.t) (nr: nat)
              (vpm: Seq.seq U32.t) (vi vl: Seq.seq U64.t) (vsb: Seq.seq U8.t) (nph: nat) (c: nat)
  : Lemma (requires roots_rep vrb vrh vrw nr s.roots /\ flat_ok vpm vi vl vsb nph /\ c <= nph /\
                    s.openings == openings_from vpm vi vl vsb nph c)
          (ensures run (query_openings i (positions_nat vp)) s ==
                   (if i < nr && c < nph then
                      match open_phase (Seq.slice vrb (32 * i) (32 * i + 32)) (U64.v (Seq.index vrh i))
                                       (U64.v (Seq.index vrw i)) (positions_nat vp) (phase_at vpm vi vl vsb c) with
                      | Some rows -> Some (rows, { s with openings = openings_from vpm vi vl vsb nph (c + 1) })
                      | None -> None
                    else None))
  = if c < nph then openings_step vpm vi vl vsb nph c

/// The shape the phase loop checks against does not matter for an empty phase, and is the commitment's otherwise.
let all_open_shape (root: digest) (h w h' w': nat) (ps: Seq.seq nat) (ph: Seq.seq opening)
  : Lemma (requires Seq.length ps == Seq.length ph /\ (Seq.length ph == 0 \/ (h == h' /\ w == w')))
          (ensures all_open root h w ps ph 0 == all_open root h' w' ps ph 0)
  = ()

#push-options "--z3rlimit 120"
/// One flat phase against `root` (a 32-byte array): the shape, the positions, then every path.
fn open_flat_phase (root: A.array U8.t) (h w: U64.t) (positions: A.array U64.t) (npos: SZ.t)
                   (idx lv: A.array U64.t) (sb: A.array U8.t)
                   (count height width io lo so: SZ.t) (node buf: A.array U8.t)
                   (#pr: perm) (#vroot: erased (Seq.seq U8.t)) (#pp: perm) (#vp: erased (Seq.seq U64.t))
                   (#pi: perm) (#vi: erased (Seq.seq U64.t)) (#pl: perm) (#vl: erased (Seq.seq U64.t))
                   (#ps: perm) (#vsb: erased (Seq.seq U8.t))
                   (#vnode: erased (Seq.seq U8.t)) (#vbuf: erased (Seq.seq U8.t))
requires A.pts_to root #pr vroot ** A.pts_to positions #pp vp ** A.pts_to idx #pi vi ** A.pts_to lv #pl vl **
         A.pts_to sb #ps vsb ** A.pts_to node vnode ** A.pts_to buf vbuf **
         pure (Seq.length vroot == 32 /\ Seq.length vp == SZ.v npos /\ Seq.length vnode == 32 /\
               512 <= Seq.length vbuf /\ SZ.v width <= 64 /\ SZ.v height <= 32 /\
               SZ.v io + SZ.v count <= Seq.length vi /\ SZ.fits (SZ.v io + SZ.v count) /\
               SZ.v lo + SZ.v count * SZ.v width <= Seq.length vl /\ SZ.fits (SZ.v lo + SZ.v count * SZ.v width) /\
               SZ.v so + SZ.v count * (32 * SZ.v height) <= Seq.length vsb /\
               SZ.fits (SZ.v so + SZ.v count * (32 * SZ.v height)))
returns ok: bool
ensures exists* vnode' vbuf'.
  A.pts_to root #pr vroot ** A.pts_to positions #pp vp ** A.pts_to idx #pi vi ** A.pts_to lv #pl vl **
  A.pts_to sb #ps vsb ** A.pts_to node vnode' ** A.pts_to buf vbuf' **
  pure (Seq.length vnode' == 32 /\ Seq.length vbuf' == Seq.length vbuf /\
        SZ.v io + SZ.v count <= Seq.length vi /\ SZ.v lo + SZ.v count * SZ.v width <= Seq.length vl /\
        SZ.v so + SZ.v count * (32 * SZ.v height) <= Seq.length vsb /\ Seq.length vroot == 32 /\
        ok == Some? (open_phase vroot (U64.v h) (U64.v w) (positions_nat vp)
                       (phase_of vi (SZ.v io) vl (SZ.v lo) (SZ.v width) vsb (SZ.v so) (SZ.v height) (SZ.v count))))
{
  A.pts_to_len buf;
  A.pts_to_len node;
  assert_norm (pow2 64 == 18446744073709551616);
  FStar.Math.Lemmas.small_mod (SZ.v width) (pow2 64);
  FStar.Math.Lemmas.small_mod (SZ.v height) (pow2 64);
  open_phase_flat vroot (U64.v h) (U64.v w) vp vi (SZ.v io) vl (SZ.v lo) (SZ.v width) vsb (SZ.v so) (SZ.v height)
                  (SZ.v count);
  if (count <> npos) {
    false
  } else if (SZ.gt count 0sz && (U64.ne (SZ.sizet_to_uint64 width) w || U64.ne (SZ.sizet_to_uint64 height) h)) {
    false
  } else {
    assert (pure (U64.v (SZ.sizet_to_uint64 width) == SZ.v width /\ U64.v (SZ.sizet_to_uint64 height) == SZ.v height));
    assert (pure (SZ.v count == 0 \/ (SZ.v width == U64.v w /\ SZ.v height == U64.v h)));
    assert (pure (Seq.length (phase_of vi (SZ.v io) vl (SZ.v lo) (SZ.v width) vsb (SZ.v so) (SZ.v height) (SZ.v count))
                  == SZ.v count));
    assert (pure (Seq.length (positions_nat vp) == SZ.v count));
    let same = indices_eq idx io positions count;
    if (not same) {
      false
    } else {
      FStar.Math.Lemmas.lemma_mult_le_right 8 (SZ.v width) 64;
      SZ.fits_at_least_16 (8 * SZ.v width);
      assert (pure (8 * SZ.v width <= Seq.length vbuf));
      assert (pure (SZ.fits (8 * SZ.v width)));
      assert (pure (Seq.length vp == SZ.v count));
      assert (pure (Seq.length vroot == 32 /\ Seq.length vnode == 32 /\ 64 <= Seq.length vbuf));
      let r = all_open_impl root positions idx io lv lo width sb so height count node buf
        #pr #vroot #pp #vp #pi #vi #pl #vl #ps #vsb #vnode #vbuf;
      all_open_shape vroot (SZ.v height) (SZ.v width) (U64.v h) (U64.v w) (positions_nat vp)
        (phase_of vi (SZ.v io) vl (SZ.v lo) (SZ.v width) vsb (SZ.v so) (SZ.v height) (SZ.v count));
      r
    }
  }
}
#pop-options

/// The six words of a flat phase, and the bounds `phase_ok` gives them.
let phase_bounds (vpm: Seq.seq U32.t) (vi vl: Seq.seq U64.t) (vs: Seq.seq U8.t) (p: nat)
  : Lemma (requires phase_ok vpm vi vl vs p)
          (ensures 6 * p + 6 <= Seq.length vpm /\
                   (let count = U32.v (Seq.index vpm (6 * p)) in
                    let h = U32.v (Seq.index vpm (6 * p + 1)) in
                    let w = U32.v (Seq.index vpm (6 * p + 2)) in
                    let io = U32.v (Seq.index vpm (6 * p + 3)) in
                    let lo = U32.v (Seq.index vpm (6 * p + 4)) in
                    let so = U32.v (Seq.index vpm (6 * p + 5)) in
                    w <= 64 /\ h <= 32 /\ io + count <= Seq.length vi /\ lo + count * w <= Seq.length vl /\
                    so + count * (32 * h) <= Seq.length vs /\
                    SZ.fits (lo + count * w) /\ SZ.fits (so + count * (32 * h)) /\ SZ.fits (io + count) /\
                    phase_at vpm vi vl vs p == phase_of vi io vl lo w vs so h count))
  = reveal_opaque (`%phase_ok) phase_ok;
    reveal_opaque (`%phase_at) phase_at

#push-options "--z3rlimit 100"
/// `queryOpenings i positions`: open the next phase against root `i`. On success the phase counter moves on, and
/// the rows are the phase's leaves (`leaves_of (phase_at ... cur)`), which the caller reads from `lv`.
fn query (rb: A.array U8.t) (rh rw: A.array U64.t) (nr: SZ.t)
         (pm: A.array U32.t) (idx lv: A.array U64.t) (sb: A.array U8.t) (nph: SZ.t) (cur: R.ref SZ.t)
         (i: SZ.t) (positions: A.array U64.t) (npos: SZ.t) (node buf: A.array U8.t)
         (#prb: perm) (#vrb: erased (Seq.seq U8.t)) (#prh: perm) (#vrh: erased (Seq.seq U64.t))
         (#prw: perm) (#vrw: erased (Seq.seq U64.t))
         (#ppm: perm) (#vpm: erased (Seq.seq U32.t)) (#pi: perm) (#vi: erased (Seq.seq U64.t))
         (#pl: perm) (#vl: erased (Seq.seq U64.t)) (#ps: perm) (#vsb: erased (Seq.seq U8.t))
         (#vcur: erased SZ.t) (#pp: perm) (#vp: erased (Seq.seq U64.t))
         (#vnode: erased (Seq.seq U8.t)) (#vbuf: erased (Seq.seq U8.t)) (#s: erased pstate)
requires A.pts_to rb #prb vrb ** A.pts_to rh #prh vrh ** A.pts_to rw #prw vrw **
         A.pts_to pm #ppm vpm ** A.pts_to idx #pi vi ** A.pts_to lv #pl vl ** A.pts_to sb #ps vsb ** R.pts_to cur vcur **
         A.pts_to positions #pp vp ** A.pts_to node vnode ** A.pts_to buf vbuf **
         pure (roots_rep vrb vrh vrw (SZ.v nr) s.roots /\ SZ.fits (32 * SZ.v nr + 32) /\
               flat_ok vpm vi vl vsb (SZ.v nph) /\ SZ.v vcur <= SZ.v nph /\ SZ.fits (6 * SZ.v nph + 6) /\
               s.openings == openings_from vpm vi vl vsb (SZ.v nph) (SZ.v vcur) /\
               Seq.length vp == SZ.v npos /\ Seq.length vnode == 32 /\ 512 <= Seq.length vbuf)
returns ok: bool
ensures exists* vcur' vnode' vbuf'.
  A.pts_to rb #prb vrb ** A.pts_to rh #prh vrh ** A.pts_to rw #prw vrw **
  A.pts_to pm #ppm vpm ** A.pts_to idx #pi vi ** A.pts_to lv #pl vl ** A.pts_to sb #ps vsb ** R.pts_to cur vcur' **
  A.pts_to positions #pp vp ** A.pts_to node vnode' ** A.pts_to buf vbuf' **
  pure (Seq.length vnode' == 32 /\ Seq.length vbuf' == Seq.length vbuf /\
        flat_ok vpm vi vl vsb (SZ.v nph) /\ SZ.v vcur <= SZ.v nph /\
        ok == Some? (run (query_openings (SZ.v i) (positions_nat vp)) s) /\
        (ok ==> SZ.v vcur < SZ.v nph /\ SZ.v vcur' == SZ.v vcur + 1 /\
                run (query_openings (SZ.v i) (positions_nat vp)) s ==
                Some (leaves_of (phase_at vpm vi vl vsb (SZ.v vcur)),
                      { s with openings = openings_from vpm vi vl vsb (SZ.v nph) (SZ.v vcur') })))
{
  A.pts_to_len rb;
  A.pts_to_len rh;
  A.pts_to_len rw;
  let c = !cur;
  run_query (SZ.v i) vp s vrb vrh vrw (SZ.v nr) vpm vi vl vsb (SZ.v nph) (SZ.v c);
  if (SZ.gte i nr || SZ.gte c nph) {
    false
  } else {
    phase_bounds vpm vi vl vsb (SZ.v c);
    let m = SZ.mul 6sz c;
    let count = SZ.uint32_to_sizet A.(pm.(m));
    let height = SZ.uint32_to_sizet A.(pm.(SZ.add m 1sz));
    let width = SZ.uint32_to_sizet A.(pm.(SZ.add m 2sz));
    let io = SZ.uint32_to_sizet A.(pm.(SZ.add m 3sz));
    let lo = SZ.uint32_to_sizet A.(pm.(SZ.add m 4sz));
    let so = SZ.uint32_to_sizet A.(pm.(SZ.add m 5sz));
    let rhi = A.(rh.(i));
    let rwi = A.(rw.(i));
    let rlo = SZ.mul 32sz i;
    let rhi_ = SZ.add rlo 32sz;
    let r = Sub.sub rb rlo rhi_;
    let res = open_flat_phase r rhi rwi positions npos idx lv sb count height width io lo so node buf;
    Sub.unsub_id rb (SZ.v rlo) (SZ.v rhi_) r;
    if (res) {
      open_phase_flat (Seq.slice vrb (32 * SZ.v i) (32 * SZ.v i + 32)) (U64.v rhi) (U64.v rwi) vp
                      vi (SZ.v io) vl (SZ.v lo) (SZ.v width) vsb (SZ.v so) (SZ.v height) (SZ.v count);
      cur := SZ.add c 1sz;
      true
    } else {
      false
    }
  }
}
#pop-options
