module LeanVm.Whir.World

/// The interpreter's whole state in memory, as one predicate: the sponge and the stream (`LeanVm.Transcript`), the
/// roots read so far and the flat openings (`LeanVm.Openings`), and the Merkle scratch. `world w pd (Some s)` says
/// the memory represents `s`; `world w pd None` only that the arrays are there, which is what a failed step leaves.
/// Each step below is proved against `run` of its program, so the WHIR code composes steps without opening the
/// predicate.

#lang-pulse

open Pulse.Lib.Pervasives
open LeanVm.Field
open LeanVm.Spec.Sponge
open LeanVm.Spec.Merkle
open LeanVm.Spec.Program
open LeanVm.Spec.Sumcheck

module A = Pulse.Lib.Array
module SZ = FStar.SizeT
module Seq = FStar.Seq
module U8 = FStar.UInt8
module U32 = FStar.UInt32
module U64 = FStar.UInt64
module S64 = Hacl.Secret.UInt64
module R = Pulse.Lib.Reference
module T = LeanVm.Transcript
module O = LeanVm.Openings
module MK = LeanVm.Merkle
module SC = LeanVm.Sumcheck

/// The arrays: the sponge and the stream, the roots (room for `mr`), the flat openings (`nph` phases) and the
/// Merkle scratch.
noeq type warr = {
  st: A.array S64.t;
  meta: A.array U64.t;
  strm: A.array e;
  slen: SZ.t;
  off: R.ref SZ.t;
  rb: A.array U8.t;
  rh: A.array U64.t;
  rw: A.array U64.t;
  nr: R.ref SZ.t;
  mr: SZ.t;
  pm: A.array U32.t;
  idx: A.array U64.t;
  lv: A.array U64.t;
  sb: A.array U8.t;
  nph: SZ.t;
  cur: R.ref SZ.t;
  pair: A.array e;
  words: A.array U64.t;
  dbuf: A.array U8.t;
  node: A.array U8.t;
  buf: A.array U8.t;
}

/// The proof's contents, which no step changes.
noeq type pdata = {
  vs: Seq.seq e;
  vpm: Seq.seq U32.t;
  vi: Seq.seq U64.t;
  vl: Seq.seq U64.t;
  vsb: Seq.seq U8.t;
}

let world_shape (w: warr) : prop =
  A.length w.st == 25 /\ A.length w.meta == 4 /\ A.length w.strm == SZ.v w.slen /\
  A.length w.rb == 32 * SZ.v w.mr /\ A.length w.rh == SZ.v w.mr /\ A.length w.rw == SZ.v w.mr /\
  SZ.fits (32 * SZ.v w.mr + 32) /\ SZ.fits (6 * SZ.v w.nph + 6) /\
  A.length w.pair == 2 /\ A.length w.words == 4 /\ A.length w.dbuf == 32 /\ A.length w.node == 32 /\
  512 <= A.length w.buf

let pdata_ok (w: warr) (pd: pdata) : prop =
  Seq.length pd.vs == SZ.v w.slen /\ O.flat_ok pd.vpm pd.vi pd.vl pd.vsb (SZ.v w.nph)

let state_ok (w: warr) (pd: pdata) (vst: Seq.seq S64.t) (vmeta: Seq.seq U64.t) (voff: SZ.t)
             (vrb: Seq.seq U8.t) (vrh vrw: Seq.seq U64.t) (vnr vcur: SZ.t) (s: pstate) : prop =
  T.pstate_rep vst vmeta pd.vs (SZ.v voff) s /\
  O.roots_rep vrb vrh vrw (SZ.v vnr) s.roots /\ SZ.v vnr <= SZ.v w.mr /\
  SZ.v vcur <= SZ.v w.nph /\ pdata_ok w pd /\
  s.openings == O.openings_from pd.vpm pd.vi pd.vl pd.vsb (SZ.v w.nph) (SZ.v vcur)

let state_opt (w: warr) (pd: pdata) (vst: Seq.seq S64.t) (vmeta: Seq.seq U64.t) (voff: SZ.t)
              (vrb: Seq.seq U8.t) (vrh vrw: Seq.seq U64.t) (vnr vcur: SZ.t) (o: option pstate) : prop =
  match o with None -> True | Some s -> state_ok w pd vst vmeta voff vrb vrh vrw vnr vcur s

let world (w: warr) (pd: pdata) (o: option pstate) : slprop =
  exists* (vst: Seq.seq S64.t) (vmeta: Seq.seq U64.t) (voff: SZ.t) (vrb: Seq.seq U8.t) (vrh vrw: Seq.seq U64.t)
          (vnr vcur: SZ.t) (vpair: Seq.seq e) (vwords: Seq.seq U64.t) (vd vnode vbuf: Seq.seq U8.t).
    A.pts_to w.st vst ** A.pts_to w.meta vmeta ** A.pts_to w.strm pd.vs ** R.pts_to w.off voff **
    A.pts_to w.rb vrb ** A.pts_to w.rh vrh ** A.pts_to w.rw vrw ** R.pts_to w.nr vnr **
    A.pts_to w.pm pd.vpm ** A.pts_to w.idx pd.vi ** A.pts_to w.lv pd.vl ** A.pts_to w.sb pd.vsb **
    R.pts_to w.cur vcur **
    A.pts_to w.pair vpair ** A.pts_to w.words vwords ** A.pts_to w.dbuf vd ** A.pts_to w.node vnode **
    A.pts_to w.buf vbuf **
    pure (world_shape w /\ pdata_ok w pd /\ state_opt w pd vst vmeta voff vrb vrh vrw vnr vcur o)

/// What a step proves: `ok` says whether `p` runs from `s`, and on success the world is the state it ends in.
let stepped (#a: Type) (p: prog a) (s: pstate) (ok: bool) (o: option pstate) : prop =
  ok == Some? (run p s) /\ (ok ==> o == Some (snd (Some?.v (run p s))))

/// The number of roots read so far.
let nroots (o: option pstate) : nat = match o with Some s -> Seq.length s.roots | None -> 0

/// The value a successful step returns.
let value_of (#a: Type) (p: prog a) (s: pstate { Some? (run p s) }) : a = fst (Some?.v (run p s))

/// {2 Reads, grinds, samples}

let no_merkle_keep (#a: Type) (p: prog a) (s: pstate)
  : Lemma (requires no_merkle p /\ Some? (run p s))
          (ensures (snd (Some?.v (run p s))).openings == s.openings /\ (snd (Some?.v (run p s))).roots == s.roots)
  = run_no_merkle p s

#push-options "--z3rlimit 60"
/// `read_scalars n` into `dst[lo, lo + n)`.
fn w_read (w: warr) (dst: A.array e) (lo n: SZ.t)
          (#pd: erased pdata) (#o: erased (option pstate)) (#vdst: erased (Seq.seq e))
requires world w pd o ** A.pts_to dst vdst **
         pure (Some? o /\ SZ.v lo + SZ.v n <= Seq.length vdst /\ SZ.fits (SZ.v lo + SZ.v n))
returns ok: bool
ensures exists* o' vdst'. world w pd o' ** A.pts_to dst vdst' **
  pure (Some? o /\ stepped (read_scalars (SZ.v n)) (Some?.v o) ok o' /\ (ok ==> nroots o' == nroots o) /\
        Seq.length vdst' == Seq.length vdst /\
        SZ.v lo + SZ.v n <= Seq.length vdst /\
        (ok ==> Seq.slice vdst' (SZ.v lo) (SZ.v lo + SZ.v n) == value_of (read_scalars (SZ.v n)) (Some?.v o)) /\
        (forall (k: nat). k < Seq.length vdst /\ (k < SZ.v lo \/ SZ.v lo + SZ.v n <= k) ==>
           Seq.index vdst' k == Seq.index vdst k))
{
  let s : erased pstate = hide (Some?.v (reveal o));
  unfold (world w pd o);
  let ok = T.read_many w.st w.meta w.strm w.slen w.off dst lo n #_ #_ #_ #_ #_ #_ #s;
  no_merkle_read_scalars (SZ.v n);
  if (ok) {
    no_merkle_keep (read_scalars (SZ.v n)) s;
    fold (world w pd (Some (snd (Some?.v (run (read_scalars (SZ.v n)) s)))));
    ok
  } else {
    fold (world w pd None);
    ok
  }
}
#pop-options

/// What `w_read1` returns: whether the read ran, and the scalar.
type rv = { rok: bool; rval: e }

#push-options "--z3rlimit 60"
/// `read_scalar`.
fn w_read1 (w: warr) (#pd: erased pdata) (#o: erased (option pstate))
requires world w pd o ** pure (Some? o)
returns r: rv
ensures exists* o'. world w pd o' **
  pure (Some? o /\ stepped read_scalar (Some?.v o) r.rok o' /\
        (r.rok ==> r.rval == value_of read_scalar (Some?.v o) /\ nroots o' == nroots o))
{
  let s : erased pstate = hide (Some?.v (reveal o));
  unfold (world w pd o);
  run_read_scalar s;
  A.pts_to_len w.meta;
  let off = !w.off;
  let g = A.(w.meta.(1sz));
  if (g = 1uL || SZ.gte off w.slen) {
    fold (world w pd None);
    Mkrv false zero
  } else {
    let x = A.(w.strm.(off));
    T.absorb_impl w.st w.meta x ds_observe #_ #_ #(hide s.sponge);
    w.off := SZ.add off 1sz;
    assert (pure (Seq.equal (Seq.tail s.stream) (Seq.slice pd.vs (SZ.v off + 1) (Seq.length pd.vs))));
    fold (world w pd (Some (snd (Some?.v (run read_scalar s)))));
    Mkrv true x
  }
}
#pop-options

#push-options "--z3rlimit 60"
/// `grind_pow bits`.
fn w_grind (w: warr) (bits: U32.t) (#pd: erased pdata) (#o: erased (option pstate))
requires world w pd o ** pure (Some? o)
returns ok: bool
ensures exists* o'. world w pd o' **
  pure (Some? o /\ stepped (grind_pow (U32.v bits)) (Some?.v o) ok o' /\ (ok ==> nroots o' == nroots o))
{
  let s : erased pstate = hide (Some?.v (reveal o));
  unfold (world w pd o);
  let ok = T.grind w.st w.meta w.strm w.slen w.off bits #_ #_ #_ #_ #_ #s;
  no_merkle_grind (U32.v bits);
  if (ok) {
    no_merkle_keep (grind_pow (U32.v bits)) s;
    fold (world w pd (Some (snd (Some?.v (run (grind_pow (U32.v bits)) s)))));
    ok
  } else {
    fold (world w pd None);
    ok
  }
}
#pop-options

#push-options "--z3rlimit 60"
/// `sample_challenge`, which always runs.
fn w_sample (w: warr) (#pd: erased pdata) (#o: erased (option pstate))
requires world w pd o ** pure (Some? o)
returns c: e
ensures exists* o'. world w pd o' **
  pure (Some? o /\ stepped sample_challenge (Some?.v o) true o' /\ c == value_of sample_challenge (Some?.v o) /\
        nroots o' == nroots o)
{
  let s : erased pstate = hide (Some?.v (reveal o));
  unfold (world w pd o);
  with voff. assert (R.pts_to w.off voff);
  let c = T.sample w.st w.meta #_ #_ #pd.vs #(hide (SZ.v voff)) #s;
  fold (world w pd (Some (snd (Some?.v (run sample_challenge s)))));
  c
}
#pop-options

/// {2 Commitments and queries}

#push-options "--z3rlimit 80"
/// `read_commitment height width`; there must be room for one more root.
fn w_commit (w: warr) (height width: U64.t) (#pd: erased pdata) (#o: erased (option pstate))
requires world w pd o ** pure (Some? o /\ Seq.length (Some?.v o).roots < SZ.v w.mr)
returns ok: bool
ensures exists* o'. world w pd o' **
  pure (Some? o /\ stepped (read_commitment (U64.v height) (U64.v width)) (Some?.v o) ok o' /\
        (ok ==> nroots o' == nroots o + 1))
{
  let s : erased pstate = hide (Some?.v (reveal o));
  unfold (world w pd o);
  A.pts_to_len w.pair; A.pts_to_len w.words; A.pts_to_len w.dbuf;
  A.pts_to_len w.rb; A.pts_to_len w.rh; A.pts_to_len w.rw;
  let ok = O.commit w.st w.meta w.strm w.slen w.off w.rb w.rh w.rw w.nr w.pair w.words w.dbuf height width
             #_ #_ #_ #_ #_ #_ #_ #_ #_ #_ #_ #_ #s;
  run_read_commitment (U64.v height) (U64.v width) s;
  if (ok) {
    with vnr'. assert (R.pts_to w.nr vnr');
    assert (pure (SZ.v vnr' <= SZ.v w.mr));
    fold (world w pd (Some (snd (Some?.v (run (read_commitment (U64.v height) (U64.v width)) s)))));
    ok
  } else {
    fold (world w pd None);
    ok
  }
}
#pop-options

/// The rows phase `p` opens.
let rows_of (pd: pdata) (nph: nat) (p: nat { O.flat_ok pd.vpm pd.vi pd.vl pd.vsb nph /\ p < nph })
  : Seq.seq (Seq.seq U64.t)
  = MK.leaves_of (O.phase_at pd.vpm pd.vi pd.vl pd.vsb p)

/// What `w_query` returns: whether the query ran, and the phase it opened.
type qv = { qok: bool; qphase: SZ.t }

#push-options "--z3rlimit 100"
/// `query_openings i positions`: open the next phase against root `i`.
fn w_query (w: warr) (i: SZ.t) (positions: A.array U64.t) (npos: SZ.t)
           (#pd: erased pdata) (#o: erased (option pstate)) (#pp: perm) (#vp: erased (Seq.seq U64.t))
requires world w pd o ** A.pts_to positions #pp vp ** pure (Some? o /\ Seq.length vp == SZ.v npos)
returns r: qv
ensures exists* o'. world w pd o' ** A.pts_to positions #pp vp **
  pure (Some? o /\ pdata_ok w pd /\ stepped (query_openings (SZ.v i) (MK.positions_nat vp)) (Some?.v o) r.qok o' /\
        (r.qok ==> nroots o' == nroots o) /\
        (r.qok ==> SZ.v r.qphase < SZ.v w.nph /\
                   value_of (query_openings (SZ.v i) (MK.positions_nat vp)) (Some?.v o) ==
                   rows_of pd (SZ.v w.nph) (SZ.v r.qphase)))
{
  let s : erased pstate = hide (Some?.v (reveal o));
  unfold (world w pd o);
  A.pts_to_len w.node; A.pts_to_len w.buf;
  A.pts_to_len w.rb; A.pts_to_len w.rh; A.pts_to_len w.rw;
  let c = !w.cur;
  let n = !w.nr;
  let ok = O.query w.rb w.rh w.rw n w.pm w.idx w.lv w.sb w.nph w.cur i positions npos w.node w.buf #_ #_ #_ #_ #_ #_
             #_ #_ #_ #_ #_ #_ #_ #_ #_ #_ #_ #_ #_ #s;
  if (ok) {
    fold (world w pd (Some (snd (Some?.v (run (query_openings (SZ.v i) (MK.positions_nat vp)) s)))));
    Mkqv true c
  } else {
    fold (world w pd None);
    Mkqv false c
  }
}
#pop-options

/// Row `j` of a flat phase: `width` words at `lo + j width`.
let row_slice (pd: pdata) (nph: nat) (p: nat { O.flat_ok pd.vpm pd.vi pd.vl pd.vsb nph /\ p < nph }) (j: nat)
  : Lemma (requires j < Seq.length (rows_of pd nph p))
          (ensures 6 * p + 6 <= Seq.length pd.vpm /\
                   (let m = pd.vpm in
                    let w = U32.v (Seq.index m (6 * p + 2)) in
                    let lo = U32.v (Seq.index m (6 * p + 4)) in
                    w <= 64 /\ lo + j * w + w <= Seq.length pd.vl /\
                    SZ.fits (lo + j * w + w) /\
                    Seq.index (rows_of pd nph p) j == Seq.slice pd.vl (lo + j * w) (lo + j * w + w)))
  = O.phase_bounds pd.vpm pd.vi pd.vl pd.vsb p;
    let m = pd.vpm in
    let count = U32.v (Seq.index m (6 * p)) in
    let w = U32.v (Seq.index m (6 * p + 2)) in
    FStar.Math.Lemmas.lemma_mult_le_right w (j + 1) count

#push-options "--z3rlimit 100"
/// Copy row `j` of phase `p` into `dst[0, width)`; the width.
fn w_load_row (w: warr) (p j: SZ.t) (dst: A.array U64.t)
              (#pd: erased pdata) (#o: erased (option pstate)) (#vdst: erased (Seq.seq U64.t))
requires world w pd o ** A.pts_to dst vdst **
         pure (pdata_ok w pd /\ SZ.v p < SZ.v w.nph /\ Seq.length vdst == 64 /\
               SZ.v j < Seq.length (rows_of pd (SZ.v w.nph) (SZ.v p)))
returns wd: SZ.t
ensures exists* vdst'. world w pd o ** A.pts_to dst vdst' **
  pure (Seq.length vdst' == 64 /\ SZ.v wd <= 64 /\ pdata_ok w pd /\ SZ.v p < SZ.v w.nph /\
        SZ.v j < Seq.length (rows_of pd (SZ.v w.nph) (SZ.v p)) /\
        Seq.slice vdst' 0 (SZ.v wd) == Seq.index (rows_of pd (SZ.v w.nph) (SZ.v p)) (SZ.v j))
{
  unfold (world w pd o);
  row_slice pd (SZ.v w.nph) (SZ.v p) (SZ.v j);
  A.pts_to_len w.pm;
  A.pts_to_len w.lv;
  let m = SZ.mul 6sz p;
  let wd = SZ.uint32_to_sizet A.(w.pm.(SZ.add m 2sz));
  let lo = SZ.uint32_to_sizet A.(w.pm.(SZ.add m 4sz));
  let base = SZ.add lo (SZ.mul j wd);
  let mut t = 0sz;
  while (let vt = !t; SZ.lt vt wd)
  invariant exists* (vt: SZ.t) (vd1: Seq.seq U64.t).
    R.pts_to t vt ** A.pts_to w.lv pd.vl ** A.pts_to dst vd1 **
    pure (SZ.v vt <= SZ.v wd /\ Seq.length vd1 == 64 /\
          (forall (u: nat). u < SZ.v vt ==> Seq.index vd1 u == Seq.index pd.vl (SZ.v base + u)))
  decreases (SZ.v wd - SZ.v (!t))
  {
    let vt = !t;
    let x = A.(w.lv.(SZ.add base vt));
    A.(dst.(vt) <- x);
    t := SZ.add vt 1sz;
  };
  with vt. assert (R.pts_to t vt);
  assert (pure (SZ.v vt == SZ.v wd));
  with vd1. assert (A.pts_to dst vd1);
  assert (pure (Seq.equal (Seq.slice vd1 0 (SZ.v wd)) (Seq.slice pd.vl (SZ.v base) (SZ.v base + SZ.v wd))));
  fold (world w pd o);
  wd
}
#pop-options

/// {2 Sumcheck}

let round_keep (count: nat { count >= 2 }) (eq: option e) (claim: e) (s: pstate)
  : Lemma (match one_round count eq claim s with
           | None -> True
           | Some (_, _, s2) -> s2.openings == s.openings /\ s2.roots == s.roots)
  = round_poly_unfold count claim eq s;
    no_merkle_read_scalars (count - 1);
    run_no_merkle (read_scalars (count - 1)) s;
    match run (read_scalars (count - 1)) s with
    | None -> ()
    | Some (_, s1) ->
      let bits = grinding_bits (if Some? eq then count else count - 1) in
      no_merkle_grind bits;
      run_no_merkle (grind_pow bits) s1

let rec rounds_keep (claim: e) (count: nat { count >= 2 }) (eqs: Seq.seq (option e)) (s: pstate)
                    (j: nat { j <= Seq.length eqs })
  : Lemma (ensures (match rounds claim count eqs s j with
                    | None -> True
                    | Some (_, _, s1) -> s1.openings == s.openings /\ s1.roots == s.roots))
          (decreases j)
  = if j = 0 then ()
    else begin
      rounds_keep claim count eqs s (j - 1);
      match rounds claim count eqs s (j - 1) with
      | None -> ()
      | Some (_, c, s1) -> round_keep count (Seq.index eqs (j - 1)) c s1
    end

let sumcheck_keep (claim: e) (count: nat { count >= 2 }) (eqs: Seq.seq (option e)) (s: pstate)
  : Lemma (match run (sumcheck claim count eqs) s with
           | None -> True
           | Some (_, s1) -> s1.openings == s.openings /\ s1.roots == s.roots)
  = sumcheck_done claim count eqs s;
    rounds_keep claim count eqs s (Seq.length eqs)

let plain_eqs (vflags: Seq.seq bool) (vvals: Seq.seq e) (n: nat)
  : Lemma (requires Seq.length vflags == n /\ Seq.length vvals == n /\
                    (forall (i: nat). i < n ==> Seq.index vflags i == false))
          (ensures SC.eqs_of vflags vvals == Seq.create n None)
  = assert (Seq.equal (SC.eqs_of vflags vvals) (Seq.create n None))

#push-options "--z3rlimit 100"
/// `sumcheck claim count [None; ...]`, `n` plain rounds; the challenges into `point`, the final claim returned.
fn w_sumcheck (w: warr) (claim: e) (count: SZ.t) (flags: A.array bool) (vals: A.array e) (n: SZ.t) (point: A.array e)
              (#pd: erased pdata) (#o: erased (option pstate))
              (#vflags: erased (Seq.seq bool)) (#vvals: erased (Seq.seq e)) (#vpoint: erased (Seq.seq e))
requires world w pd o ** A.pts_to flags vflags ** A.pts_to vals vvals ** A.pts_to point vpoint **
         pure (Some? o /\ 2 <= SZ.v count /\ SZ.v count <= SC.max_count /\
               Seq.length vflags == SZ.v n /\ Seq.length vvals == SZ.v n /\ Seq.length vpoint == SZ.v n /\
               (forall (i: nat). i < SZ.v n ==> Seq.index vflags i == false))
returns r: SC.result
ensures exists* o' vpoint'. world w pd o' ** A.pts_to flags vflags ** A.pts_to vals vvals ** A.pts_to point vpoint' **
  pure (Some? o /\ 2 <= SZ.v count /\ Seq.length vpoint' == SZ.v n /\
        stepped (sumcheck claim (SZ.v count) (Seq.create (SZ.v n) None)) (Some?.v o) r.ok o' /\
        (r.ok ==> nroots o' == nroots o) /\
        (r.ok ==> (vpoint', r.value) == value_of (sumcheck claim (SZ.v count) (Seq.create (SZ.v n) None)) (Some?.v o)))
{
  let s : erased pstate = hide (Some?.v (reveal o));
  unfold (world w pd o);
  plain_eqs vflags vvals (SZ.v n);
  A.pts_to_len point;
  let r = SC.sumcheck_impl w.st w.meta w.strm w.slen w.off claim count flags vals n point
            #_ #_ #_ #_ #_ #_ #_ #_ #_ #_ #s;
  sumcheck_keep claim (SZ.v count) (Seq.create (SZ.v n) None) s;
  A.pts_to_len point;
  if (r.ok) {
    fold (world w pd (Some (snd (Some?.v (run (sumcheck claim (SZ.v count) (Seq.create (SZ.v n) None)) s)))));
    r
  } else {
    fold (world w pd None);
    r
  }
}
#pop-options
