module LeanVm.Verifier

/// The leanVM verifier from bytes: the proof's wire bytes decoded (`LeanVm.Wire.decode`), the Fiat-Shamir IV
/// hashed from the bytecode (`LeanVm.Bytecode`), the transcript seeded, then the walk (`LeanVm.Verifier.Sizes`,
/// `.Front`, `.Tables`, `.Keccak`, `.Ring`, `.Opening`). `verify` accepts exactly when `LeanVm.Spec.Top.verify_bytes`
/// does: the Lean statement's `verifyWith` over Keccak-f[1600], on the proof `Proof.fromBytes` decodes.

#lang-pulse

open Pulse.Lib.Pervasives
open LeanVm.Field
open LeanVm.Spec.Program
open LeanVm.Spec.Top
open LeanVm.Whir.World
open LeanVm.Bus.Steps
open LeanVm.Whir
open LeanVm.Verifier.Claims
open LeanVm.Verifier.Opening
open LeanVm.Verifier.Keccak
open LeanVm.Verifier.Tables
open LeanVm.Verifier.Front
open LeanVm.Verifier.Sizes

module A = Pulse.Lib.Array
module SZ = FStar.SizeT
module Seq = FStar.Seq
module U8 = FStar.UInt8
module U32 = FStar.UInt32
module U64 = FStar.UInt64
module S64 = Hacl.Secret.UInt64
module R = Pulse.Lib.Reference
module SV = LeanVm.Spec.Verifier
module SP = LeanVm.Spec.Sponge
module BC = LeanVm.Spec.Bytecode
module W = LeanVm.Spec.Wire
module MK = LeanVm.Spec.Merkle
module O = LeanVm.Openings
module T = LeanVm.Transcript
module WI = LeanVm.Wire
module BI = LeanVm.Bytecode
module L = LeanVm.Layout
module Sub = Hacl.Impl.Sub

/// {2 The top level, as runs}

/// The interpreter's state a proof starts in.
let s0_of (bc: Seq.seq k) (pub: Seq.lseq U64.t 4) (pf: W.proof) : pstate =
  { sponge = seed bc pub; stream = pf.W.stream; openings = pf.W.openings; roots = Seq.empty }

let top_eq (bc: Seq.seq k) (pub: Seq.lseq U64.t 4) (pf: W.proof)
  : Lemma (verify_with bc pub pf ==
           (match run (ras ph bc) (s0_of bc pub pf) with
            | None -> false
            | Some (lr, s1) -> fin (run (ve1 ph (SV.computed_bytecode_value ph) pub lr) s1)))
  = let s0 = s0_of bc pub pf in
    program_eq ph bc pub;
    run_bind (ve ph (SV.computed_bytecode_value ph) bc pub) ret_true s0;
    ras_eq ph bc;
    run_bind (SV.read_announced_sizes ph bc) (ve1 ph (SV.computed_bytecode_value ph) pub) s0

/// Step 1 accepts only rate exponents from 1 to 4.
let rate_le (bc: Seq.seq k) (s0: pstate) (x: vlayout & nat) (s1: pstate)
  : Lemma (requires run (ras ph bc) s0 == Some (x, s1)) (ensures snd x <= 4)
  = ph_fields ();
    run_bind (read_scalars 8) (ras1 ph bc) s0;
    match run (read_scalars 8) s0 with
    | None -> ()
    | Some (ann, s1') -> run_ras1 bc ann s1'

let sixteenth (l n: nat) : Lemma (requires 4 + 8 * (2 * l) + 4 <= n) (ensures l <= n / 16) =
  FStar.Math.Lemmas.lemma_div_le (16 * l) n 16;
  FStar.Math.Lemmas.cancel_mul_div l 16

/// A decoded proof's stream is at most a sixteenth of its bytes.
let stream_bound (b: W.bytes)
  : Lemma (match W.from_bytes b with Some pf -> Seq.length pf.W.stream <= Seq.length b / 16 | None -> True)
  = W.read_proof_c b;
    if 4 > Seq.length b then ()
    else begin
      let l = W.u32_at b 0 in
      if 4 + 8 * (2 * l) + 4 > Seq.length b then ()
      else begin
        sixteenth l (Seq.length b)
      end
    end

/// {2 The IV's words}

let le_step (d: Seq.seq U8.t) (o k: nat)
  : Lemma (requires o + k + 1 <= Seq.length d /\ k < 8)
          (ensures le_val d o (k + 1) == le_val d o k + U8.v (Seq.index d (o + k)) * pow2 (8 * k) /\
                   le_val d o (k + 1) < pow2 64 /\ U8.v (Seq.index d (o + k)) * pow2 (8 * k) < pow2 64)
  = le_val_lt d o (k + 1);
    FStar.Math.Lemmas.pow2_le_compat 64 (8 * (k + 1))

#push-options "--z3rlimit 60"
/// Word `i` of the digest: bytes `8i` to `8i + 7`, little-endian.
fn load_word (d: A.array U8.t) (o: SZ.t) (#p: perm) (#vd: erased (Seq.seq U8.t))
requires A.pts_to d #p vd ** pure (SZ.v o + 8 <= Seq.length vd)
returns w: U64.t
ensures A.pts_to d #p vd ** pure (SZ.v o + 8 <= Seq.length vd /\ U64.v w == le_val vd (SZ.v o) 8)
{
  A.pts_to_len d;
  let mut acc = 0uL;
  let mut k = 0ul;
  while (let vk = !k; U32.lt vk 8ul)
  invariant exists* (vk: U32.t) (va: U64.t).
    R.pts_to k vk ** R.pts_to acc va ** A.pts_to d #p vd **
    pure (U32.v vk <= 8 /\ U64.v va == le_val vd (SZ.v o) (U32.v vk))
  decreases (8 - U32.v (!k))
  {
    let vk = !k;
    let b = A.(d.(SZ.add o (SZ.uint32_to_sizet vk)));
    le_step vd (SZ.v o) (U32.v vk);
    let b64 = FStar.Int.Cast.uint8_to_uint64 b;
    FStar.UInt.shift_left_value_lemma #64 (U64.v b64) (8 * U32.v vk);
    FStar.Math.Lemmas.small_mod (U64.v b64 * pow2 (8 * U32.v vk)) (pow2 64);
    let sh = U64.shift_left b64 (U32.mul 8ul vk);
    let va = !acc;
    acc := U64.add va sh;
    k := U32.add vk 1ul;
  };
  !acc
}
#pop-options

#push-options "--z3rlimit 60"
/// The digest's four words into `out`.
fn digest_words_impl (d: A.array U8.t) (out: A.array U64.t) (#p: perm) (#vd: erased (Seq.seq U8.t))
                     (#vout: erased (Seq.seq U64.t))
requires A.pts_to d #p vd ** A.pts_to out vout ** pure (Seq.length vd == 32 /\ Seq.length vout == 4)
ensures exists* vout'. A.pts_to d #p vd ** A.pts_to out vout' **
  pure (Seq.length vd == 32 /\ vout' == digest_words vd)
{
  let w0 = load_word d 0sz;
  let w1 = load_word d 8sz;
  let w2 = load_word d 16sz;
  let w3 = load_word d 24sz;
  A.(out.(0sz) <- w0);
  A.(out.(1sz) <- w1);
  A.(out.(2sz) <- w2);
  A.(out.(3sz) <- w3);
  with v1. assert (A.pts_to out v1);
  assert (pure (Seq.equal v1 (digest_words vd)));
  ()
}
#pop-options

/// {2 The buffers}

/// Every array the verifier uses: the decoded proof and the decoder's scratch, the world's arrays, the IV's, the
/// layout's, the out-of-domain point, the claims, and each step's scratch. The caller allocates them (`vscr`).
noeq type vbufs = {
  strm: A.array e;
  cap: SZ.t;
  pm: A.array U32.t;
  widx: A.array U64.t;
  lv: A.array U64.t;
  sbb: A.array U8.t;
  pos: A.array U64.t;
  leaves: A.array U64.t;
  lvl: A.array U64.t;
  ck: A.array U64.t;
  nk: A.array U64.t;
  pk: A.array U64.t;
  nh: A.array U8.t;
  phh: A.array U8.t;
  sh: A.array U8.t;
  paths: A.array U8.t;
  dpair: A.array U8.t;
  dnode: A.array U8.t;
  dbuf2: A.array U8.t;
  st: A.array S64.t;
  meta: A.array U64.t;
  rb: A.array U8.t;
  rh: A.array U64.t;
  rw: A.array U64.t;
  pair: A.array e;
  wwords: A.array U64.t;
  dbuf: A.array U8.t;
  node: A.array U8.t;
  buf: A.array U8.t;
  ivout: A.array U8.t;
  ivbuf: A.array U8.t;
  ivw: A.array U64.t;
  ann: A.array e;
  heights: A.array U32.t;
  rows: A.array U64.t;
  kap: A.array U32.t;
  lsz: A.array U32.t;
  loff: A.array U64.t;
  com: A.array bool;
  vars: A.array U32.t;
  lidx: A.array U64.t;
  z: A.array e;
  s: store;
  wb: wbuf;
  kb: kbufs;
  pb: pbufs;
  bb: bbufs;
}

/// The arrays' sizes, for a bytecode of `len` words.
let vscr (b: vbufs) (len: nat) : slprop =
  exists* (vstrm: Seq.seq e) (vpm: Seq.seq U32.t) (vidx vlv: Seq.seq U64.t) (vsb: Seq.seq U8.t)
          (v1 v2 v3 v4 v5 v6: Seq.seq U64.t) (v7 v8 v9 v10 v11 v12 v13: Seq.seq U8.t)
          (vst: Seq.seq S64.t) (vmeta: Seq.seq U64.t) (vrb: Seq.seq U8.t) (vrh vrw: Seq.seq U64.t) (vpair: Seq.seq e)
          (vww: Seq.seq U64.t) (vdb vnode vbuf vivo vivb: Seq.seq U8.t) (vivw: Seq.seq U64.t) (vann: Seq.seq e)
          (vh: Seq.seq U32.t) (vr: Seq.seq U64.t) (vk vls: Seq.seq U32.t) (vlo: Seq.seq U64.t) (vc: Seq.seq bool)
          (vv: Seq.seq U32.t) (vi: Seq.seq U64.t) (vz: Seq.seq e) (vcv vcp: Seq.seq e) (vcl vcvc: Seq.seq U32.t)
          (vci: Seq.seq U64.t).
    A.pts_to b.strm vstrm ** A.pts_to b.pm vpm ** A.pts_to b.widx vidx ** A.pts_to b.lv vlv ** A.pts_to b.sbb vsb **
    A.pts_to b.pos v1 ** A.pts_to b.leaves v2 ** A.pts_to b.lvl v3 ** A.pts_to b.ck v4 ** A.pts_to b.nk v5 **
    A.pts_to b.pk v6 ** A.pts_to b.nh v7 ** A.pts_to b.phh v8 ** A.pts_to b.sh v9 ** A.pts_to b.paths v10 **
    A.pts_to b.dpair v11 ** A.pts_to b.dnode v12 ** A.pts_to b.dbuf2 v13 **
    A.pts_to b.st vst ** A.pts_to b.meta vmeta ** A.pts_to b.rb vrb ** A.pts_to b.rh vrh ** A.pts_to b.rw vrw **
    A.pts_to b.pair vpair ** A.pts_to b.wwords vww ** A.pts_to b.dbuf vdb ** A.pts_to b.node vnode **
    A.pts_to b.buf vbuf ** A.pts_to b.ivout vivo ** A.pts_to b.ivbuf vivb ** A.pts_to b.ivw vivw **
    A.pts_to b.ann vann ** A.pts_to b.heights vh ** A.pts_to b.rows vr ** A.pts_to b.kap vk ** A.pts_to b.lsz vls **
    A.pts_to b.loff vlo ** A.pts_to b.com vc ** A.pts_to b.vars vv ** A.pts_to b.lidx vi ** A.pts_to b.z vz **
    A.pts_to b.s.cv vcv ** A.pts_to b.s.cp vcp ** A.pts_to b.s.cl vcl ** A.pts_to b.s.cvc vcvc **
    A.pts_to b.s.ci vci **
    wscr b.wb ** kscr b.kb ** pscr b.pb ** bscr b.bb len **
    pure (Seq.length vstrm == SZ.v b.cap /\ Seq.length vpm == 48 /\ Seq.length vidx == 2048 /\
          Seq.length vlv == 131072 /\ Seq.length vsb == 2097152 /\
          WI.scratch_lens v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 /\
          Seq.length vst == 25 /\ Seq.length vmeta == 4 /\ Seq.length vrb == 256 /\ Seq.length vrh == 8 /\
          Seq.length vrw == 8 /\ Seq.length vpair == 2 /\ Seq.length vww == 4 /\ Seq.length vdb == 32 /\
          Seq.length vnode == 32 /\ Seq.length vbuf == 512 /\ Seq.length vivo == 32 /\
          Seq.length vivb == 9 + 8 * len /\ Seq.length vivw == 4 /\ Seq.length vann == 8 /\ Seq.length vh == 6 /\
          Seq.length vr == 6 /\ Seq.length vk == 158 /\ Seq.length vls == 158 /\ Seq.length vlo == 158 /\
          Seq.length vc == 158 /\ Seq.length vv == 158 /\ Seq.length vi == 158 /\ Seq.length vz == 32 /\
          store_lens vcv vcp vcl vcvc vci)

/// {2 The verifier}

let world_start (vb: Seq.seq k) (pub: Seq.lseq U64.t 4) (pf: W.proof) (vst: Seq.seq S64.t) (vmeta: Seq.seq U64.t)
                (vs: Seq.seq e) (vrb: Seq.seq U8.t) (vrh vrw: Seq.seq U64.t)
  : Lemma (requires T.sponge_rep vst vmeta (seed vb pub) /\ vs == pf.W.stream)
          (ensures T.pstate_rep vst vmeta vs 0 (s0_of vb pub pf) /\ O.roots_rep vrb vrh vrw 0 Seq.empty)
  = assert (Seq.equal (Seq.slice vs 0 (Seq.length vs)) vs)

/// The decoded proof, once `decode` accepted.
let decoded (vw: W.bytes) : W.proof = match W.from_bytes vw with Some pf -> pf | None -> { W.stream = Seq.empty; W.openings = Seq.empty }

#push-options "--z3rlimit 400 --fuel 1 --ifuel 1"
/// The leanVM verifier: accepts exactly when `verify_bytes bytecode public_input wire` does. `vb.cap`, the decoded
/// stream's room, must be at least a sixteenth of the wire's length, so that no proof is refused for its size.
fn verify (vb: vbufs) (bc: A.array U64.t) (len: SZ.t) (pub: A.array U64.t) (wire: A.array U8.t) (wlen: SZ.t)
          (#pb: perm) (#vbc: erased (Seq.seq U64.t)) (#pp: perm) (#vpub: erased (Seq.seq U64.t))
          (#pw: perm) (#vwire: erased (Seq.seq U8.t))
requires vscr vb (SZ.v len) ** A.pts_to bc #pb vbc ** A.pts_to pub #pp vpub ** A.pts_to wire #pw vwire **
         pure (SZ.v len == Seq.length vbc /\ Seq.length vbc < pow2 64 /\ SZ.fits (9 + 8 * SZ.v len) /\
               Seq.length vpub == 4 /\ SZ.v wlen == Seq.length vwire /\ SZ.v wlen < pow2 64 /\
               SZ.v wlen / 16 <= SZ.v vb.cap)
returns ok: bool
ensures vscr vb (SZ.v len) ** A.pts_to bc #pb vbc ** A.pts_to pub #pp vpub ** A.pts_to wire #pw vwire **
        pure (Seq.length vpub == 4 /\ ok == verify_bytes vbc vpub vwire)
{
  unfold (vscr vb (SZ.v len));
  stream_bound vwire;
  let mut slen = 0sz;
  let mut nph = 0sz;
  let okd = WI.decode wlen wire vb.cap vb.strm vb.pm vb.widx vb.lv vb.sbb slen nph vb.pos vb.leaves vb.lvl vb.ck
              vb.nk vb.pk vb.nh vb.phh vb.sh vb.paths vb.dpair vb.dnode vb.dbuf2;
  if (not okd) {
    fold (vscr vb (SZ.v len));
    false
  } else {
    let pf : erased W.proof = hide (decoded vwire);
    BI.fiat_shamir_iv_impl vb.ivout vb.ivbuf bc len;
    digest_words_impl vb.ivout vb.ivw;
    T.init vb.st vb.meta vb.ivw pub;
    with vst0 vmeta0. assert (A.pts_to vb.st vst0 ** A.pts_to vb.meta vmeta0);
    let sl = !slen;
    let np = !nph;
    with vstrm1 vpm1 vidx1 vlv1 vsb1.
      assert (A.pts_to vb.strm vstrm1 ** A.pts_to vb.pm vpm1 ** A.pts_to vb.widx vidx1 ** A.pts_to vb.lv vlv1 **
              A.pts_to vb.sbb vsb1);
    A.pts_to_len vb.strm;
    let strm = Sub.sub vb.strm 0sz sl;
    let pd : erased pdata = hide ({ vs = Seq.slice vstrm1 0 (SZ.v sl); vpm = vpm1; vi = vidx1; vl = vlv1; vsb = vsb1 });
    with vrb0 vrh0 vrw0. assert (A.pts_to vb.rb vrb0 ** A.pts_to vb.rh vrh0 ** A.pts_to vb.rw vrw0);
    world_start vbc vpub pf vst0 vmeta0 (Seq.slice vstrm1 0 (SZ.v sl)) vrb0 vrh0 vrw0;
    let mut off = 0sz;
    let mut nr = 0sz;
    let mut cur = 0sz;
    A.pts_to_len vb.st;
    A.pts_to_len vb.meta;
    A.pts_to_len vb.rb;
    A.pts_to_len vb.rh;
    A.pts_to_len vb.rw;
    A.pts_to_len vb.pair;
    A.pts_to_len vb.wwords;
    A.pts_to_len vb.dbuf;
    A.pts_to_len vb.node;
    A.pts_to_len vb.buf;
    A.pts_to_len strm;
    let w = Mkwarr vb.st vb.meta strm sl off vb.rb vb.rh vb.rw nr 8sz vb.pm vb.widx vb.lv vb.sbb np cur vb.pair
                   vb.wwords vb.dbuf vb.node vb.buf;
    rewrite each vb.st as w.st, vb.meta as w.meta, strm as w.strm, off as w.off, vb.rb as w.rb, vb.rh as w.rh,
      vb.rw as w.rw, nr as w.nr, vb.pm as w.pm, vb.widx as w.idx, vb.lv as w.lv, vb.sbb as w.sb, cur as w.cur,
      vb.pair as w.pair, vb.wwords as w.words, vb.dbuf as w.dbuf, vb.node as w.node, vb.buf as w.buf;
    fold (world w pd (Some (s0_of vbc vpub pf)));
    let r = sizes_impl w vb.ann vb.heights vb.rows vb.kap vb.lsz vb.loff vb.com vb.vars vb.lidx bc len;
    top_eq vbc vpub pf;
    with vr1. assert (A.pts_to vb.rows vr1);
    if (not r.sok) {
      with o'. assert (world w pd o');
      unfold (world w pd o');
      rewrite each w.st as vb.st, w.meta as vb.meta, w.strm as strm, w.off as off, w.rb as vb.rb, w.rh as vb.rh,
        w.rw as vb.rw, w.nr as nr, w.pm as vb.pm, w.idx as vb.widx, w.lv as vb.lv, w.sb as vb.sbb, w.cur as cur,
        w.pair as vb.pair, w.words as vb.wwords, w.dbuf as vb.dbuf, w.node as vb.node, w.buf as vb.buf;
      A.pts_to_len vb.st;
      A.pts_to_len vb.meta;
      A.pts_to_len vb.rb;
      A.pts_to_len vb.rh;
      A.pts_to_len vb.rw;
      A.pts_to_len vb.pair;
      A.pts_to_len vb.wwords;
      A.pts_to_len vb.dbuf;
      A.pts_to_len vb.node;
      A.pts_to_len vb.buf;
      A.pts_to_len strm;
      Sub.unsub vb.strm 0 (SZ.v sl) strm;
      fold (vscr vb (SZ.v len));
      false
    } else {
      with o1. assert (world w pd o1);
      rate_le vbc (s0_of vbc vpub pf) (blay vbc (U32.v r.slm) vr1, U32.v r.srate) (Some?.v o1);
      let mut target = zero;
      let res = front_impl w vb.wb vb.kb vb.pb vb.bb vb.s vb.com vb.vars vb.lidx vb.heights vb.rows bc len r.slm r.slb
                  (SZ.uint32_to_sizet r.ssl) (SZ.uint32_to_sizet r.srate) vb.z target pub
                  #_ #_ #(blay vbc (U32.v r.slm) vr1);
      with o'. assert (world w pd o');
      unfold (world w pd o');
      rewrite each w.st as vb.st, w.meta as vb.meta, w.strm as strm, w.off as off, w.rb as vb.rb, w.rh as vb.rh,
        w.rw as vb.rw, w.nr as nr, w.pm as vb.pm, w.idx as vb.widx, w.lv as vb.lv, w.sb as vb.sbb, w.cur as cur,
        w.pair as vb.pair, w.words as vb.wwords, w.dbuf as vb.dbuf, w.node as vb.node, w.buf as vb.buf;
      A.pts_to_len vb.st;
      A.pts_to_len vb.meta;
      A.pts_to_len vb.rb;
      A.pts_to_len vb.rh;
      A.pts_to_len vb.rw;
      A.pts_to_len vb.pair;
      A.pts_to_len vb.wwords;
      A.pts_to_len vb.dbuf;
      A.pts_to_len vb.node;
      A.pts_to_len vb.buf;
      A.pts_to_len strm;
      Sub.unsub vb.strm 0 (SZ.v sl) strm;
      fold (vscr vb (SZ.v len));
      res
    }
  }
}
#pop-options
