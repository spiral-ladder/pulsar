module LeanVm.KeccakGkr.Steps

/// The parts of `verifyKeccak` after the first claim, each proved against `run` of its program: the twelve layers
/// (`keccak_layers`), the committed outputs' opening (`output_opening`) and the committed inputs' opening
/// (`input_opening`).

#lang-pulse

open Pulse.Lib.Pervasives
open LeanVm.Field
open LeanVm.Spec.Program
open LeanVm.Spec.Sumcheck
open LeanVm.Spec.RingSwitch
open LeanVm.Spec.Multilinear
open LeanVm.Spec.KeccakGkr
open LeanVm.Whir.World
open LeanVm.Bus.Steps
open LeanVm.KeccakGkr.Kernels
open LeanVm.KeccakGkr.Unfold
open LeanVm.KeccakGkr.Layer
open LeanVm.KeccakGkr.Open

module A = Pulse.Lib.Array
module SZ = FStar.SizeT
module Seq = FStar.Seq
module R = Pulse.Lib.Reference
module SC = LeanVm.Sumcheck
module MI = LeanVm.Multilinear
module Ly = LeanVm.Spec.Layout
module W = LeanVm.Wire

/// {2 The layers}

/// Where the loop stands: on success so far, the layers from `i` on run from the world's state on the claim in
/// memory exactly as all twelve run from the start.
let layers_inv (log_steps: nat) (c0: keccak_claim) (s0: pstate) (ok: bool) (i: nat) (c: keccak_claim)
               (o: option pstate) (nr: nat) : prop =
  (ok ==> Some? o /\ nroots o == nr /\
          run (keccak_layers log_steps (range_upto 0 keccak_depth) c0) s0 ==
          run (keccak_layers log_steps (range_upto i keccak_depth) c) (Some?.v o)) /\
  (not ok ==> run (keccak_layers log_steps (range_upto 0 keccak_depth) c0) s0 == None)

let layers_step (log_steps: nat) (c0: keccak_claim) (s0: pstate) (i: nat) (c: keccak_claim) (s: pstate)
                (ok: bool) (c': keccak_claim) (o': option pstate) (nr: nat)
  : Lemma (requires i < 12 /\ run (keccak_layers log_steps (range_upto 0 keccak_depth) c0) s0 ==
                    run (keccak_layers log_steps (range_upto i keccak_depth) c) s /\
                    ran_to (verify_keccak_layer log_steps i c) s ok c' o' /\ (ok ==> nroots o' == nr))
          (ensures layers_inv log_steps c0 s0 ok (if ok then i + 1 else i) c' o' nr)
  = keccak_constants ();
    run_layers_step log_steps i c s

let layers_end (log_steps: nat) (c0: keccak_claim) (s0: pstate) (ok: bool) (i: nat) (c: keccak_claim)
               (o: option pstate) (nr: nat)
  : Lemma (requires layers_inv log_steps c0 s0 ok i c o nr /\ (ok ==> i == 12))
          (ensures ran_to (keccak_layers log_steps (range_upto 0 keccak_depth) c0) s0 ok c o)
  = keccak_constants ();
    if ok then run_layers_done log_steps c (Some?.v o)

#push-options "--z3rlimit 100 --fuel 1 --ifuel 1"
/// `keccakLayers log_steps (List.range 12)` on the claim in `value`, `mu`, `pt`, `cw`; the last claim is left there.
fn layers_impl (w: warr) (lb: lbuf) (mu pt cw npt: A.array e) (log_steps np: SZ.t) (value: e)
               (#pd: erased pdata) (#o: erased (option pstate)) (#vmu #vpt #vw #vnpt: erased (Seq.seq e))
requires world w pd o ** A.pts_to mu vmu ** A.pts_to pt vpt ** A.pts_to cw vw ** A.pts_to npt vnpt **
         lscratch lb (SZ.v np) **
         pure (Some? o /\ 4 <= SZ.v log_steps /\ SZ.v log_steps <= 30 /\ SZ.v np == SZ.v log_steps - 3 /\
               Seq.length vmu == 16 /\ Seq.length vpt == SZ.v np /\ Seq.length vw == 1600 /\
               Seq.length vnpt == SZ.v np)
returns r: SC.result
ensures exists* o' vmu' vpt' vw' vnpt'. world w pd o' ** A.pts_to mu vmu' ** A.pts_to pt vpt' ** A.pts_to cw vw' **
  A.pts_to npt vnpt' ** lscratch lb (SZ.v np) **
  pure (Some? o /\ Seq.length vmu' == 16 /\ Seq.length vpt' == SZ.v np /\ Seq.length vw' == 1600 /\
        Seq.length vnpt' == SZ.v np /\
        ran_to (keccak_layers (SZ.v log_steps) (range_upto 0 keccak_depth) (claim_of value vmu vpt vw)) (Some?.v o)
               r.ok (claim_of r.value vmu' vpt' vw') o' /\
        (r.ok ==> nroots o' == nroots o))
{
  let s0 : erased pstate = hide (Some?.v (reveal o));
  let c0 : erased keccak_claim = hide (claim_of value vmu vpt vw);
  let nr : erased nat = hide (nroots o);
  let mut i = 0sz;
  let mut ok = true;
  let mut v = value;
  while (let vok = !ok; let vi = !i; vok && SZ.lt vi 12sz)
  invariant exists* (vok: bool) (vi: SZ.t) (vv: e) (o1: option pstate) (vmu1 vpt1 vw1 vnpt1: Seq.seq e).
    R.pts_to ok vok ** R.pts_to i vi ** R.pts_to v vv ** world w pd o1 **
    A.pts_to mu vmu1 ** A.pts_to pt vpt1 ** A.pts_to cw vw1 ** A.pts_to npt vnpt1 ** lscratch lb (SZ.v np) **
    pure (SZ.v vi <= 12 /\ Seq.length vmu1 == 16 /\ Seq.length vpt1 == SZ.v np /\ Seq.length vw1 == 1600 /\
          Seq.length vnpt1 == SZ.v np /\
          layers_inv (SZ.v log_steps) c0 s0 vok (SZ.v vi) (claim_of vv vmu1 vpt1 vw1) o1 nr)
  decreases (12 - SZ.v (!i) + (if !ok then 1 else 0))
  {
    let vi = !i;
    let vv = !v;
    with o1 vmu1 vpt1 vw1. assert (world w pd o1 ** A.pts_to mu vmu1 ** A.pts_to pt vpt1 ** A.pts_to cw vw1);
    let r = layer_impl w lb mu pt cw npt log_steps vi np vv;
    with o2 vmu2 vpt2 vw2. assert (world w pd o2 ** A.pts_to mu vmu2 ** A.pts_to pt vpt2 ** A.pts_to cw vw2);
    layers_step (SZ.v log_steps) c0 s0 (SZ.v vi) (claim_of vv vmu1 vpt1 vw1) (Some?.v o1) r.ok
      (claim_of r.value vmu2 vpt2 vw2) o2 nr;
    if (r.ok) {
      v := r.value;
      i := SZ.add vi 1sz;
    } else {
      ok := false;
    }
  };
  let vok = !ok;
  let vv = !v;
  with vi o1 vmu1 vpt1 vw1. assert (R.pts_to i vi ** world w pd o1 ** A.pts_to mu vmu1 ** A.pts_to pt vpt1 ** A.pts_to cw vw1);
  layers_end (SZ.v log_steps) c0 s0 vok (SZ.v vi) (claim_of vv vmu1 vpt1 vw1) o1 nr;
  SC.Mkresult vok vv
}
#pop-options

/// {2 The committed outputs}

/// The column claim on `q_keccak` the outputs leave, at the point in memory.
let out_claim (vop: Seq.seq e) (word: e) : Seq.seq column_claim =
  Seq.create 1 ({ column = qkeccak; point = vop; value = word } <: column_claim)

let out_point_eq (inst slot vop: Seq.seq e) (word: e)
  : Lemma (requires 4 <= Seq.length inst /\ Seq.length vop == Seq.length inst + Seq.length slot /\
                    Seq.slice vop 0 (Seq.length inst) == inst /\
                    Seq.slice vop (Seq.length inst) (Seq.length vop) == slot)
          (ensures output_claim inst slot word == out_claim vop word)
  = assert (Seq.equal vop (Seq.append (take inst 4) (Seq.append (drop inst 4) slot)))

/// The segments' weights of a claim from its last point coordinate.
let segs_claim (log_steps: nat) (c: keccak_claim) (r: e)
  : Lemma (requires 4 <= log_steps /\ Seq.length c.point == log_steps - 3 /\ Seq.index c.point (log_steps - 4) == r)
          (ensures get_d (segs_of_claim log_steps c) 0 == emul one (eadd one r) /\
                   get_d (segs_of_claim log_steps c) 1 == emul one r)
  = segs_of c.point (log_steps - 4)

/// What the output opening returns: whether it ran, and the word.
type wres = { wok: bool; wword: e }

inline_for_extraction
let fail_w : wres = Mkwres false zero

#push-options "--z3rlimit 200 --fuel 1 --ifuel 1"
/// `output_opening log_steps inst first committed`, `first`'s weights in `fw` and its segment coordinate `seg`; the
/// claim's point (`inst ++ slot`) into `outp`, the word returned.
fn output_impl (w: warr) (ob: obuf) (fw inst outp: A.array e) (log_steps: SZ.t) (seg committed: e)
               (first: erased keccak_claim)
               (#pd: erased pdata) (#o: erased (option pstate)) (#pf #pi: perm)
               (#vfw #vinst #vop #vt #vslot: erased (Seq.seq e))
requires world w pd o ** A.pts_to ob.tab vt ** A.pts_to ob.slot vslot ** oscratch ob ** A.pts_to fw #pf vfw **
         A.pts_to inst #pi vinst ** A.pts_to outp vop **
         pure (Some? o /\ 4 <= SZ.v log_steps /\ SZ.v log_steps <= 30 /\ Seq.length vt == 4096 /\
               Seq.length vslot == 6 /\ Seq.length vfw == 1600 /\ Seq.length vinst == SZ.v log_steps /\
               Seq.length vop == SZ.v log_steps + 6 /\ (reveal first).weights == reveal vfw /\
               Seq.length (reveal first).point == SZ.v log_steps - 3 /\
               Seq.index (reveal first).point (SZ.v log_steps - 4) == seg)
returns r: wres
ensures exists* o' vt' vslot' vop'. world w pd o' ** A.pts_to ob.tab vt' ** A.pts_to ob.slot vslot' ** oscratch ob **
  A.pts_to fw #pf vfw ** A.pts_to inst #pi vinst ** A.pts_to outp vop' **
  pure (Some? o /\ Seq.length vt' == 4096 /\ Seq.length vslot' == 6 /\ Seq.length vop' == SZ.v log_steps + 6 /\
        ran_to (output_opening (SZ.v log_steps) vinst first committed) (Some?.v o) r.wok (out_claim vop' r.wword) o' /\
        (r.wok ==> nroots o' == nroots o))
{
  let s : erased pstate = hide (Some?.v (reveal o));
  run_output_opening (SZ.v log_steps) vinst first committed s;
  segs_claim (SZ.v log_steps) first seg;
  let seg0 = emul one (eadd one seg);
  let seg1 = emul one seg;
  let r = open_impl w ob fw seg0 seg1 1sz 1sz committed (SZ.v log_steps) first;
  if (not r.ok) {
    fail_w
  } else {
    with vt1 vslot1. assert (A.pts_to ob.tab vt1 ** A.pts_to ob.slot vslot1);
    let rw = w_read1 w;
    if (not rw.rok) {
      fail_w
    } else {
      A.pts_to_len ob.tab;
      let row0 = A.(ob.tab.(0sz));
      if (not (e_eq (emul row0 rw.rval) r.value)) {
        fail_w
      } else {
        A.pts_to_len inst;
        A.pts_to_len outp;
        A.pts_to_len ob.slot;
        W.copy_into outp 0sz inst 0sz log_steps;
        W.copy_into outp log_steps ob.slot 0sz 6sz;
        with vop1. assert (A.pts_to outp vop1);
        assert (pure (Seq.equal (Seq.slice vinst 0 (SZ.v log_steps)) vinst));
        assert (pure (Seq.equal (Seq.slice vslot1 0 6) vslot1));
        assert (pure (Seq.equal (Seq.slice vop1 0 (SZ.v log_steps)) vinst));
        out_point_eq vinst vslot1 vop1 rw.rval;
        Mkwres true rw.rval
      }
    }
  }
}
#pop-options

/// {2 The committed inputs}

/// The scratch of the input opening: the claim's instance weights' copy (16), the low point (4), its flags (4, all
/// clear) and unused factors (4).
noeq type ibuf = {
  m16: A.array e;
  low: A.array e;
  ifl: A.array bool;
  ivl: A.array e;
}

let iscratch (b: ibuf) : slprop =
  exists* (vm: Seq.seq e) (vlow: Seq.seq e) (vfl: Seq.seq bool) (vvl: Seq.seq e).
    A.pts_to b.m16 vm ** A.pts_to b.low vlow ** A.pts_to b.ifl vfl ** A.pts_to b.ivl vvl **
    pure (Seq.length vm == 16 /\ Seq.length vlow == 4 /\ Seq.length vfl == 4 /\
          (forall (i: nat). i < 4 ==> Seq.index vfl i == false) /\ Seq.length vvl == 4)

/// Three copies into `vc`: `vlow` at 0, the point's first `pb` at 4, the slot at `4 + pb`.
let in_point_eq (va vb vc vlow vpt vslot: Seq.seq e) (pb: nat)
  : Lemma (requires Seq.length vlow == 4 /\ Seq.length vpt == pb + 1 /\ Seq.length vslot == 6 /\
                    Seq.length va == pb + 10 /\ Seq.length vb == pb + 10 /\ Seq.length vc == pb + 10 /\
                    Seq.slice va 0 4 == Seq.slice vlow 0 4 /\
                    Seq.slice vb 4 (4 + pb) == Seq.slice vpt 0 pb /\
                    (forall (i: nat). i < pb + 10 /\ (i < 4 \/ 4 + pb <= i) ==> Seq.index vb i == Seq.index va i) /\
                    Seq.slice vc (4 + pb) (10 + pb) == Seq.slice vslot 0 6 /\
                    (forall (i: nat). i < pb + 10 /\ (i < 4 + pb \/ 10 + pb <= i) ==> Seq.index vc i == Seq.index vb i))
          (ensures vc == Seq.append vlow (Seq.append (take vpt pb) vslot))
  = let aux (i: nat { i < pb + 10 })
      : Lemma (Seq.index vc i == Seq.index (Seq.append vlow (Seq.append (take vpt pb) vslot)) i)
      = if i < 4 then assert (Seq.index (Seq.slice va 0 4) i == Seq.index (Seq.slice vlow 0 4) i)
        else if i < 4 + pb then assert (Seq.index (Seq.slice vb 4 (4 + pb)) (i - 4) == Seq.index (Seq.slice vpt 0 pb) (i - 4))
        else assert (Seq.index (Seq.slice vc (4 + pb) (10 + pb)) (i - 4 - pb) == Seq.index (Seq.slice vslot 0 6) (i - 4 - pb))
    in
    FStar.Classical.forall_intro aux;
    assert (Seq.equal vc (Seq.append vlow (Seq.append (take vpt pb) vslot)))

let dot_row (vt vsl: Seq.seq e)
  : Lemma (requires Seq.length vt == 4096 /\ Seq.length vsl == 64)
          (ensures dot_n vt vsl 64 == dot (Seq.slice vt 0 64) vsl)
  = dot_n_prefix vt (Seq.slice vt 0 64) vsl 64

#push-options "--z3rlimit 200 --fuel 1 --ifuel 1"
/// `input_opening log_steps c outputs` on the claim in `value`, `mu`, `pt`, `cw`: the input point into `inp`, the
/// slices into `sl`.
fn input_impl (w: warr) (ob: obuf) (ib: ibuf) (mu pt cw inp sl: A.array e) (log_steps np: SZ.t) (value: e)
              (outputs: erased (Seq.seq column_claim))
              (#pd: erased pdata) (#o: erased (option pstate))
              (#vmu #vpt #vw #vt #vslot #vip #vsl: erased (Seq.seq e))
requires world w pd o ** A.pts_to ob.tab vt ** A.pts_to ob.slot vslot ** oscratch ob ** iscratch ib **
         A.pts_to mu vmu ** A.pts_to pt vpt ** A.pts_to cw vw ** A.pts_to inp vip ** A.pts_to sl vsl **
         pure (Some? o /\ 4 <= SZ.v log_steps /\ SZ.v log_steps <= 30 /\ SZ.v np == SZ.v log_steps - 3 /\
               Seq.length vt == 4096 /\ Seq.length vslot == 6 /\ Seq.length vmu == 16 /\
               Seq.length vpt == SZ.v np /\ Seq.length vw == 1600 /\ Seq.length vip == SZ.v log_steps + 6 /\
               Seq.length vsl == 64)
returns ok: bool
ensures exists* o' vt' vslot' vip' vsl'. world w pd o' ** A.pts_to ob.tab vt' ** A.pts_to ob.slot vslot' **
  oscratch ob ** iscratch ib ** A.pts_to mu vmu ** A.pts_to pt vpt ** A.pts_to cw vw ** A.pts_to inp vip' **
  A.pts_to sl vsl' **
  pure (Some? o /\ Seq.length vt' == 4096 /\ Seq.length vslot' == 6 /\ Seq.length vip' == SZ.v log_steps + 6 /\
        Seq.length vsl' == 64 /\
        ran_to (input_opening (SZ.v log_steps) (claim_of value vmu vpt vw) outputs) (Some?.v o) ok
               (reveal outputs, vip', vsl') o' /\
        (ok ==> nroots o' == nroots o))
{
  let s : erased pstate = hide (Some?.v (reveal o));
  let c : erased keccak_claim = hide (claim_of value vmu vpt vw);
  run_input_opening (SZ.v log_steps) c outputs s;
  unfold (iscratch ib);
  A.pts_to_len ib.low;
  A.pts_to_len ib.ifl;
  A.pts_to_len ib.ivl;
  let r1 = w_sumcheck_plain w value 3sz ib.ifl ib.ivl 4sz ib.low;
  if (not r1.ok) {
    fold (iscratch ib);
    false
  } else {
    with vlow. assert (A.pts_to ib.low vlow);
    A.pts_to_len pt;
    let pb = SZ.sub log_steps 4sz;
    let rs = A.(pt.(pb));
    segs_claim (SZ.v log_steps) c rs;
    let seg0 = emul one (eadd one rs);
    let seg1 = emul one rs;
    let r2 = open_impl w ob cw seg0 seg1 0sz 2sz r1.value (SZ.v log_steps) c;
    if (not r2.ok) {
      fold (iscratch ib);
      false
    } else {
      with vt2 vslot2. assert (A.pts_to ob.tab vt2 ** A.pts_to ob.slot vslot2);
      A.pts_to_len sl;
      let ok3 = w_read w sl 0sz 64sz;
      if (not ok3) {
        fold (iscratch ib);
        false
      } else {
        with vsl3. assert (A.pts_to sl vsl3);
        full_slice vsl3 64;
        A.pts_to_len ib.m16;
        A.pts_to_len mu;
        W.copy_into ib.m16 0sz mu 0sz 16sz;
        with vm. assert (A.pts_to ib.m16 vm);
        full_slice vm 16;
        full_slice vmu 16;
        assert_norm (pow2 4 == 16);
        let m = MI.multilinear_eval_impl ib.m16 16sz ib.low 4sz;
        A.pts_to_len ib.m16;
        A.pts_to_len ob.tab;
        let d = MI.dot_impl ob.tab sl 64sz;
        dot_row vt2 vsl3;
        if (not (e_eq (emul m d) r2.value)) {
          fold (iscratch ib);
          false
        } else {
          A.pts_to_len inp;
          A.pts_to_len ob.slot;
          W.copy_into inp 0sz ib.low 0sz 4sz;
          with vipa. assert (A.pts_to inp vipa);
          W.copy_into inp 4sz pt 0sz pb;
          with vipb. assert (A.pts_to inp vipb);
          W.copy_into inp (SZ.add 4sz pb) ob.slot 0sz 6sz;
          with vip1. assert (A.pts_to inp vip1);
          in_point_eq vipa vipb vip1 vlow vpt vslot2 (SZ.v pb);
          fold (iscratch ib);
          true
        }
      }
    }
  }
}
#pop-options
