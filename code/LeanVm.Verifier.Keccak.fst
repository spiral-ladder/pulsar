module LeanVm.Verifier.Keccak

/// Steps 5 and 6: the public input's claims (`publicInputPhase`) and the Keccak reduction (`keccakPhase`, the
/// `KECCAK` table's point and output lanes into `LeanVm.KeccakGkr.verify_keccak_impl`), each claim into the store,
/// then the ring switch and the opening (`LeanVm.Verifier.Ring.ring_impl`). Proved against `run` of
/// `LeanVm.Spec.Top.ve5` and `ve6`.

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
open LeanVm.Verifier.Ring

module A = Pulse.Lib.Array
module SZ = FStar.SizeT
module Seq = FStar.Seq
module U32 = FStar.UInt32
module U64 = FStar.UInt64
module R = Pulse.Lib.Reference
module SV = LeanVm.Spec.Verifier
module ML = LeanVm.Spec.Multilinear
module LY = LeanVm.Spec.Layout
module SK = LeanVm.Spec.KeccakGkr
module RS = LeanVm.Spec.RingSwitch
module KG = LeanVm.KeccakGkr
module KL = LeanVm.KeccakGkr.Layer
module KS = LeanVm.KeccakGkr.Steps
module MI = LeanVm.Multilinear
module Sub = Hacl.Impl.Sub

/// The table sumcheck's rows: each table's point and evaluations.
let evals_t : Type = Seq.seq (Seq.seq e & Seq.seq e)

/// {2 The Keccak reduction at the table's height}

#push-options "--z3rlimit 100"
/// `verify_keccak_impl` on scratch sized for the largest height: the claim's point arrays and the pack flags are
/// lent at `log_steps - 3` entries.
fn keccak_full (w: warr) (k: KG.kbuf) (inst output outp inp sl: A.array e) (ls: SZ.t)
               (#pd: erased pdata) (#o: erased (option pstate)) (#pi #po: perm)
               (#vinst #vout #vop #vip #vsl: erased (Seq.seq e))
requires world w pd o ** KG.kscratch k 27 ** A.pts_to inst #pi vinst ** A.pts_to output #po vout **
         A.pts_to outp vop ** A.pts_to inp vip ** A.pts_to sl vsl **
         pure (Some? o /\ 4 <= SZ.v ls /\ SZ.v ls <= 30 /\ Seq.length vinst == SZ.v ls /\ Seq.length vout == 25 /\
               Seq.length vop == SZ.v ls + 6 /\ Seq.length vip == SZ.v ls + 6 /\ Seq.length vsl == 64)
returns r: KG.kres
ensures exists* o' vop' vip' vsl'. world w pd o' ** KG.kscratch k 27 ** A.pts_to inst #pi vinst **
  A.pts_to output #po vout ** A.pts_to outp vop' ** A.pts_to inp vip' ** A.pts_to sl vsl' **
  pure (Some? o /\ Seq.length vop' == SZ.v ls + 6 /\ Seq.length vip' == SZ.v ls + 6 /\ Seq.length vsl' == 64 /\
        ran_to (SK.verify_keccak (SZ.v ls) vinst vout) (Some?.v o) r.KG.kok (KG.result_of vop' vip' vsl' r.KG.kword) o' /\
        (r.KG.kok ==> nroots o' == nroots o))
{
  let np = SZ.sub ls 3sz;
  unfold (KG.kscratch k 27);
  unfold (KL.lscratch k.KG.lb 27);
  A.pts_to_len k.KG.pt;
  A.pts_to_len k.KG.npt;
  A.pts_to_len k.KG.lb.KL.pfl;
  with vpfl. assert (A.pts_to k.KG.lb.KL.pfl vpfl);
  let ptv = Sub.sub k.KG.pt 0sz np;
  let nptv = Sub.sub k.KG.npt 0sz np;
  let pflv = Sub.sub k.KG.lb.KL.pfl 0sz np;
  let lb2 = KL.Mklbuf k.KG.lb.KL.prod pflv k.KG.lb.KL.loc k.KG.lb.KL.lfl k.KG.lb.KL.lvl k.KG.lb.KL.eq k.KG.lb.KL.t
                      k.KG.lb.KL.pw k.KG.lb.KL.nw k.KG.lb.KL.g k.KG.lb.KL.cols;
  let k2 = KG.Mkkbuf lb2 k.KG.ob k.KG.fb k.KG.ib k.KG.mu ptv k.KG.cw nptv k.KG.fw;
  rewrite each k.KG.lb.KL.prod as k2.KG.lb.KL.prod, k.KG.lb.KL.loc as k2.KG.lb.KL.loc,
    k.KG.lb.KL.lfl as k2.KG.lb.KL.lfl, k.KG.lb.KL.lvl as k2.KG.lb.KL.lvl, k.KG.lb.KL.eq as k2.KG.lb.KL.eq,
    k.KG.lb.KL.t as k2.KG.lb.KL.t, k.KG.lb.KL.pw as k2.KG.lb.KL.pw, k.KG.lb.KL.nw as k2.KG.lb.KL.nw,
    k.KG.lb.KL.g as k2.KG.lb.KL.g, k.KG.lb.KL.cols as k2.KG.lb.KL.cols, pflv as k2.KG.lb.KL.pfl;
  fold (KL.lscratch k2.KG.lb (LY.sub (SZ.v ls) 3));
  rewrite each k.KG.ob as k2.KG.ob, k.KG.fb as k2.KG.fb, k.KG.ib as k2.KG.ib, k.KG.mu as k2.KG.mu,
    k.KG.cw as k2.KG.cw, k.KG.fw as k2.KG.fw, ptv as k2.KG.pt, nptv as k2.KG.npt;
  fold (KG.kscratch k2 (LY.sub (SZ.v ls) 3));
  let r = KG.verify_keccak_impl w k2 inst output outp inp sl ls;
  unfold (KG.kscratch k2 (LY.sub (SZ.v ls) 3));
  unfold (KL.lscratch k2.KG.lb (LY.sub (SZ.v ls) 3));
  rewrite each k2.KG.lb.KL.prod as k.KG.lb.KL.prod, k2.KG.lb.KL.loc as k.KG.lb.KL.loc,
    k2.KG.lb.KL.lfl as k.KG.lb.KL.lfl, k2.KG.lb.KL.lvl as k.KG.lb.KL.lvl, k2.KG.lb.KL.eq as k.KG.lb.KL.eq,
    k2.KG.lb.KL.t as k.KG.lb.KL.t, k2.KG.lb.KL.pw as k.KG.lb.KL.pw, k2.KG.lb.KL.nw as k.KG.lb.KL.nw,
    k2.KG.lb.KL.g as k.KG.lb.KL.g, k2.KG.lb.KL.cols as k.KG.lb.KL.cols, k2.KG.lb.KL.pfl as pflv;
  rewrite each k2.KG.ob as k.KG.ob, k2.KG.fb as k.KG.fb, k2.KG.ib as k.KG.ib, k2.KG.mu as k.KG.mu,
    k2.KG.cw as k.KG.cw, k2.KG.fw as k.KG.fw, k2.KG.pt as ptv, k2.KG.npt as nptv;
  Sub.unsub k.KG.pt 0 (SZ.v np) ptv;
  Sub.unsub k.KG.npt 0 (SZ.v np) nptv;
  Sub.unsub k.KG.lb.KL.pfl 0 (SZ.v np) pflv;
  with vpfl2. assert (A.pts_to k.KG.lb.KL.pfl vpfl2);
  assert (pure (Seq.length vpfl2 == 27));
  assert (pure (forall (i: nat). i < 27 ==> Seq.index vpfl2 i == true));
  fold (KL.lscratch k.KG.lb 27);
  fold (KG.kscratch k 27);
  r
}
#pop-options

/// {2 Step 6}

/// The `KECCAK` table's point and output lanes, from memory.
let kp_value (lay: vlayout) (vh: Seq.seq U32.t) (tev: Seq.seq (Seq.seq e & Seq.seq e)) (vtpt vev: Seq.seq e)
  : Lemma (requires lay.vheights == LeanVm.Layout.nats32 vh /\ Seq.length vh == 6 /\ U32.v (Seq.index vh 5) <= 30 /\
                    Seq.length vtpt == 30 /\ Seq.length vev == 153 /\
                    SV.get_d tev 5 (Seq.empty, Seq.empty) ==
                      (Seq.slice vtpt 0 (U32.v (Seq.index vh 5)), Seq.slice vev 61 153))
          (ensures kp ph lay tev ==
                   inst_keccak (U32.v (Seq.index vh 5)) (Seq.slice vtpt 0 (U32.v (Seq.index vh 5)))
                               (Seq.slice vev 101 126))
  = let values = Seq.slice vev 61 153 in
    assert (Seq.equal (Seq.init 25 (lane_value ph values)) (Seq.slice vev 101 126))

/// The claim the reduction leaves on `q_keccak`.
let kclaim (vop: Seq.seq e) (word: e) : SV.column_claim = { SV.column = 4; SV.point = vop; SV.value = word }

let ve7_step (lay: vlayout) (rate: nat) (ood: SV.stack_claim) (claims: Seq.seq SV.column_claim)
             (vop vip vsl: Seq.seq e) (word: e) (s: pstate)
  : Lemma (run (ve7 ph lay rate ood claims (SV.seq_map keccak_claim_conv (KS.out_claim vop word), (vip, vsl))) s ==
           run (bind (RS.ring_switch vip vsl) (ve8 ph lay rate ood (Seq.append claims (Seq.create 1 (kclaim vop word)))))
               s)
  = LeanVm.Verifier.Sizes.seq_map_index keccak_claim_conv (KS.out_claim vop word);
    assert (Seq.equal (SV.seq_map keccak_claim_conv (KS.out_claim vop word)) (Seq.create 1 (kclaim vop word)))

let store_kclaim (lay: vlayout) (cs0: Seq.seq SV.column_claim) (c: SV.column_claim)
  : Lemma (add_spec lay (SV.seq_filter_map (on_stack lay) cs0) c ==
           SV.seq_filter_map (on_stack lay) (Seq.append cs0 (Seq.create 1 c)))
  = sfm_append (on_stack lay) cs0 (Seq.create 1 c)

/// The arrays from the Keccak step on.
noeq type kbufs = {
  k: KG.kbuf;
  kout: A.array e;
  kin: A.array e;
  ksl: A.array e;
  rf: A.array e;
  rg: A.array e;
  rimg: A.array e;
  rpow: A.array e;
  rco: A.array e;
  scales: A.array e;
  weights: A.array e;
  frob: A.array e;
}

/// Their sizes.
let kscr (b: kbufs) : slprop =
  exists* (vout vin vsl vf vg vimg vpow vco vsc vw vfr: Seq.seq e).
    KG.kscratch b.k 27 ** A.pts_to b.kout vout ** A.pts_to b.kin vin ** A.pts_to b.ksl vsl ** A.pts_to b.rf vf **
    A.pts_to b.rg vg ** A.pts_to b.rimg vimg ** A.pts_to b.rpow vpow ** A.pts_to b.rco vco **
    A.pts_to b.scales vsc ** A.pts_to b.weights vw ** A.pts_to b.frob vfr **
    pure (Seq.length vout == 36 /\ Seq.length vin == 36 /\ Seq.length vsl == 64 /\ Seq.length vf == 8 /\
          Seq.length vg == 8 /\ Seq.length vimg == 64 /\ Seq.length vpow == 8 /\ Seq.length vco == 64 /\
          open_lens vsc vw vfr)

/// The WHIR arrays with their sizes.
let wscr (wb: wbuf) : slprop =
  exists* (vpt vlam voz: Seq.seq e) (vgq: Seq.seq U64.t) (vbpt: Seq.seq e).
    A.pts_to wb.pt vpt ** A.pts_to wb.lam vlam ** A.pts_to wb.oz voz ** A.pts_to wb.gq vgq ** A.pts_to wb.bpt vbpt **
    scr wb ** pure (lens vpt vlam voz vgq /\ Seq.length vbpt == 30)

#push-options "--z3rlimit 200 --fuel 1 --ifuel 1"
/// `keccakPhase`, the output claim into the store, then `ring_impl`.
fn keccak_impl (w: warr) (wb: wbuf) (b: kbufs) (s: store) (n: SZ.t) (com: A.array bool) (vars: A.array U32.t)
               (idx: A.array U64.t) (heights: A.array U32.t) (tpt ev: A.array e) (sl rate: SZ.t) (z: A.array e)
               (ov: e) (target: R.ref e)
               (#pd: erased pdata) (#o: erased (option pstate)) (#lay: erased vlayout)
               (#claims: erased (Seq.seq SV.column_claim)) (#tev: erased evals_t)
               (#vcv #vcp: erased (Seq.seq e)) (#vcl #vcvc: erased (Seq.seq U32.t)) (#vci: erased (Seq.seq U64.t))
               (#pc: perm) (#vc: erased (Seq.seq bool)) (#pv: perm) (#vv: erased (Seq.seq U32.t)) (#pi: perm)
               (#vi: erased (Seq.seq U64.t)) (#phg: perm) (#vh: erased (Seq.seq U32.t)) (#ptp: perm)
               (#vtpt: erased (Seq.seq e)) (#pev: perm) (#vev: erased (Seq.seq e)) (#pz: perm)
               (#vz: erased (Seq.seq e)) (#vt: erased e)
requires world w pd o ** wscr wb ** kscr b **
         A.pts_to s.cv vcv ** A.pts_to s.cp vcp ** A.pts_to s.cl vcl ** A.pts_to s.cvc vcvc ** A.pts_to s.ci vci **
         A.pts_to com #pc vc ** A.pts_to vars #pv vv ** A.pts_to idx #pi vi ** A.pts_to heights #phg vh **
         A.pts_to tpt #ptp vtpt ** A.pts_to ev #pev vev ** A.pts_to z #pz vz ** R.pts_to target vt **
         pure (Some? o /\ nroots o + 5 <= SZ.v w.mr /\
               store_rep (SZ.v sl) vcv vcp vcl vcvc vci (SZ.v n) (SV.seq_filter_map (on_stack lay) claims) /\
               SZ.v n <= 160 /\ places_ok lay vc vv vi /\ lay.vstack_log == SZ.v sl /\ SZ.v sl <= 30 /\
               SZ.v sl <= Seq.length vz /\
               lay.vheights == LeanVm.Layout.nats32 vh /\ Seq.length vh == 6 /\ 9 <= U32.v (Seq.index vh 5) /\
               U32.v (Seq.index vh 5) <= 30 /\ Seq.length vtpt == 30 /\ Seq.length vev == 153 /\
               SV.get_d tev 5 (Seq.empty, Seq.empty) ==
                 (Seq.slice vtpt 0 (U32.v (Seq.index vh 5)), Seq.slice vev 61 153))
returns r: bool
ensures exists* o' vcv' vcp' vcl' vcvc' vci' vt'. world w pd o' ** wscr wb ** kscr b **
  A.pts_to s.cv vcv' ** A.pts_to s.cp vcp' ** A.pts_to s.cl vcl' ** A.pts_to s.cvc vcvc' ** A.pts_to s.ci vci' **
  A.pts_to com #pc vc ** A.pts_to vars #pv vv ** A.pts_to idx #pi vi ** A.pts_to heights #phg vh **
  A.pts_to tpt #ptp vtpt ** A.pts_to ev #pev vev ** A.pts_to z #pz vz ** R.pts_to target vt' **
  pure (Some? o /\ SZ.v sl <= Seq.length vz /\ store_lens vcv' vcp' vcl' vcvc' vci' /\
        r == fin (run (bind (SV.keccak_phase ph lay tev)
                            (ve7 ph lay (SZ.v rate) (ML.eq_eval (Seq.slice vz 0 (SZ.v sl)), ov) claims))
                      (Some?.v o)))
{
  let s0 : erased pstate = hide (Some?.v (reveal o));
  let ood : erased SV.stack_claim = hide (ML.eq_eval (Seq.slice vz 0 (SZ.v sl)), ov);
  store_facts (SZ.v sl) vcv vcp vcl vcvc vci (SZ.v n) (SV.seq_filter_map (on_stack lay) claims);
  kp_eq ph lay tev;
  kp_value lay vh tev vtpt vev;
  let h5 = A.(heights.(5sz));
  let ls = SZ.uint32_to_sizet h5;
  let vinst : erased (Seq.seq e) = hide (Seq.slice vtpt 0 (SZ.v ls));
  let vouts : erased (Seq.seq e) = hide (Seq.slice vev 101 126);
  run_bind (SV.keccak_phase ph lay tev) (ve7 ph lay (SZ.v rate) ood claims) s0;
  run_bind (SK.verify_keccak (SZ.v ls) vinst vouts) keccak_conv s0;
  unfold (kscr b);
  A.pts_to_len tpt;
  A.pts_to_len ev;
  A.pts_to_len b.kout;
  A.pts_to_len b.kin;
  let inst = Sub.sub tpt 0sz ls;
  let output = Sub.sub ev 101sz 126sz;
  let np = SZ.add ls 6sz;
  let outp = Sub.sub b.kout 0sz np;
  let inp = Sub.sub b.kin 0sz np;
  let r = keccak_full w b.k inst output outp inp b.ksl ls;
  Sub.unsub_id tpt 0 (SZ.v ls) inst;
  Sub.unsub_id ev 101 126 output;
  with vop. assert (A.pts_to outp vop);
  with vip. assert (A.pts_to inp vip);
  with vks. assert (A.pts_to b.ksl vks);
  Sub.unsub b.kout 0 (SZ.v np) outp;
  if (not r.KG.kok) {
    Sub.unsub b.kin 0 (SZ.v np) inp;
    fold (kscr b);
    false
  } else {
    with vko. assert (A.pts_to b.kout vko);
    assert (pure (Seq.equal (Seq.slice vko 0 (SZ.v np)) vop));
    ve7_step lay (SZ.v rate) ood claims vop vip vks r.KG.kword (snd (Some?.v (run (SK.verify_keccak (SZ.v ls) vinst vouts) s0)));
    let n2 = add_claim s n com vars idx 4sz b.kout 0sz np r.KG.kword #lay #(hide (kclaim vop r.KG.kword))
               #(hide (SV.seq_filter_map (on_stack lay) claims));
    store_kclaim lay claims (kclaim vop r.KG.kword);
    with vcv2 vcp2 vcl2 vcvc2 vci2.
      assert (A.pts_to s.cv vcv2 ** A.pts_to s.cp vcp2 ** A.pts_to s.cl vcl2 ** A.pts_to s.cvc vcvc2 ** A.pts_to s.ci vci2);
    store_facts (SZ.v sl) vcv2 vcp2 vcl2 vcvc2 vci2 (SZ.v n2)
      (SV.seq_filter_map (on_stack lay) (Seq.append claims (Seq.create 1 (kclaim vop r.KG.kword))));
    unfold (wscr wb);
    let res = ring_impl w wb s n2 vars idx sl rate z ov inp np b.ksl b.rf b.rg b.rimg b.rpow b.rco target
                b.scales b.weights b.frob #_ #_ #lay #(hide (Seq.append claims (Seq.create 1 (kclaim vop r.KG.kword))))
                #_ #_ #_ #_ #_ #vc;
    fold (wscr wb);
    Sub.unsub b.kin 0 (SZ.v np) inp;
    fold (kscr b);
    res
  }
}
#pop-options

/// {2 Step 5}

/// A limb's line at the challenge: `multilinearEval [ofK a, ofK b] [c]`.
let limb_val (c: e) (a b: k) : e = ML.multilinear_eval (Seq.cons (SV.of_k a) (Seq.create 1 (SV.of_k b))) (Seq.create 1 c)

/// The public point: the challenge, then zeros up to the memory's variables.
let pub_point (c: e) (vc: nat) : Seq.seq e = Seq.cons c (Seq.create (if vc >= 1 then vc - 1 else 0) zero)

let pub_claims (c: e) (vc: nat) (p0 p1 p2 p3: k) : Seq.seq SV.column_claim =
  Seq.cons ({ SV.column = 0; SV.point = pub_point c vc; SV.value = limb_val c p0 p2 })
           (Seq.create 1 ({ SV.column = 1; SV.point = pub_point c vc; SV.value = limb_val c p1 p3 }))

let run_pip1 (lay: vlayout) (pub: Seq.seq k) (c: e) (s: pstate)
  : Lemma (requires Seq.length pub == 4)
          (ensures run (pip1 ph lay pub c) s ==
                   Some (pub_claims c (inst_variable_count lay 0) (Seq.index pub 0) (Seq.index pub 1) (Seq.index pub 2)
                                    (Seq.index pub 3), s))
  = ()

let store_pclaims (lay: vlayout) (cs0: Seq.seq SV.column_claim) (c0 c1: SV.column_claim)
  : Lemma (add_spec lay (add_spec lay (SV.seq_filter_map (on_stack lay) cs0) c0) c1 ==
           SV.seq_filter_map (on_stack lay) (Seq.append cs0 (Seq.cons c0 (Seq.create 1 c1))))
  = sfm_append (on_stack lay) cs0 (Seq.cons c0 (Seq.create 1 c1));
    sfm_append (on_stack lay) (Seq.create 1 c0) (Seq.create 1 c1);
    assert (Seq.equal (Seq.cons c0 (Seq.create 1 c1)) (Seq.append (Seq.create 1 c0) (Seq.create 1 c1)));
    Seq.append_assoc (SV.seq_filter_map (on_stack lay) cs0) (SV.seq_filter_map (on_stack lay) (Seq.create 1 c0))
      (SV.seq_filter_map (on_stack lay) (Seq.create 1 c1))

let ve6_step (lay: vlayout) (rate: nat) (ood: SV.stack_claim) (tev: Seq.seq (Seq.seq e & Seq.seq e))
             (claims pubc: Seq.seq SV.column_claim) (s: pstate)
  : Lemma (run (ve6 ph lay rate ood tev claims pubc) s ==
           run (bind (SV.keccak_phase ph lay tev) (ve7 ph lay rate ood (Seq.append claims pubc))) s)
  = ()

#push-options "--z3rlimit 60"
/// `limb_val c a b`.
fn limb_impl (c: e) (a b: k) (lcur lpt: A.array e) (#vcur #vpt: erased (Seq.seq e))
requires A.pts_to lcur vcur ** A.pts_to lpt vpt ** pure (Seq.length vcur == 2 /\ Seq.length vpt == 1)
returns v: e
ensures exists* vcur' vpt'. A.pts_to lcur vcur' ** A.pts_to lpt vpt' **
  pure (Seq.length vcur' == 2 /\ Seq.length vpt' == 1 /\ v == limb_val c a b)
{
  A.pts_to_len lcur;
  A.pts_to_len lpt;
  A.(lcur.(0sz) <- SV.of_k a);
  A.(lcur.(1sz) <- SV.of_k b);
  A.(lpt.(0sz) <- c);
  with v1. assert (A.pts_to lcur v1);
  with v2. assert (A.pts_to lpt v2);
  assert (pure (Seq.equal v1 (Seq.cons (SV.of_k a) (Seq.create 1 (SV.of_k b)))));
  assert (pure (Seq.equal v2 (Seq.create 1 c)));
  assert_norm (pow2 1 == 2);
  let v = MI.multilinear_eval_impl lcur 2sz lpt 1sz;
  A.pts_to_len lcur;
  v
}
#pop-options

#push-options "--z3rlimit 60"
/// The public point into `pp[0, len)`, `len` the larger of `vc` and 1.
fn pub_point_impl (c: e) (vc: U32.t) (pp: A.array e) (#vpp: erased (Seq.seq e))
requires A.pts_to pp vpp ** pure (Seq.length vpp == 64 /\ U32.v vc <= 36)
returns len: SZ.t
ensures exists* vpp'. A.pts_to pp vpp' **
  pure (Seq.length vpp' == 64 /\ SZ.v len <= 64 /\ Seq.slice vpp' 0 (SZ.v len) == pub_point c (U32.v vc))
{
  let len = (if U32.gte vc 1ul then SZ.uint32_to_sizet vc else 1sz);
  A.(pp.(0sz) <- c);
  let mut j = 1sz;
  while (let vj = !j; SZ.lt vj len)
  invariant exists* (vj: SZ.t) (v1: Seq.seq e).
    R.pts_to j vj ** A.pts_to pp v1 **
    pure (1 <= SZ.v vj /\ SZ.v vj <= SZ.v len /\ Seq.length v1 == 64 /\ Seq.index v1 0 == c /\
          (forall (q: nat). 1 <= q /\ q < SZ.v vj ==> Seq.index v1 q == zero))
  decreases (SZ.v len - SZ.v (!j))
  {
    let vj = !j;
    A.(pp.(vj) <- zero);
    j := SZ.add vj 1sz;
  };
  with v1. assert (A.pts_to pp v1);
  assert (pure (Seq.equal (Seq.slice v1 0 (SZ.v len)) (pub_point c (U32.v vc))));
  len
}
#pop-options

/// The public step's scratch: the point (64), the line (2) and its challenge (1).
noeq type pbufs = { pp: A.array e; lcur: A.array e; lpt: A.array e }

let pscr (b: pbufs) : slprop =
  exists* (vpp vcur vpt: Seq.seq e). A.pts_to b.pp vpp ** A.pts_to b.lcur vcur ** A.pts_to b.lpt vpt **
    pure (Seq.length vpp == 64 /\ Seq.length vcur == 2 /\ Seq.length vpt == 1)

#push-options "--z3rlimit 200 --fuel 1 --ifuel 1"
/// `ve5`: the public input's challenge and its two claims, then `keccak_impl`.
fn public_impl (w: warr) (wb: wbuf) (b: kbufs) (pb: pbufs) (s: store) (n: SZ.t) (com: A.array bool)
               (vars: A.array U32.t) (idx: A.array U64.t) (heights: A.array U32.t) (tpt ev: A.array e)
               (sl rate: SZ.t) (z: A.array e) (ov: e) (target: R.ref e) (pub: A.array U64.t)
               (#pd: erased pdata) (#o: erased (option pstate)) (#lay: erased vlayout)
               (#bus: erased (SV.bus_result forms_t)) (#tev: erased evals_t)
               (#vcv #vcp: erased (Seq.seq e)) (#vcl #vcvc: erased (Seq.seq U32.t)) (#vci: erased (Seq.seq U64.t))
               (#pc: perm) (#vc: erased (Seq.seq bool)) (#pv: perm) (#vv: erased (Seq.seq U32.t)) (#pi: perm)
               (#vi: erased (Seq.seq U64.t)) (#phg: perm) (#vh: erased (Seq.seq U32.t)) (#ptp: perm)
               (#vtpt: erased (Seq.seq e)) (#pev: perm) (#vev: erased (Seq.seq e)) (#pz: perm)
               (#vz: erased (Seq.seq e)) (#vt: erased e) (#pp: perm) (#vpub: erased (Seq.seq U64.t))
requires world w pd o ** wscr wb ** kscr b ** pscr pb **
         A.pts_to s.cv vcv ** A.pts_to s.cp vcp ** A.pts_to s.cl vcl ** A.pts_to s.cvc vcvc ** A.pts_to s.ci vci **
         A.pts_to com #pc vc ** A.pts_to vars #pv vv ** A.pts_to idx #pi vi ** A.pts_to heights #phg vh **
         A.pts_to tpt #ptp vtpt ** A.pts_to ev #pev vev ** A.pts_to z #pz vz ** R.pts_to target vt **
         A.pts_to pub #pp vpub **
         pure (Some? o /\ nroots o + 5 <= SZ.v w.mr /\
               store_rep (SZ.v sl) vcv vcp vcl vcvc vci (SZ.v n)
                 (SV.seq_filter_map (on_stack lay) (Seq.append bus.SV.bus_claims (SV.table_column_claims ph tev))) /\
               SZ.v n <= 158 /\ places_ok lay vc vv vi /\ lay.vstack_log == SZ.v sl /\ SZ.v sl <= 30 /\
               SZ.v sl <= Seq.length vz /\ Seq.length vpub == 4 /\
               lay.vheights == LeanVm.Layout.nats32 vh /\ Seq.length vh == 6 /\ 9 <= U32.v (Seq.index vh 5) /\
               U32.v (Seq.index vh 5) <= 30 /\ Seq.length vtpt == 30 /\ Seq.length vev == 153 /\
               SV.get_d tev 5 (Seq.empty, Seq.empty) ==
                 (Seq.slice vtpt 0 (U32.v (Seq.index vh 5)), Seq.slice vev 61 153))
returns r: bool
ensures exists* o' vcv' vcp' vcl' vcvc' vci' vt'. world w pd o' ** wscr wb ** kscr b ** pscr pb **
  A.pts_to s.cv vcv' ** A.pts_to s.cp vcp' ** A.pts_to s.cl vcl' ** A.pts_to s.cvc vcvc' ** A.pts_to s.ci vci' **
  A.pts_to com #pc vc ** A.pts_to vars #pv vv ** A.pts_to idx #pi vi ** A.pts_to heights #phg vh **
  A.pts_to tpt #ptp vtpt ** A.pts_to ev #pev vev ** A.pts_to z #pz vz ** R.pts_to target vt' **
  A.pts_to pub #pp vpub **
  pure (Some? o /\ SZ.v sl <= Seq.length vz /\ store_lens vcv' vcp' vcl' vcvc' vci' /\
        r == fin (run (ve5 ph vpub lay (SZ.v rate) (ML.eq_eval (Seq.slice vz 0 (SZ.v sl)), ov) bus tev) (Some?.v o)))
{
  let s0 : erased pstate = hide (Some?.v (reveal o));
  let ood : erased SV.stack_claim = hide (ML.eq_eval (Seq.slice vz 0 (SZ.v sl)), ov);
  let claims : erased (Seq.seq SV.column_claim) =
    hide (Seq.append bus.SV.bus_claims (SV.table_column_claims ph tev));
  store_facts (SZ.v sl) vcv vcp vcl vcvc vci (SZ.v n) (SV.seq_filter_map (on_stack lay) claims);
  pip_eq ph lay vpub;
  run_bind (SV.public_input_phase ph lay vpub) (ve6 ph lay (SZ.v rate) ood tev claims) s0;
  run_bind sample_challenge (pip1 ph lay vpub) s0;
  let c = w_sample w;
  with o1. assert (world w pd o1);
  run_pip1 lay vpub c (st_of o1 s0);
  placement_at lay vc vv vi 0;
  unfold (pscr pb);
  let p0 = A.(pub.(0sz));
  let p1 = A.(pub.(1sz));
  let p2 = A.(pub.(2sz));
  let p3 = A.(pub.(3sz));
  let l0 = limb_impl c p0 p2 pb.lcur pb.lpt;
  let l1 = limb_impl c p1 p3 pb.lcur pb.lpt;
  let vc0 = A.(vars.(0sz));
  let plen = pub_point_impl c vc0 pb.pp;
  let c0 : erased SV.column_claim = hide ({ SV.column = 0; SV.point = pub_point c (U32.v vc0); SV.value = l0 });
  let c1 : erased SV.column_claim = hide ({ SV.column = 1; SV.point = pub_point c (U32.v vc0); SV.value = l1 });
  let n1 = add_claim s n com vars idx 0sz pb.pp 0sz plen l0 #lay #c0 #(hide (SV.seq_filter_map (on_stack lay) claims));
  let n2 = add_claim s n1 com vars idx 1sz pb.pp 0sz plen l1 #lay #c1
             #(hide (add_spec lay (SV.seq_filter_map (on_stack lay) claims) c0));
  store_pclaims lay claims c0 c1;
  fold (pscr pb);
  ve6_step lay (SZ.v rate) ood tev claims (Seq.cons (reveal c0) (Seq.create 1 (reveal c1))) (st_of o1 s0);
  keccak_impl w wb b s n2 com vars idx heights tpt ev sl rate z ov target
    #_ #_ #lay #(hide (Seq.append claims (Seq.cons (reveal c0) (Seq.create 1 (reveal c1))))) #tev
}
#pop-options
