module LeanVm.Verifier.Ring

/// Step 7's ring switch over the interpreter's world (`LeanVm.RingSwitch.ring_switch_impl` speaks of the transcript
/// alone), then the opening: proved against `run (bind (ringSwitch point slices) (ve8 ...))`.

#lang-pulse

open Pulse.Lib.Pervasives
open LeanVm.Field
open LeanVm.Spec.Program
open LeanVm.Spec.Top
open LeanVm.Whir.World
open LeanVm.Whir
open LeanVm.Verifier.Claims
open LeanVm.Verifier.Opening

module A = Pulse.Lib.Array
module SZ = FStar.SizeT
module Seq = FStar.Seq
module U32 = FStar.UInt32
module U64 = FStar.UInt64
module R = Pulse.Lib.Reference
module SV = LeanVm.Spec.Verifier
module ML = LeanVm.Spec.Multilinear
module RS = LeanVm.Spec.RingSwitch
module RI = LeanVm.RingSwitch
module T = LeanVm.Transcript

let rec samples_keep (s: pstate) (k: nat)
  : Lemma (ensures (snd (RS.samples s k)).openings == s.openings /\ (snd (RS.samples s k)).roots == s.roots /\
                   (snd (RS.samples s k)).stream == s.stream)
          (decreases k)
  = if k = 0 then () else samples_keep s (k - 1)

/// The ring switch reads, samples and grinds only.
let ring_keep (point sl: Seq.seq e) (s: pstate)
  : Lemma (requires Some? (run (RS.ring_switch point sl) s))
          (ensures (snd (Some?.v (run (RS.ring_switch point sl) s))).openings == s.openings /\
                   (snd (Some?.v (run (RS.ring_switch point sl) s))).roots == s.roots)
  = RS.run_ring_switch point sl s;
    run_grind RS.batch_grinding_bits s;
    match run (grind_pow RS.batch_grinding_bits) s with
    | None -> ()
    | Some (_, s1) -> samples_keep s1 (2 * RS.ring_map_width)

#push-options "--z3rlimit 100"
/// `ringSwitch point slices` on the world: the target into `target`, the weight's coefficients into `co`.
fn w_ring_switch (w: warr) (sl f g images powers co: A.array e) (target: R.ref e) (point: erased (Seq.seq e))
                 (#pd: erased pdata) (#o: erased (option pstate)) (#psl: perm) (#vsl: erased (Seq.seq e))
                 (#vf #vg #vimg #vpow #vco: erased (Seq.seq e)) (#vt: erased e)
requires world w pd o ** A.pts_to sl #psl vsl ** A.pts_to f vf ** A.pts_to g vg ** A.pts_to images vimg **
         A.pts_to powers vpow ** A.pts_to co vco ** R.pts_to target vt **
         pure (Some? o /\ Seq.length vsl == 64 /\ Seq.length vimg == 64 /\ Seq.length vf == 8 /\
               Seq.length vg == 8 /\ Seq.length vpow == 8 /\ Seq.length vco == 64)
returns ok: bool
ensures exists* o' vf' vg' vimg' vpow' vco' vt'.
  world w pd o' ** A.pts_to sl #psl vsl ** A.pts_to f vf' ** A.pts_to g vg' ** A.pts_to images vimg' **
  A.pts_to powers vpow' ** A.pts_to co vco' ** R.pts_to target vt' **
  pure (Some? o /\ Seq.length vimg' == 64 /\ Seq.length vf' == 8 /\ Seq.length vg' == 8 /\ Seq.length vpow' == 8 /\
        Seq.length vco' == 64 /\
        stepped (RS.ring_switch point vsl) (Some?.v o) ok o' /\
        (ok ==> nroots o' == nroots o /\ vt' == fst (RI.switched point vsl (Some?.v o)) /\
                (forall (rp: Seq.seq e). snd (RI.switched point vsl (Some?.v o)) rp == RS.ring_weight point rp vco')))
{
  let s : erased pstate = hide (Some?.v (reveal o));
  A.pts_to_len f;
  A.pts_to_len g;
  A.pts_to_len images;
  A.pts_to_len powers;
  A.pts_to_len co;
  unfold (world w pd o);
  let ok = RI.ring_switch_impl w.st w.meta w.strm w.slen w.off sl 64sz f g images powers co target point #_ #_ #_ #_ #_ #s;
  A.pts_to_len f;
  A.pts_to_len g;
  A.pts_to_len images;
  A.pts_to_len powers;
  A.pts_to_len co;
  if (ok) {
    ring_keep point vsl s;
    let s1 : erased pstate = hide (snd (Some?.v (run (RS.ring_switch point vsl) s)));
    fold (world w pd (Some (reveal s1)));
    ok
  } else {
    fold (world w pd None);
    ok
  }
}
#pop-options

#push-options "--z3rlimit 200 --fuel 1 --ifuel 1"
/// The ring switch on the Keccak reduction's point and slices, then `open_impl`.
fn ring_impl (w: warr) (wb: wbuf) (s: store) (n: SZ.t) (vars: A.array U32.t) (idx: A.array U64.t)
             (sl rate: SZ.t) (z: A.array e) (ov: e) (inp: A.array e) (np: SZ.t) (ksl: A.array e)
             (rf rg rimg rpow co: A.array e) (target: R.ref e) (scales weights frob: A.array e)
             (#pd: erased pdata) (#o: erased (option pstate)) (#lay: erased vlayout)
             (#claims: erased (Seq.seq SV.column_claim))
             (#vcv #vcp: erased (Seq.seq e)) (#vcl #vcvc: erased (Seq.seq U32.t)) (#vci: erased (Seq.seq U64.t))
             (#vc: erased (Seq.seq bool)) (#pv: perm) (#vv: erased (Seq.seq U32.t)) (#pi: perm)
             (#vi: erased (Seq.seq U64.t)) (#pz: perm) (#vz: erased (Seq.seq e)) (#pinp: perm)
             (#vinp: erased (Seq.seq e)) (#pk: perm) (#vks: erased (Seq.seq e))
             (#vf #vg #vimg #vpow #vco: erased (Seq.seq e)) (#vt: erased e)
             (#vpt #vlam #voz: erased (Seq.seq e)) (#vgq: erased (Seq.seq U64.t)) (#vbpt: erased (Seq.seq e))
             (#vsc #vw #vfr: erased (Seq.seq e))
requires world w pd o ** A.pts_to wb.pt vpt ** A.pts_to wb.lam vlam ** A.pts_to wb.oz voz ** A.pts_to wb.gq vgq **
         A.pts_to wb.bpt vbpt ** scr wb **
         A.pts_to s.cv vcv ** A.pts_to s.cp vcp ** A.pts_to s.cl vcl ** A.pts_to s.cvc vcvc ** A.pts_to s.ci vci **
         A.pts_to vars #pv vv ** A.pts_to idx #pi vi ** A.pts_to z #pz vz ** A.pts_to inp #pinp vinp **
         A.pts_to ksl #pk vks ** A.pts_to rf vf ** A.pts_to rg vg ** A.pts_to rimg vimg ** A.pts_to rpow vpow **
         A.pts_to co vco ** R.pts_to target vt **
         A.pts_to scales vsc ** A.pts_to weights vw ** A.pts_to frob vfr **
         pure (Some? o /\ nroots o + 5 <= SZ.v w.mr /\ lens vpt vlam voz vgq /\ Seq.length vbpt == 30 /\
               store_rep (SZ.v sl) vcv vcp vcl vcvc vci (SZ.v n) (SV.seq_filter_map (on_stack lay) claims) /\
               SZ.v n < 256 /\ places_ok lay vc vv vi /\ lay.vstack_log == SZ.v sl /\ SZ.v sl <= 30 /\
               SZ.v sl <= Seq.length vz /\ Seq.length vinp == SZ.v np /\ SZ.v np <= 64 /\ Seq.length vks == 64 /\
               Seq.length vimg == 64 /\ Seq.length vf == 8 /\ Seq.length vg == 8 /\ Seq.length vpow == 8 /\
               Seq.length vco == 64 /\ open_lens vsc vw vfr)
returns r: bool
ensures exists* o' vpt' vlam' voz' vgq' vbpt' vcv' vsc' vw' vfr' vf' vg' vimg' vpow' vco' vt'.
  world w pd o' ** A.pts_to wb.pt vpt' ** A.pts_to wb.lam vlam' ** A.pts_to wb.oz voz' ** A.pts_to wb.gq vgq' **
  A.pts_to wb.bpt vbpt' ** scr wb **
  A.pts_to s.cv vcv' ** A.pts_to s.cp vcp ** A.pts_to s.cl vcl ** A.pts_to s.cvc vcvc ** A.pts_to s.ci vci **
  A.pts_to vars #pv vv ** A.pts_to idx #pi vi ** A.pts_to z #pz vz ** A.pts_to inp #pinp vinp **
  A.pts_to ksl #pk vks ** A.pts_to rf vf' ** A.pts_to rg vg' ** A.pts_to rimg vimg' ** A.pts_to rpow vpow' **
  A.pts_to co vco' ** R.pts_to target vt' **
  A.pts_to scales vsc' ** A.pts_to weights vw' ** A.pts_to frob vfr' **
  pure (Some? o /\ SZ.v sl <= Seq.length vz /\
        lens vpt' vlam' voz' vgq' /\ Seq.length vbpt' == 30 /\ Seq.length vcv' == 256 /\ open_lens vsc' vw' vfr' /\
        Seq.length vimg' == 64 /\ Seq.length vf' == 8 /\ Seq.length vg' == 8 /\ Seq.length vpow' == 8 /\
        Seq.length vco' == 64 /\
        r == fin (run (bind (RS.ring_switch vinp vks)
                            (ve8 ph lay (SZ.v rate) (ML.eq_eval (Seq.slice vz 0 (SZ.v sl)), ov) claims))
                      (Some?.v o)))
{
  let s0 : erased pstate = hide (Some?.v (reveal o));
  store_facts (SZ.v sl) vcv vcp vcl vcvc vci (SZ.v n) (SV.seq_filter_map (on_stack lay) claims);
  run_bind (RS.ring_switch vinp vks) (ve8 ph lay (SZ.v rate) (ML.eq_eval (Seq.slice vz 0 (SZ.v sl)), ov) claims) s0;
  let ok = w_ring_switch w ksl rf rg rimg rpow co target (hide (reveal vinp));
  if (not ok) {
    false
  } else {
    let rt = !target;
    let rr : erased (e & (Seq.seq e -> e)) = hide (RI.switched vinp vks s0);
    assert (pure (reveal rr == (fst rr, snd rr)));
    open_impl w wb s n vars idx sl rate z ov inp np co rt scales weights frob #_ #_ #lay #claims #(hide (snd rr))
      #_ #_ #_ #_ #_ #vc
  }
}
#pop-options
