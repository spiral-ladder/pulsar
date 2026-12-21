module LeanVm.Verifier.Front

/// Step 2 (`commitStack`, `readOod`), then `LeanVm.Verifier.Tables.bus_impl`: proved against `run` of
/// `LeanVm.Spec.Top.ve1`.

#lang-pulse

open Pulse.Lib.Pervasives
open LeanVm.Field
open LeanVm.Spec.Program
open LeanVm.Spec.Top
open LeanVm.Whir.World
open LeanVm.Whir
open LeanVm.Verifier.Claims
open LeanVm.Verifier.Opening
open LeanVm.Verifier.Keccak
open LeanVm.Verifier.Tables

module A = Pulse.Lib.Array
module SZ = FStar.SizeT
module Seq = FStar.Seq
module U32 = FStar.UInt32
module U64 = FStar.UInt64
module R = Pulse.Lib.Reference
module SV = LeanVm.Spec.Verifier
module ML = LeanVm.Spec.Multilinear
module SW = LeanVm.Spec.Whir
module L = LeanVm.Layout

let ve1_eq (lay: vlayout) (pub: Seq.seq k) (rate: nat) (s: pstate)
  : Lemma (run (ve1 ph (SV.computed_bytecode_value ph) pub (lay, rate)) s ==
           (match run (SW.commit_stack lay.vstack_log rate) s with
            | None -> None
            | Some (_, s1) ->
              match run (SW.read_ood lay.vstack_log) s1 with
              | None -> None
              | Some (ood, s2) -> run (ve3 ph (SV.computed_bytecode_value ph) pub lay rate ood) s2))
  = run_bind (SW.commit_stack lay.vstack_log rate) (ve2 ph (SV.computed_bytecode_value ph) pub lay rate) s;
    match run (SW.commit_stack lay.vstack_log rate) s with
    | None -> ()
    | Some (_, s1) -> run_bind (SW.read_ood lay.vstack_log) (ve3 ph (SV.computed_bytecode_value ph) pub lay rate) s1

#push-options "--z3rlimit 200 --fuel 1 --ifuel 1"
/// `ve1 (layout, rate)`: the stack's commitment and its out-of-domain sample into `z`, then `bus_impl`.
fn front_impl (w: warr) (wb: wbuf) (kb: kbufs) (pb: pbufs) (bb: bbufs) (s: store) (com: A.array bool)
              (vars: A.array U32.t) (idx: A.array U64.t) (heights: A.array U32.t) (rows: A.array U64.t)
              (words: A.array U64.t) (wlen: SZ.t) (lm lb: U32.t) (sl rate: SZ.t) (z: A.array e)
              (target: R.ref e) (pub: A.array U64.t)
              (#pd: erased pdata) (#o: erased (option pstate)) (#lay: erased vlayout)
              (#vcv #vcp: erased (Seq.seq e)) (#vcl #vcvc: erased (Seq.seq U32.t)) (#vci: erased (Seq.seq U64.t))
              (#pc: perm) (#vc: erased (Seq.seq bool)) (#pv: perm) (#vv: erased (Seq.seq U32.t)) (#pi: perm)
              (#vi: erased (Seq.seq U64.t)) (#phg: perm) (#vh: erased (Seq.seq U32.t)) (#pr: perm)
              (#vr: erased (Seq.seq U64.t)) (#pw: perm) (#vwords: erased (Seq.seq U64.t))
              (#vz: erased (Seq.seq e)) (#vt: erased e) (#pp: perm) (#vpub: erased (Seq.seq U64.t))
requires world w pd o ** wscr wb ** kscr kb ** pscr pb ** bscr bb (SZ.v wlen) **
         A.pts_to s.cv vcv ** A.pts_to s.cp vcp ** A.pts_to s.cl vcl ** A.pts_to s.cvc vcvc ** A.pts_to s.ci vci **
         A.pts_to com #pc vc ** A.pts_to vars #pv vv ** A.pts_to idx #pi vi ** A.pts_to heights #phg vh **
         A.pts_to rows #pr vr ** A.pts_to words #pw vwords **
         A.pts_to z vz ** R.pts_to target vt ** A.pts_to pub #pp vpub **
         pure (Some? o /\ nroots o == 0 /\ 6 <= SZ.v w.mr /\ store_lens vcv vcp vcl vcvc vci /\
               places_ok lay vc vv vi /\
               lay.vstack_log == SZ.v sl /\ 16 <= SZ.v sl /\ SZ.v sl <= 30 /\ Seq.length vz == 32 /\
               Seq.length vpub == 4 /\
               LeanVm.Bus.Side.sizes_ok lm lb vh /\ Seq.length vr == 6 /\ 9 <= U32.v (Seq.index vh 5) /\
               lay.vbus == LeanVm.Bus.Side.lay_of (U32.v lm) (U32.v lb) vwords vh vr /\
               lay.vheights == L.nats32 vh /\ SZ.v wlen == Seq.length vwords /\
               Seq.length vwords == pow2 (U32.v lb + 4))
returns r: bool
ensures exists* o' vcv' vcp' vcl' vcvc' vci' vz' vt'.
  world w pd o' ** wscr wb ** kscr kb ** pscr pb ** bscr bb (SZ.v wlen) **
  A.pts_to s.cv vcv' ** A.pts_to s.cp vcp' ** A.pts_to s.cl vcl' ** A.pts_to s.cvc vcvc' ** A.pts_to s.ci vci' **
  A.pts_to com #pc vc ** A.pts_to vars #pv vv ** A.pts_to idx #pi vi ** A.pts_to heights #phg vh **
  A.pts_to rows #pr vr ** A.pts_to words #pw vwords **
  A.pts_to z vz' ** R.pts_to target vt' ** A.pts_to pub #pp vpub **
  pure (Some? o /\ store_lens vcv' vcp' vcl' vcvc' vci' /\ Seq.length vz' == 32 /\
        r == fin (run (ve1 ph (SV.computed_bytecode_value ph) vpub (reveal lay, SZ.v rate)) (Some?.v o)))
{
  let s0 : erased pstate = hide (Some?.v (reveal o));
  ve1_eq lay vpub (SZ.v rate) s0;
  let ok1 = commit_stack_impl w sl rate;
  if (not ok1) {
    false
  } else {
    let r = read_ood_impl w sl z;
    if (not r.rok) {
      false
    } else {
      bus_impl w wb kb pb bb s com vars idx heights rows words wlen lm lb sl rate z r.rval target pub #_ #_ #lay
    }
  }
}
#pop-options
