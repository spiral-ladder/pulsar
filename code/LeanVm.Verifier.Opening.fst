module LeanVm.Verifier.Opening

/// Step 7's opening and `Transcript::finish`: the stacked claims (the ring-switched one, the stored column claims,
/// the out-of-domain one) batched into WHIR, then each claim's weight at the point WHIR leaves (`whir_pending`) and
/// WHIR's terminal check, then whether the stream and the openings are consumed. Proved against `run` of
/// `LeanVm.Spec.Top.ve8` (`fin_open`).

#lang-pulse

open Pulse.Lib.Pervasives
open LeanVm.Field
open LeanVm.Spec.Program
open LeanVm.Spec.Top
open LeanVm.Whir.World
open LeanVm.Whir.Final
open LeanVm.Whir
open LeanVm.Verifier.Claims

module A = Pulse.Lib.Array
module SZ = FStar.SizeT
module Seq = FStar.Seq
module U32 = FStar.UInt32
module U64 = FStar.UInt64
module R = Pulse.Lib.Reference
module SV = LeanVm.Spec.Verifier
module ML = LeanVm.Spec.Multilinear
module LY = LeanVm.Spec.Layout
module RS = LeanVm.Spec.RingSwitch
module SW = LeanVm.Spec.Whir
module L = LeanVm.Layout
module MI = LeanVm.Multilinear
module RI = LeanVm.RingSwitch
module Sub = Hacl.Impl.Sub
module Gl = LeanVm.Whir.Glue

/// What `runProof` makes of the run of `verifyExecution`: accepted when it succeeds with the stream and the openings
/// consumed.
let fin (r: option (unit & pstate)) : bool =
  match r with Some (_, s) -> Seq.length s.stream = 0 && Seq.length s.openings = 0 | None -> false

/// {2 The ring-switched weight}

let rec wp_trunc (p: e) (r rp: Seq.seq e)
  : Lemma (ensures RS.weight_product p r rp ==
                   RS.weight_product p (Seq.slice r 0 (ML.min (Seq.length r) (Seq.length rp)))
                                       (Seq.slice rp 0 (ML.min (Seq.length r) (Seq.length rp))))
          (decreases Seq.length r)
  = let m = ML.min (Seq.length r) (Seq.length rp) in
    if Seq.length r = 0 || Seq.length rp = 0 then ()
    else begin
      let r' = Seq.slice r 0 m in
      let rp' = Seq.slice rp 0 m in
      assert (Seq.equal (Seq.tail r') (Seq.slice (Seq.tail r) 0 (m - 1)));
      assert (Seq.equal (Seq.tail rp') (Seq.slice (Seq.tail rp) 0 (m - 1)));
      wp_trunc (emul p (eadd (eadd one (Seq.head r)) (Seq.head rp))) (Seq.tail r) (Seq.tail rp)
    end

let square_slice (r: Seq.seq e) (m: nat { m <= Seq.length r })
  : Lemma (RS.square_row (Seq.slice r 0 m) == Seq.slice (RS.square_row r) 0 m)
  = assert (Seq.equal (RS.square_row (Seq.slice r 0 m)) (Seq.slice (RS.square_row r) 0 m))

let rec rwf_trunc (sum: e) (r rp cs: Seq.seq e)
  : Lemma (ensures RS.ring_weight_from sum r rp cs ==
                   RS.ring_weight_from sum (Seq.slice r 0 (ML.min (Seq.length r) (Seq.length rp)))
                                           (Seq.slice rp 0 (ML.min (Seq.length r) (Seq.length rp))) cs)
          (decreases Seq.length cs)
  = if Seq.length cs = 0 then ()
    else begin
      let m = ML.min (Seq.length r) (Seq.length rp) in
      wp_trunc (Seq.head cs) r rp;
      square_slice r m;
      rwf_trunc (eadd sum (RS.weight_product (Seq.head cs) r rp)) (RS.square_row r) rp (Seq.tail cs)
    end

let eq_above_big (p: LY.placement) (x: Seq.seq e)
  : Lemma (requires Seq.length x < p.LY.variable_count) (ensures LY.eq_above p x == one)
  = assert (Seq.length (ML.selector_point (p.LY.index / pow2 p.LY.variable_count) 0) == 0)

/// The ring-switched claim's weight, from memory.
let rs_weight_eq (lay: vlayout) (vc: Seq.seq bool) (vv: Seq.seq U32.t) (vi: Seq.seq U64.t) (rw: Seq.seq e -> e)
                 (vinp vco: Seq.seq e) (x: Seq.seq e)
  : Lemma (requires places_ok lay vc vv vi /\ (forall (rp: Seq.seq e). rw rp == RS.ring_weight vinp rp vco))
          (ensures rs_weight ph lay rw x ==
                   emul (LY.eq_above (LY.Mkplacement (U32.v (Seq.index vv 4)) (U64.v (Seq.index vi 4))) x)
                        (RS.ring_weight vinp (SV.take x (U32.v (Seq.index vv 4))) vco))
  = placement_at lay vc vv vi 4

#push-options "--z3rlimit 40"
fn eq_above_or_one (x: A.array e) (n vc: U32.t) (index: U64.t) (#px: perm) (#vx: erased (Seq.seq e))
requires A.pts_to x #px vx ** pure (Seq.length vx == U32.v n /\ U32.v n <= 64)
returns r: e
ensures A.pts_to x #px vx ** pure (r == LY.eq_above (LY.Mkplacement (U32.v vc) (U64.v index)) vx)
{
  if (U32.lte vc n) {
    L.eq_above x n vc index
  } else {
    eq_above_big (LY.Mkplacement (U32.v vc) (U64.v index)) vx;
    one
  }
}
#pop-options

#push-options "--z3rlimit 80"
/// `qKeccak`'s `eqAbove` at `x`, times the ring weight at `x`'s first `vc` coordinates.
fn ring_claim_weight (x: A.array e) (sl: SZ.t) (vc: U32.t) (index: U64.t) (inp: A.array e) (np: SZ.t)
                     (co: A.array e) (frob: A.array e)
                     (#px: perm) (#vx: erased (Seq.seq e)) (#pi: perm) (#vinp: erased (Seq.seq e))
                     (#pc: perm) (#vco: erased (Seq.seq e)) (#vfr: erased (Seq.seq e))
requires A.pts_to x #px vx ** A.pts_to inp #pi vinp ** A.pts_to co #pc vco ** A.pts_to frob vfr **
         pure (Seq.length vx == SZ.v sl /\ SZ.v sl <= 30 /\ U32.v vc <= 64 /\ Seq.length vinp == SZ.v np /\
               SZ.v np <= 64 /\ Seq.length vco == 64 /\ Seq.length vfr == 64)
returns w: e
ensures exists* vfr'. A.pts_to x #px vx ** A.pts_to inp #pi vinp ** A.pts_to co #pc vco ** A.pts_to frob vfr' **
  pure (Seq.length vfr' == 64 /\
        w == emul (LY.eq_above (LY.Mkplacement (U32.v vc) (U64.v index)) vx)
                  (RS.ring_weight vinp (SV.take vx (U32.v vc)) vco))
{
  let sl32 = SZ.sizet_to_uint32 sl;
  let vcz = SZ.uint32_to_sizet vc;
  let tl = (if SZ.lte vcz sl then vcz else sl);
  let m = (if SZ.lte np tl then np else tl);
  let ea = eq_above_or_one x sl32 vc index;
  A.pts_to_len frob;
  A.pts_to_len x;
  A.pts_to_len inp;
  let xv = Sub.sub x 0sz m;
  let iv = Sub.sub inp 0sz m;
  let fv = Sub.sub frob 0sz m;
  let rwv = RI.ring_weight_impl iv xv m co 64sz fv;
  Sub.unsub_id x 0 (SZ.v m) xv;
  Sub.unsub_id inp 0 (SZ.v m) iv;
  Sub.unsub frob 0 (SZ.v m) fv;
  rwf_trunc zero vinp (SV.take vx (U32.v vc)) vco;
  assert (pure (Seq.equal (Seq.slice (SV.take vx (U32.v vc)) 0 (SZ.v m)) (Seq.slice vx 0 (SZ.v m))));
  emul ea rwv
}
#pop-options

/// {2 The stacked claims}

let full_facts (lay: vlayout) (rt: e) (rw: Seq.seq e -> e) (claims: Seq.seq SV.column_claim) (ood: SV.stack_claim)
  : Lemma (let cs = SV.seq_filter_map (on_stack lay) claims in
           let f = stacked_claims ph lay rt rw claims ood in
           Seq.length f == Seq.length cs + 2 /\ Seq.index f 0 == (rs_weight ph lay rw, rt) /\
           (forall (i: nat). 1 <= i /\ i <= Seq.length cs ==> Seq.index f i == Seq.index cs (i - 1)) /\
           Seq.index f (Seq.length cs + 1) == ood)
  = rsc_eq ph lay rt rw

let run_ve8 (lay: vlayout) (rate: nat) (ood: SV.stack_claim) (claims: Seq.seq SV.column_claim) (rt: e)
            (rw: Seq.seq e -> e) (s: pstate)
  : Lemma (run (ve8 ph lay rate ood claims (rt, rw)) s ==
           run (SW.verify_stacked_opening lay.vstack_log rate (stacked_claims ph lay rt rw claims ood)) s)
  = ()

#push-options "--z3rlimit 100"
let values_ok (lay: vlayout) (rt: e) (rw: Seq.seq e -> e) (claims: Seq.seq SV.column_claim) (ood: SV.stack_claim)
              (vcv vcp: Seq.seq e) (vcl vcvc: Seq.seq U32.t) (vci: Seq.seq U64.t) (n: nat) (vcv1: Seq.seq e)
  : Lemma (requires store_rep lay.vstack_log vcv vcp vcl vcvc vci n (SV.seq_filter_map (on_stack lay) claims) /\
                    n < 256 /\ Seq.length vcv == 256 /\ Seq.length vcv1 == 256 /\ Seq.index vcv1 0 == rt /\ Seq.index vcv1 n == snd ood /\
                    (forall (i: nat). 1 <= i /\ i < n ==> Seq.index vcv1 i == Seq.index vcv i))
          (ensures claim_values (stacked_claims ph lay rt rw claims ood) (Seq.slice vcv1 0 (n + 1)))
  = let cs = SV.seq_filter_map (on_stack lay) claims in
    store_facts lay.vstack_log vcv vcp vcl vcvc vci n cs;
    full_facts lay rt rw claims ood;
    let f = stacked_claims ph lay rt rw claims ood in
    let aux (i: nat) : Lemma (i < n + 1 ==> Seq.index (Seq.slice vcv1 0 (n + 1)) i == snd (Seq.index f i)) =
      if 1 <= i && i < n then store_slot lay.vstack_log vcv vcp vcl vcvc vci n cs i
    in
    FStar.Classical.forall_intro aux
#pop-options

/// The weights at `x` of the claims so far.
let weights_upto (f: Seq.seq SV.stack_claim) (vw: Seq.seq e) (x: Seq.seq e) (i: nat) : prop =
  i <= Seq.length vw /\ i <= Seq.length f /\ (forall (j: nat). j < i ==> Seq.index vw j == fst (Seq.index f j) x)

let weights_step (f: Seq.seq SV.stack_claim) (vw: Seq.seq e) (x: Seq.seq e) (i: nat) (w: e)
  : Lemma (requires weights_upto f vw x i /\ i < Seq.length vw /\ i < Seq.length f /\ w == fst (Seq.index f i) x)
          (ensures weights_upto f (Seq.upd vw i w) x (i + 1))
  = ()

let weights_done (f: Seq.seq SV.stack_claim) (vw: Seq.seq e) (x: Seq.seq e)
  : Lemma (requires weights_upto f vw x (Seq.length f) /\ Seq.length vw == Seq.length f)
          (ensures claim_weights f vw x)
  = ()

let slot_weight_eq (lay: vlayout) (rt: e) (rw: Seq.seq e -> e) (claims: Seq.seq SV.column_claim) (ood: SV.stack_claim)
                   (vcv vcp: Seq.seq e) (vcl vcvc: Seq.seq U32.t) (vci: Seq.seq U64.t) (n i: nat) (x: Seq.seq e)
  : Lemma (requires store_rep lay.vstack_log vcv vcp vcl vcvc vci n (SV.seq_filter_map (on_stack lay) claims) /\
                    1 <= i /\ i < n)
          (ensures store_lens vcv vcp vcl vcvc vci /\ i < 256 /\
                   Seq.length (stacked_claims ph lay rt rw claims ood) == n + 1 /\
                   U32.v (Seq.index vcl i) <= 64 /\ U32.v (Seq.index vcvc i) <= 64 /\
                   fst (Seq.index (stacked_claims ph lay rt rw claims ood) i) x ==
                   ML.eq_eval (LY.stack_point (slot_place vcvc vci i) (slot_point vcp vcl i) lay.vstack_log) x)
  = let cs = SV.seq_filter_map (on_stack lay) claims in
    store_facts lay.vstack_log vcv vcp vcl vcvc vci n cs;
    store_slot lay.vstack_log vcv vcp vcl vcvc vci n cs i;
    full_facts lay rt rw claims ood

/// {2 The end of the transcript}

#push-options "--z3rlimit 40"
/// `Transcript::finish`: the stream and the openings are consumed.
fn w_finished (w: warr) (#pd: erased pdata) (#o: erased (option pstate))
requires world w pd o ** pure (Some? o)
returns b: bool
ensures world w pd o **
  pure (Some? o /\ b == (Seq.length (Some?.v o).stream = 0 && Seq.length (Some?.v o).openings = 0))
{
  unfold (world w pd o);
  let off = !w.off;
  let cur = !w.cur;
  fold (world w pd o);
  (SZ.eq off w.slen && SZ.eq cur w.nph)
}
#pop-options

/// {2 The opening}

let open_lens (vsc vw vfr: Seq.seq e) : prop =
  Seq.length vsc == 256 /\ Seq.length vw == 256 /\ Seq.length vfr == 64

#push-options "--z3rlimit 100"
/// Every claim's weight at `x`: the ring-switched one, the stored ones, the out-of-domain one.
fn weights_impl (s: store) (n: SZ.t) (vars: A.array U32.t) (idx: A.array U64.t) (x: A.array e) (sl: SZ.t)
                (z: A.array e) (inp: A.array e) (np: SZ.t) (co: A.array e) (wv frob: A.array e)
                (#lay: erased vlayout) (#claims: erased (Seq.seq SV.column_claim)) (#rt: erased e)
                (#rw: erased (Seq.seq e -> e)) (#ood: erased SV.stack_claim)
                (#vcv #vcp: erased (Seq.seq e)) (#vcl #vcvc: erased (Seq.seq U32.t)) (#vci: erased (Seq.seq U64.t))
                (#vc: erased (Seq.seq bool)) (#pv: perm) (#vv: erased (Seq.seq U32.t)) (#pi: perm)
                (#vi: erased (Seq.seq U64.t)) (#px: perm) (#vx: erased (Seq.seq e)) (#pz: perm) (#vz: erased (Seq.seq e))
                (#pinp: perm) (#vinp: erased (Seq.seq e)) (#pco: perm) (#vco: erased (Seq.seq e))
                (#vw: erased (Seq.seq e)) (#vfr: erased (Seq.seq e))
requires A.pts_to s.cv vcv ** A.pts_to s.cp vcp ** A.pts_to s.cl vcl ** A.pts_to s.cvc vcvc ** A.pts_to s.ci vci **
         A.pts_to vars #pv vv ** A.pts_to idx #pi vi ** A.pts_to x #px vx ** A.pts_to z #pz vz **
         A.pts_to inp #pinp vinp ** A.pts_to co #pco vco ** A.pts_to wv vw ** A.pts_to frob vfr **
         pure (store_rep lay.vstack_log vcv vcp vcl vcvc vci (SZ.v n) (SV.seq_filter_map (on_stack lay) claims) /\
               SZ.v n < 256 /\ places_ok lay vc vv vi /\ lay.vstack_log == SZ.v sl /\ SZ.v sl <= 30 /\
               Seq.length vx == SZ.v sl /\ Seq.length vz == SZ.v sl /\ fst ood == ML.eq_eval vz /\
               Seq.length vinp == SZ.v np /\ SZ.v np <= 64 /\ Seq.length vco == 64 /\
               (forall (rp: Seq.seq e). reveal rw rp == RS.ring_weight vinp rp vco) /\
               Seq.length vw == SZ.v n + 1 /\ Seq.length vfr == 64)
ensures exists* vw' vfr'.
  A.pts_to s.cv vcv ** A.pts_to s.cp vcp ** A.pts_to s.cl vcl ** A.pts_to s.cvc vcvc ** A.pts_to s.ci vci **
  A.pts_to vars #pv vv ** A.pts_to idx #pi vi ** A.pts_to x #px vx ** A.pts_to z #pz vz **
  A.pts_to inp #pinp vinp ** A.pts_to co #pco vco ** A.pts_to wv vw' ** A.pts_to frob vfr' **
  pure (Seq.length vfr' == 64 /\ claim_weights (stacked_claims ph lay rt rw claims ood) vw' vx)
{
  let f : erased (Seq.seq SV.stack_claim) = hide (stacked_claims ph lay rt rw claims ood);
  full_facts lay rt rw claims ood;
  store_facts lay.vstack_log vcv vcp vcl vcvc vci (SZ.v n) (SV.seq_filter_map (on_stack lay) claims);
  let vc4 = A.(vars.(4sz));
  let i4 = A.(idx.(4sz));
  let w0 = ring_claim_weight x sl vc4 i4 inp np co frob;
  rs_weight_eq lay vc vv vi rw vinp vco vx;
  A.(wv.(0sz) <- w0);
  weights_step f vw vx 0 w0;
  let mut i = 1sz;
  while (let vi1 = !i; SZ.lt vi1 n)
  invariant exists* (vi1: SZ.t) (vw1: Seq.seq e).
    R.pts_to i vi1 ** A.pts_to wv vw1 **
    A.pts_to s.cv vcv ** A.pts_to s.cp vcp ** A.pts_to s.cl vcl ** A.pts_to s.cvc vcvc ** A.pts_to s.ci vci **
    A.pts_to x #px vx **
    pure (1 <= SZ.v vi1 /\ SZ.v vi1 <= SZ.v n /\ Seq.length vw1 == SZ.v n + 1 /\ weights_upto f vw1 vx (SZ.v vi1))
  decreases (SZ.v n - SZ.v (!i))
  {
    let vi1 = !i;
    slot_weight_eq lay rt rw claims ood vcv vcp vcl vcvc vci (SZ.v n) (SZ.v vi1) vx;
    let wi = slot_weight s vi1 x sl;
    with vw1. assert (A.pts_to wv vw1);
    weights_step f vw1 vx (SZ.v vi1) wi;
    A.(wv.(vi1) <- wi);
    i := SZ.add vi1 1sz;
  };
  with vw2. assert (A.pts_to wv vw2);
  let wn = MI.eq_eval_impl z x sl;
  weights_step f vw2 vx (SZ.v n) wn;
  A.(wv.(n) <- wn);
  with vw3. assert (A.pts_to wv vw3);
  weights_done f vw3 vx;
  ()
}
#pop-options

let nl1 (sl: nat) : nat = LeanVm.Whir.Config.n_levels sl - 1

let nl_pos (sl: nat) : Lemma (LeanVm.Whir.Config.n_levels sl - 1 >= 0 /\ nl1 sl == LeanVm.Whir.Config.n_levels sl - 1) = ()

let store_cv_frame (sl: nat) (vcv vcp: Seq.seq e) (vcl vcvc: Seq.seq U32.t) (vci: Seq.seq U64.t) (n: nat)
                   (cs: Seq.seq SV.stack_claim) (vcv1: Seq.seq e)
  : Lemma (requires store_rep sl vcv vcp vcl vcvc vci n cs /\ Seq.length vcv == 256 /\ n <= 256 /\ Seq.length vcv1 == 256 /\
                    (forall (i: nat). 1 <= i /\ i < n ==> Seq.index vcv1 i == Seq.index vcv i))
          (ensures store_rep sl vcv1 vcp vcl vcvc vci n cs)
  = reveal_opaque (`%store_rep) store_rep

#push-options "--z3rlimit 200 --fuel 1 --ifuel 1"
/// The stacked opening up to WHIR's terminal check (`verify_stacked_opening_impl`), on the first `nc` values and
/// scales.
fn open_whir (w: warr) (wb: wbuf) (cv scales: A.array e) (n sl rate: SZ.t)
             (#pd: erased pdata) (#o: erased (option pstate)) (#f: erased (Seq.seq SV.stack_claim))
             (#vcv: erased (Seq.seq e)) (#vpt #vlam #voz: erased (Seq.seq e)) (#vgq: erased (Seq.seq U64.t))
             (#vbpt: erased (Seq.seq e)) (#vsc: erased (Seq.seq e))
requires world w pd o ** A.pts_to wb.pt vpt ** A.pts_to wb.lam vlam ** A.pts_to wb.oz voz ** A.pts_to wb.gq vgq **
         A.pts_to wb.bpt vbpt ** scr wb ** A.pts_to cv vcv ** A.pts_to scales vsc **
         pure (Some? o /\ nroots o + 5 <= SZ.v w.mr /\ lens vpt vlam voz vgq /\ Seq.length vbpt == 30 /\
               SZ.v n < 256 /\ Seq.length vcv == 256 /\ Seq.length vsc == 256 /\ Seq.length f == SZ.v n + 1 /\
               claim_values f (Seq.slice vcv 0 (SZ.v n + 1)))
returns r: wres
ensures exists* o' vpt' vlam' voz' vgq' vbpt' vsc'.
  world w pd o' ** A.pts_to wb.pt vpt' ** A.pts_to wb.lam vlam' ** A.pts_to wb.oz voz' ** A.pts_to wb.gq vgq' **
  A.pts_to wb.bpt vbpt' ** scr wb ** A.pts_to cv vcv ** A.pts_to scales vsc' **
  pure (Some? o /\ lens vpt' vlam' voz' vgq' /\ Seq.length vbpt' == 30 /\ Seq.length vsc' == 256 /\
        SZ.v n < 256 /\
        whir_pending (run (SW.verify_stacked_opening (SZ.v sl) (SZ.v rate) f) (Some?.v o)) r.wok r.wmv r.wclaim
                     (SW.stacked_basis (Seq.slice vsc' 0 (SZ.v n + 1)) f) (Gl.gsl vpt' 0 (SZ.v sl))
                     (Gl.glued_of (SZ.v sl) (SZ.v rate) vlam' voz' vgq' (nl1 (SZ.v sl))) o' /\
        (r.wok ==> SW.admissible (SZ.v sl) (SZ.v rate) /\
                   Gl.gsl vbpt' 0 (SZ.v sl) == rot (Gl.gsl vpt' 0 (SZ.v sl))))
{
  A.pts_to_len cv;
  A.pts_to_len scales;
  let nc = SZ.add n 1sz;
  let vals = Sub.sub cv 0sz nc;
  let sc = Sub.sub scales 0sz nc;
  let r = verify_stacked_opening_impl w wb sl rate nc vals sc #_ #_ #f;
  Sub.unsub_id cv 0 (SZ.v nc) vals;
  with vsc1. assert (A.pts_to sc vsc1);
  Sub.unsub scales 0 (SZ.v nc) sc;
  with vsc2. assert (A.pts_to scales vsc2);
  assert (pure (Seq.equal (Seq.slice vsc2 0 (SZ.v nc)) vsc1));
  nl_pos (SZ.v sl);
  r
}
#pop-options

#push-options "--z3rlimit 200 --fuel 1 --ifuel 1"
/// After WHIR: every claim's weight at the rotated point, the basis, WHIR's terminal check, then
/// `Transcript::finish`. `res` is the stacked opening's run.
fn open_finish (w: warr) (wb: wbuf) (s: store) (n: SZ.t) (vars: A.array U32.t) (idx: A.array U64.t)
               (sl rate: SZ.t) (z: A.array e) (inp: A.array e) (np: SZ.t) (co: A.array e)
               (scales weights frob: A.array e) (r: wres)
               (#pd: erased pdata) (#o: erased (option pstate)) (#lay: erased vlayout)
               (#claims: erased (Seq.seq SV.column_claim)) (#rt: erased e) (#rw: erased (Seq.seq e -> e))
               (#ood: erased SV.stack_claim) (#f: erased (Seq.seq SV.stack_claim))
               (#res: erased (option (unit & pstate)))
               (#vcv #vcp: erased (Seq.seq e)) (#vcl #vcvc: erased (Seq.seq U32.t)) (#vci: erased (Seq.seq U64.t))
               (#vc: erased (Seq.seq bool)) (#pv: perm) (#vv: erased (Seq.seq U32.t)) (#pi: perm)
               (#vi: erased (Seq.seq U64.t)) (#pz: perm) (#vz: erased (Seq.seq e)) (#pinp: perm)
               (#vinp: erased (Seq.seq e)) (#pco: perm) (#vco: erased (Seq.seq e))
               (#vpt #vlam #voz: erased (Seq.seq e)) (#vgq: erased (Seq.seq U64.t)) (#vbpt: erased (Seq.seq e))
               (#vsc #vw #vfr: erased (Seq.seq e))
requires world w pd o ** A.pts_to wb.pt vpt ** A.pts_to wb.lam vlam ** A.pts_to wb.oz voz ** A.pts_to wb.gq vgq **
         A.pts_to wb.bpt vbpt ** scr wb **
         A.pts_to s.cv vcv ** A.pts_to s.cp vcp ** A.pts_to s.cl vcl ** A.pts_to s.cvc vcvc ** A.pts_to s.ci vci **
         A.pts_to vars #pv vv ** A.pts_to idx #pi vi ** A.pts_to z #pz vz ** A.pts_to inp #pinp vinp **
         A.pts_to co #pco vco ** A.pts_to scales vsc ** A.pts_to weights vw ** A.pts_to frob vfr **
         pure (lens vpt vlam voz vgq /\ Seq.length vbpt == 30 /\
               store_rep (SZ.v sl) vcv vcp vcl vcvc vci (SZ.v n) (SV.seq_filter_map (on_stack lay) claims) /\
               SZ.v n < 256 /\ places_ok lay vc vv vi /\ lay.vstack_log == SZ.v sl /\ SZ.v sl <= 30 /\
               SZ.v sl <= Seq.length vz /\ fst ood == ML.eq_eval (Seq.slice vz 0 (SZ.v sl)) /\
               Seq.length vinp == SZ.v np /\ SZ.v np <= 64 /\ Seq.length vco == 64 /\
               (forall (rp: Seq.seq e). reveal rw rp == RS.ring_weight vinp rp vco) /\ open_lens vsc vw vfr /\
               r.wok /\ SW.admissible (SZ.v sl) (SZ.v rate) /\
               Gl.gsl vbpt 0 (SZ.v sl) == rot (Gl.gsl vpt 0 (SZ.v sl)) /\
               reveal f == stacked_claims ph lay rt rw claims ood /\
               whir_pending res r.wok r.wmv r.wclaim (SW.stacked_basis (Seq.slice vsc 0 (SZ.v n + 1)) f)
                 (Gl.gsl vpt 0 (SZ.v sl)) (Gl.glued_of (SZ.v sl) (SZ.v rate) vlam voz vgq (nl1 (SZ.v sl))) o)
returns ok: bool
ensures exists* vw' vfr'. world w pd o ** A.pts_to wb.pt vpt ** A.pts_to wb.lam vlam ** A.pts_to wb.oz voz **
  A.pts_to wb.gq vgq ** A.pts_to wb.bpt vbpt ** scr wb **
  A.pts_to s.cv vcv ** A.pts_to s.cp vcp ** A.pts_to s.cl vcl ** A.pts_to s.cvc vcvc ** A.pts_to s.ci vci **
  A.pts_to vars #pv vv ** A.pts_to idx #pi vi ** A.pts_to z #pz vz ** A.pts_to inp #pinp vinp **
  A.pts_to co #pco vco ** A.pts_to scales vsc ** A.pts_to weights vw' ** A.pts_to frob vfr' **
  pure (open_lens vsc vw' vfr' /\ ok == fin res)
{
  store_facts (SZ.v sl) vcv vcp vcl vcvc vci (SZ.v n) (SV.seq_filter_map (on_stack lay) claims);
  full_facts lay rt rw claims ood;
  let nc = SZ.add n 1sz;
  A.pts_to_len scales;
  A.pts_to_len weights;
  A.pts_to_len z;
  A.pts_to_len wb.bpt;
  let x = Sub.sub wb.bpt 0sz sl;
  let wv = Sub.sub weights 0sz nc;
  let zv = Sub.sub z 0sz sl;
  let sc = Sub.sub scales 0sz nc;
  weights_impl s n vars idx x sl zv inp np co wv frob #lay #claims #rt #rw #ood #_ #_ #_ #_ #_ #vc;
  let bv = stacked_basis_impl sc wv nc #f #(Seq.slice vbpt 0 (SZ.v sl));
  Sub.unsub_id z 0 (SZ.v sl) zv;
  Sub.unsub_id wb.bpt 0 (SZ.v sl) x;
  Sub.unsub weights 0 (SZ.v nc) wv;
  Sub.unsub_id scales 0 (SZ.v nc) sc;
  unfold (scr wb);
  nl_pos (SZ.v sl);
  let ok = whir_finish wb sl rate bv r;
  fold (scr wb);
  verify_whir_complete res r.wok r.wmv r.wclaim bv (SW.stacked_basis (Seq.slice vsc 0 (SZ.v nc)) f)
    (Gl.gsl vpt 0 (SZ.v sl)) (Gl.glued_of (SZ.v sl) (SZ.v rate) vlam voz vgq (nl1 (SZ.v sl))) o ok;
  if (ok) {
    w_finished w
  } else {
    false
  }
}
#pop-options

#push-options "--z3rlimit 200 --fuel 1 --ifuel 1"
/// `ve8`: the stacked opening, then `Transcript::finish`. Accepts exactly when the run of `ve8` succeeds with the
/// stream and the openings consumed.
fn open_impl (w: warr) (wb: wbuf) (s: store) (n: SZ.t) (vars: A.array U32.t) (idx: A.array U64.t)
             (sl rate: SZ.t) (z: A.array e) (ov: e) (inp: A.array e) (np: SZ.t) (co: A.array e) (rt: e)
             (scales weights frob: A.array e)
             (#pd: erased pdata) (#o: erased (option pstate)) (#lay: erased vlayout)
             (#claims: erased (Seq.seq SV.column_claim)) (#rw: erased (Seq.seq e -> e))
             (#vcv #vcp: erased (Seq.seq e)) (#vcl #vcvc: erased (Seq.seq U32.t)) (#vci: erased (Seq.seq U64.t))
             (#vc: erased (Seq.seq bool)) (#pv: perm) (#vv: erased (Seq.seq U32.t)) (#pi: perm)
             (#vi: erased (Seq.seq U64.t)) (#pz: perm) (#vz: erased (Seq.seq e)) (#pinp: perm)
             (#vinp: erased (Seq.seq e)) (#pco: perm) (#vco: erased (Seq.seq e))
             (#vpt #vlam #voz: erased (Seq.seq e)) (#vgq: erased (Seq.seq U64.t)) (#vbpt: erased (Seq.seq e))
             (#vsc #vw #vfr: erased (Seq.seq e))
requires world w pd o ** A.pts_to wb.pt vpt ** A.pts_to wb.lam vlam ** A.pts_to wb.oz voz ** A.pts_to wb.gq vgq **
         A.pts_to wb.bpt vbpt ** scr wb **
         A.pts_to s.cv vcv ** A.pts_to s.cp vcp ** A.pts_to s.cl vcl ** A.pts_to s.cvc vcvc ** A.pts_to s.ci vci **
         A.pts_to vars #pv vv ** A.pts_to idx #pi vi ** A.pts_to z #pz vz ** A.pts_to inp #pinp vinp **
         A.pts_to co #pco vco ** A.pts_to scales vsc ** A.pts_to weights vw ** A.pts_to frob vfr **
         pure (Some? o /\ nroots o + 5 <= SZ.v w.mr /\ lens vpt vlam voz vgq /\ Seq.length vbpt == 30 /\
               store_rep (SZ.v sl) vcv vcp vcl vcvc vci (SZ.v n) (SV.seq_filter_map (on_stack lay) claims) /\
               SZ.v n < 256 /\ places_ok lay vc vv vi /\ lay.vstack_log == SZ.v sl /\ SZ.v sl <= 30 /\
               SZ.v sl <= Seq.length vz /\ Seq.length vinp == SZ.v np /\ SZ.v np <= 64 /\ Seq.length vco == 64 /\
               (forall (rp: Seq.seq e). reveal rw rp == RS.ring_weight vinp rp vco) /\ open_lens vsc vw vfr)
returns r: bool
ensures exists* o' vpt' vlam' voz' vgq' vbpt' vcv' vsc' vw' vfr'.
  world w pd o' ** A.pts_to wb.pt vpt' ** A.pts_to wb.lam vlam' ** A.pts_to wb.oz voz' ** A.pts_to wb.gq vgq' **
  A.pts_to wb.bpt vbpt' ** scr wb **
  A.pts_to s.cv vcv' ** A.pts_to s.cp vcp ** A.pts_to s.cl vcl ** A.pts_to s.cvc vcvc ** A.pts_to s.ci vci **
  A.pts_to vars #pv vv ** A.pts_to idx #pi vi ** A.pts_to z #pz vz ** A.pts_to inp #pinp vinp **
  A.pts_to co #pco vco ** A.pts_to scales vsc' ** A.pts_to weights vw' ** A.pts_to frob vfr' **
  pure (Some? o /\ SZ.v sl <= Seq.length vz /\
        lens vpt' vlam' voz' vgq' /\ Seq.length vbpt' == 30 /\ Seq.length vcv' == 256 /\ open_lens vsc' vw' vfr' /\
        r == fin (run (ve8 ph lay (SZ.v rate) (ML.eq_eval (Seq.slice vz 0 (SZ.v sl)), ov) claims (rt, reveal rw))
                      (Some?.v o)))
{
  let ood : erased SV.stack_claim = hide (ML.eq_eval (Seq.slice vz 0 (SZ.v sl)), ov);
  let f : erased (Seq.seq SV.stack_claim) = hide (stacked_claims ph lay rt rw claims ood);
  run_ve8 lay (SZ.v rate) ood claims rt rw (Some?.v o);
  full_facts lay rt rw claims ood;
  store_facts (SZ.v sl) vcv vcp vcl vcvc vci (SZ.v n) (SV.seq_filter_map (on_stack lay) claims);
  A.(s.cv.(0sz) <- rt);
  A.(s.cv.(n) <- ov);
  with vcv1. assert (A.pts_to s.cv vcv1);
  values_ok lay rt rw claims ood vcv vcp vcl vcvc vci (SZ.v n) vcv1;
  store_cv_frame (SZ.v sl) vcv vcp vcl vcvc vci (SZ.v n) (SV.seq_filter_map (on_stack lay) claims) vcv1;
  let r = open_whir w wb s.cv scales n sl rate #_ #_ #f;
  if (not r.wok) {
    false
  } else {
    open_finish w wb s n vars idx sl rate z inp np co scales weights frob r #_ #_ #lay #claims #(hide rt) #rw #ood #f
      #(hide (run (SW.verify_stacked_opening (SZ.v sl) (SZ.v rate) f) (Some?.v o))) #_ #_ #_ #_ #_ #vc
  }
}
#pop-options
