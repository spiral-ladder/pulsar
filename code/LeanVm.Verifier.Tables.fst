module LeanVm.Verifier.Tables

/// Steps 3 and 4: the bus (`LeanVm.Bus.verify_bus_balance_impl`, its bytecode check `computedBytecodeValue`), then
/// the table phase the bus leaves to its caller (`tablePhase`: the grind, `xi`, its powers, the target) and the table
/// sumcheck, the bus's and the tables' claims into the store, then `public_impl`. Proved against `run` of
/// `LeanVm.Spec.Top.ve3` and `ve4`.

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
open LeanVm.Verifier.TableClaims
open LeanVm.Verifier.Keccak

module A = Pulse.Lib.Array
module SZ = FStar.SizeT
module Seq = FStar.Seq
module U32 = FStar.UInt32
module U64 = FStar.UInt64
module R = Pulse.Lib.Reference
module SV = LeanVm.Spec.Verifier
module SC = LeanVm.Spec.Sumcheck
module ML = LeanVm.Spec.Multilinear
module SB = LeanVm.Spec.Bus
module BC = LeanVm.Spec.Bytecode
module L = LeanVm.Layout
module MI = LeanVm.Multilinear
module G = LeanVm.Bus.Gkr
module BF = LeanVm.Bus.Forms
module TR = LeanVm.Bus.TableRun
module TB = LeanVm.Bus.Table
module TS = LeanVm.Bus.TableSpec
module VS = LeanVm.Verifier.Sizes
module Sub = Hacl.Impl.Sub

/// {2 The table phase}

let ncons () : Lemma (n_constraints_sum == 2 /\ ph.SV.n_constraints == 2 /\ ph.SV.n_trees == 3) =
  assert (Seq.length (SB.jump_constraints (Seq.create 14 zero)) == 2)

let grind4 () : Lemma (SC.grinding_bits 4 == 0) = assert_norm (SC.grinding_bits 4 == 0)

let rec max_ge (acc: nat) (hs: Seq.seq nat) (t: nat)
  : Lemma (ensures acc <= SB.max_from acc hs /\ (t < Seq.length hs ==> Seq.index hs t <= SB.max_from acc hs))
          (decreases Seq.length hs)
  = if Seq.length hs = 0 then ()
    else begin
      let acc' = if acc >= Seq.head hs then acc else Seq.head hs in
      max_ge acc' (Seq.tail hs) (if t > 0 then t - 1 else 0)
    end

/// The table phase's run, step by step: no grind (`grinding_bits 4` is `0`), `xi`, then the table sumcheck.
let run_tp (lay: vlayout) (bus: SV.bus_result forms_t) (s: pstate)
  : Lemma (run (SV.table_phase ph lay bus) s ==
           (let (xi, s1) = Some?.v (run sample_challenge s) in
            let xp = ML.powers xi 5 in
            run (inst_tables lay.vheights bus.SV.forms (Seq.slice xp 0 2) (Seq.slice xp 2 5) bus.SV.bus_point
                             (ML.dot (Seq.slice xp 2 5) bus.SV.totals)) s1))
  = ncons ();
    grind4 ();
    tp_eq ph lay bus;
    run_bind (grind_pow 0) (tp1 ph lay bus 5) s;
    run_bind sample_challenge (tp2 ph lay bus 5) s;
    let (xi, _) = Some?.v (run sample_challenge s) in
    LeanVm.Whir.Glue.powers_from_len one xi 5

let run_tables (heights: Seq.seq nat) (forms: forms_t) (cp fp point: Seq.seq e) (target: e) (s: pstate)
  : Lemma (run (inst_tables heights forms cp fp point target) s ==
           (match run (SB.table_sumcheck SB.tables heights forms cp fp point target) s with
            | None -> None
            | Some (l, s1) -> Some (Seq.seq_of_list l, s1)))
  = run_bind (SB.table_sumcheck SB.tables heights forms cp fp point target) rows_seq s

/// {2 Step 4}

/// The `KECCAK` table's row of the table sumcheck's result.
let evals5 (vtpt: Seq.seq e) (vh: Seq.seq U32.t) (vev: Seq.seq e) (mh: nat)
  : Lemma (requires Seq.length vtpt == 30 /\ Seq.length vh == 6 /\ Seq.length vev == 153 /\
                    (forall (t: nat). t < 6 ==> U32.v (Seq.index vh t) <= 30) /\
                    mh == SB.max_from 0 (L.nats32 vh) /\ mh <= 30)
          (ensures SV.get_d (evals_of (Seq.slice vtpt 0 mh) (L.nats32 vh) vev) 5 (Seq.empty, Seq.empty) ==
                   (Seq.slice vtpt 0 (U32.v (Seq.index vh 5)), Seq.slice vev 61 153))
  = evals_index (Seq.slice vtpt 0 mh) (L.nats32 vh) vev 5;
    max_ge 0 (L.nats32 vh) 5;
    table_consts ();
    assert (Seq.equal (SB.take_s (Seq.slice vtpt 0 mh) (U32.v (Seq.index vh 5))) (Seq.slice vtpt 0 (U32.v (Seq.index vh 5))))

let mn (a b: nat) : nat = if a <= b then a else b

#push-options "--z3rlimit 200 --fuel 1 --ifuel 1"
/// `tablePhase`: no grind (`grinding_bits 4` is `0`), `xi`, its powers, the target, then the table sumcheck. On
/// success the run returns the tables' rows, `evals_of` the point and the evaluations in memory.
fn tphase_impl (w: warr) (sb: TR.sbuf) (xp: A.array e) (heights: A.array U32.t) (pt wts sel tot: A.array e)
               (depth: U32.t) (beta: e)
               (#pd: erased pdata) (#o: erased (option pstate)) (#lay: erased vlayout)
               (#bus: erased (SV.bus_result forms_t)) (#phg: perm) (#vh: erased (Seq.seq U32.t))
               (#vpt #vw #vsel #vtot: erased (Seq.seq e))
               (#vch #vtpt #vtvl #vev #vxp: erased (Seq.seq e)) (#vtfl: erased (Seq.seq bool))
requires world w pd o **
         A.pts_to sb.TR.ch vch ** A.pts_to sb.TR.tpt vtpt ** A.pts_to sb.TR.tfl vtfl ** A.pts_to sb.TR.tvl vtvl **
         A.pts_to sb.TR.ev vev ** A.pts_to xp vxp ** A.pts_to heights #phg vh **
         A.pts_to pt vpt ** A.pts_to wts vw ** A.pts_to sel vsel ** A.pts_to tot vtot **
         pure (Some? o /\ lay.vheights == L.nats32 vh /\ Seq.length vh == 6 /\
               (forall (t: nat). t < 6 ==> U32.v (Seq.index vh t) <= 30) /\
               Seq.length vch == 30 /\ Seq.length vtpt == 30 /\ Seq.length vtfl == 30 /\ TR.all_false vtfl /\
               Seq.length vtvl == 30 /\ Seq.length vev == 153 /\ Seq.length vxp == 5 /\
               Seq.length vpt == 63 /\ U32.v depth <= 63 /\ Seq.length vw == 16 /\ Seq.length vsel == 153 /\
               Seq.length vtot == 3 /\
               bus.SV.bus_point == G.gsl vpt (U32.v depth) /\ bus.SV.totals == reveal vtot /\
               BF.forms_rep bus.SV.forms vw beta vsel)
returns ok: bool
ensures exists* o' vch' vtpt' vev' vxp'. world w pd o' **
  A.pts_to sb.TR.ch vch' ** A.pts_to sb.TR.tpt vtpt' ** A.pts_to sb.TR.tfl vtfl ** A.pts_to sb.TR.tvl vtvl **
  A.pts_to sb.TR.ev vev' ** A.pts_to xp vxp' ** A.pts_to heights #phg vh **
  A.pts_to pt vpt ** A.pts_to wts vw ** A.pts_to sel vsel ** A.pts_to tot vtot **
  pure (Some? o /\ Seq.length vch' == 30 /\ Seq.length vtpt' == 30 /\ Seq.length vev' == 153 /\
        Seq.length vxp' == 5 /\
        (ok ==> Some? o' /\ nroots o' == nroots o /\
                run (SV.table_phase ph lay bus) (Some?.v o) ==
                  Some (evals_of (G.gsl vtpt' (SB.max_from 0 (L.nats32 vh))) (L.nats32 vh) vev', Some?.v o')) /\
        (not ok ==> run (SV.table_phase ph lay bus) (Some?.v o) == None))
{
  let s0 : erased pstate = hide (Some?.v (reveal o));
  run_tp lay bus s0;
  let xi = w_sample w;
  with o1. assert (world w pd o1);
  MI.powers_impl xi 5sz xp;
  LeanVm.Whir.Glue.powers_from_len one xi 5;
  with vxp1. assert (A.pts_to xp vxp1);
  A.pts_to_len xp;
  A.pts_to_len tot;
  A.share xp;
  let cpv = Sub.sub xp #(1.0R /. 2.0R) 0sz 2sz;
  let fpv = Sub.sub xp #(1.0R /. 2.0R) 2sz 5sz;
  let tg = MI.dot_impl fpv tot 3sz;
  assert (pure (tg == ML.dot (Seq.slice vxp1 2 5) vtot));
  let ok = TR.table_sumcheck_impl w sb heights cpv fpv pt wts sel depth beta tg (hide bus.SV.forms);
  Sub.unsub_id xp 0 2 cpv;
  Sub.unsub_id xp 2 5 fpv;
  A.gather xp;
  run_tables lay.vheights bus.SV.forms (Seq.slice vxp1 0 2) (Seq.slice vxp1 2 5) bus.SV.bus_point tg (st_of o1 s0);
  ok
}
#pop-options

#push-options "--z3rlimit 100"
/// The bus's four claims and the tables' 153 into an empty store: the claims of `ve5`.
fn tclaims_impl (s: store) (com: A.array bool) (vars: A.array U32.t) (idx: A.array U64.t) (heights: A.array U32.t)
                (pt mem: A.array e) (tpt ev: A.array e) (depth: U32.t) (mf bf: e) (lm lb: U32.t)
                (#lay: erased vlayout) (#bus: erased (SV.bus_result forms_t))
                (#vcv #vcp: erased (Seq.seq e)) (#vcl #vcvc: erased (Seq.seq U32.t)) (#vci: erased (Seq.seq U64.t))
                (#pc: perm) (#vc: erased (Seq.seq bool)) (#pv: perm) (#vv: erased (Seq.seq U32.t)) (#pi: perm)
                (#vi: erased (Seq.seq U64.t)) (#phg: perm) (#vh: erased (Seq.seq U32.t))
                (#vpt #vmem #vtpt #vev: erased (Seq.seq e))
requires A.pts_to s.cv vcv ** A.pts_to s.cp vcp ** A.pts_to s.cl vcl ** A.pts_to s.cvc vcvc ** A.pts_to s.ci vci **
         A.pts_to com #pc vc ** A.pts_to vars #pv vv ** A.pts_to idx #pi vi ** A.pts_to heights #phg vh **
         A.pts_to pt vpt ** A.pts_to mem vmem ** A.pts_to tpt vtpt ** A.pts_to ev vev **
         pure (store_lens vcv vcp vcl vcvc vci /\ places_ok lay vc vv vi /\ Seq.length vh == 6 /\
               (forall (t: nat). t < 6 ==> U32.v (Seq.index vh t) <= 30) /\
               Seq.length vtpt == 30 /\ Seq.length vev == 153 /\ Seq.length vpt == 63 /\ U32.v depth <= 63 /\
               Seq.length vmem == 2 /\ U32.v lm <= 30 /\ U32.v lb <= 30 /\
               bus.SV.bus_claims == bus_claims4 (Seq.slice vpt 0 (mn (U32.v lm) (U32.v depth)))
                                                (Seq.slice vpt 0 (mn (U32.v lb) (U32.v depth)))
                                                (Seq.index vmem 0) (Seq.index vmem 1) mf bf)
returns n: SZ.t
ensures exists* vcv' vcp' vcl' vcvc' vci'.
  A.pts_to s.cv vcv' ** A.pts_to s.cp vcp' ** A.pts_to s.cl vcl' ** A.pts_to s.cvc vcvc' ** A.pts_to s.ci vci' **
  A.pts_to com #pc vc ** A.pts_to vars #pv vv ** A.pts_to idx #pi vi ** A.pts_to heights #phg vh **
  A.pts_to pt vpt ** A.pts_to mem vmem ** A.pts_to tpt vtpt ** A.pts_to ev vev **
  pure (SZ.v n <= 158 /\ Seq.length vtpt == 30 /\ Seq.length vev == 153 /\ Seq.length vh == 6 /\
        U32.v (Seq.index vh 5) <= 30 /\
        store_rep lay.vstack_log vcv' vcp' vcl' vcvc' vci' (SZ.v n)
          (SV.seq_filter_map (on_stack lay)
            (Seq.append bus.SV.bus_claims
              (SV.table_column_claims ph
                (evals_of (G.gsl vtpt (SB.max_from 0 (L.nats32 vh))) (L.nats32 vh) vev)))) /\
        SV.get_d (evals_of (G.gsl vtpt (SB.max_from 0 (L.nats32 vh))) (L.nats32 vh) vev) 5 (Seq.empty, Seq.empty) ==
          (Seq.slice vtpt 0 (U32.v (Seq.index vh 5)), Seq.slice vev 61 153))
{
  let mh = TB.max_height heights;
  let dz = SZ.uint32_to_sizet depth;
  let lmz = SZ.uint32_to_sizet lm;
  let lbz = SZ.uint32_to_sizet lb;
  let ml = (if SZ.lte lmz dz then lmz else dz);
  let bl = (if SZ.lte lbz dz then lbz else dz);
  let n4 = bus_claims_impl s com vars idx pt mem ml bl mf bf #lay;
  let n = table_claims_impl s n4 com vars idx heights tpt ev mh #lay #(bus.SV.bus_claims);
  let tp : erased (Seq.seq e) = hide (Seq.slice vtpt 0 (SZ.v mh));
  assert (pure (G.gsl vtpt (SZ.v mh) == reveal tp));
  tcc_eq tp (L.nats32 vh) vev;
  evals5 vtpt vh vev (SZ.v mh);
  n
}
#pop-options

#push-options "--z3rlimit 200 --fuel 1 --ifuel 1"
/// `ve4`: the table phase and the table sumcheck, the bus's and the tables' claims into the store, then
/// `public_impl`. The bus's result is in memory: its point `pt[0, depth)`, its totals, its forms as `forms_rep`, its
/// claims from `mem`, `mf`, `bf`.
fn tables_impl (w: warr) (wb: wbuf) (kb: kbufs) (pb: pbufs) (sb: TR.sbuf) (xp: A.array e) (s: store)
               (com: A.array bool) (vars: A.array U32.t) (idx: A.array U64.t) (heights: A.array U32.t)
               (pt wts sel tot mem: A.array e) (depth: U32.t) (beta mf bf: e) (lm lb: U32.t) (sl rate: SZ.t)
               (z: A.array e) (ov: e) (target: R.ref e) (pub: A.array U64.t)
               (#pd: erased pdata) (#o: erased (option pstate)) (#lay: erased vlayout)
               (#bus: erased (SV.bus_result forms_t))
               (#vcv #vcp: erased (Seq.seq e)) (#vcl #vcvc: erased (Seq.seq U32.t)) (#vci: erased (Seq.seq U64.t))
               (#pc: perm) (#vc: erased (Seq.seq bool)) (#pv: perm) (#vv: erased (Seq.seq U32.t)) (#pi: perm)
               (#vi: erased (Seq.seq U64.t)) (#phg: perm) (#vh: erased (Seq.seq U32.t))
               (#vpt #vw #vsel #vtot #vmem: erased (Seq.seq e)) (#pz: perm) (#vz: erased (Seq.seq e)) (#vt: erased e)
               (#pp: perm) (#vpub: erased (Seq.seq U64.t))
               (#vch #vtpt #vtvl #vev #vxp: erased (Seq.seq e)) (#vtfl: erased (Seq.seq bool))
requires world w pd o ** wscr wb ** kscr kb ** pscr pb **
         A.pts_to sb.TR.ch vch ** A.pts_to sb.TR.tpt vtpt ** A.pts_to sb.TR.tfl vtfl ** A.pts_to sb.TR.tvl vtvl **
         A.pts_to sb.TR.ev vev ** A.pts_to xp vxp **
         A.pts_to s.cv vcv ** A.pts_to s.cp vcp ** A.pts_to s.cl vcl ** A.pts_to s.cvc vcvc ** A.pts_to s.ci vci **
         A.pts_to com #pc vc ** A.pts_to vars #pv vv ** A.pts_to idx #pi vi ** A.pts_to heights #phg vh **
         A.pts_to pt vpt ** A.pts_to wts vw ** A.pts_to sel vsel ** A.pts_to tot vtot ** A.pts_to mem vmem **
         A.pts_to z #pz vz ** R.pts_to target vt ** A.pts_to pub #pp vpub **
         pure (Some? o /\ nroots o + 5 <= SZ.v w.mr /\ store_lens vcv vcp vcl vcvc vci /\ places_ok lay vc vv vi /\
               lay.vstack_log == SZ.v sl /\ SZ.v sl <= 30 /\ SZ.v sl <= Seq.length vz /\ Seq.length vpub == 4 /\
               lay.vheights == L.nats32 vh /\ Seq.length vh == 6 /\
               (forall (t: nat). t < 6 ==> U32.v (Seq.index vh t) <= 30) /\ 9 <= U32.v (Seq.index vh 5) /\
               Seq.length vch == 30 /\ Seq.length vtpt == 30 /\ Seq.length vtfl == 30 /\ TR.all_false vtfl /\
               Seq.length vtvl == 30 /\ Seq.length vev == 153 /\ Seq.length vxp == 5 /\
               Seq.length vpt == 63 /\ U32.v depth <= 63 /\ Seq.length vw == 16 /\ Seq.length vsel == 153 /\
               Seq.length vtot == 3 /\ Seq.length vmem == 2 /\ U32.v lm <= 30 /\ U32.v lb <= 30 /\
               bus.SV.bus_point == G.gsl vpt (U32.v depth) /\ bus.SV.totals == reveal vtot /\
               BF.forms_rep bus.SV.forms vw beta vsel /\
               bus.SV.bus_claims == bus_claims4 (Seq.slice vpt 0 (mn (U32.v lm) (U32.v depth)))
                                                (Seq.slice vpt 0 (mn (U32.v lb) (U32.v depth)))
                                                (Seq.index vmem 0) (Seq.index vmem 1) mf bf)
returns r: bool
ensures exists* o' vcv' vcp' vcl' vcvc' vci' vt' vch' vtpt' vev' vxp'.
  world w pd o' ** wscr wb ** kscr kb ** pscr pb **
  A.pts_to sb.TR.ch vch' ** A.pts_to sb.TR.tpt vtpt' ** A.pts_to sb.TR.tfl vtfl ** A.pts_to sb.TR.tvl vtvl **
  A.pts_to sb.TR.ev vev' ** A.pts_to xp vxp' **
  A.pts_to s.cv vcv' ** A.pts_to s.cp vcp' ** A.pts_to s.cl vcl' ** A.pts_to s.cvc vcvc' ** A.pts_to s.ci vci' **
  A.pts_to com #pc vc ** A.pts_to vars #pv vv ** A.pts_to idx #pi vi ** A.pts_to heights #phg vh **
  A.pts_to pt vpt ** A.pts_to wts vw ** A.pts_to sel vsel ** A.pts_to tot vtot ** A.pts_to mem vmem **
  A.pts_to z #pz vz ** R.pts_to target vt' ** A.pts_to pub #pp vpub **
  pure (Some? o /\ SZ.v sl <= Seq.length vz /\ store_lens vcv' vcp' vcl' vcvc' vci' /\
        Seq.length vch' == 30 /\ Seq.length vtpt' == 30 /\ Seq.length vev' == 153 /\ Seq.length vxp' == 5 /\
        r == fin (run (ve4 ph vpub lay (SZ.v rate) (ML.eq_eval (Seq.slice vz 0 (SZ.v sl)), ov) bus) (Some?.v o)))
{
  let s0 : erased pstate = hide (Some?.v (reveal o));
  let ood : erased SV.stack_claim = hide (ML.eq_eval (Seq.slice vz 0 (SZ.v sl)), ov);
  run_bind (SV.table_phase ph lay bus) (ve5 ph vpub lay (SZ.v rate) ood bus) s0;
  let ok = tphase_impl w sb xp heights pt wts sel tot depth beta #_ #_ #lay #bus;
  if (not ok) {
    false
  } else {
    with vtpt2 vev2. assert (A.pts_to sb.TR.tpt vtpt2 ** A.pts_to sb.TR.ev vev2);
    let n = tclaims_impl s com vars idx heights pt mem sb.TR.tpt sb.TR.ev depth mf bf lm lb #lay #bus;
    public_impl w wb kb pb s n com vars idx heights sb.TR.tpt sb.TR.ev sl rate z ov target pub
      #_ #_ #lay #bus #(hide (evals_of (G.gsl vtpt2 (SB.max_from 0 (L.nats32 vh))) (L.nats32 vh) vev2))
  }
}
#pop-options

/// {2 Step 3}

/// The frame's `computedBytecodeValue` is the bus module's check.
let cbv_eq (wd: Seq.seq k) (p: Seq.seq e) (v: e)
  : Lemma (SV.computed_bytecode_value ph wd p v == SB.require_of BC.computed_bytecode_value wd p v)
  = VS.seq_map_index SV.of_k wd;
    assert (Seq.equal (SV.seq_map SV.of_k wd) (BC.words_e wd))

let bus_bv_eq (lay: SB.layout) (s: pstate)
  : Lemma (run (SB.verify_bus_balance 6 SB.padding_of (SV.computed_bytecode_value ph) lay) s ==
           run (SB.verify_bus_balance 6 SB.padding_of (SB.require_of BC.computed_bytecode_value) lay) s)
  = run_bind (SB.bus_reads lay) (SB.bus_finish 6 SB.padding_of (SV.computed_bytecode_value ph) lay) s;
    run_bind (SB.bus_reads lay) (SB.bus_finish 6 SB.padding_of (SB.require_of BC.computed_bytecode_value) lay) s;
    match run (SB.bus_reads lay) s with
    | None -> ()
    | Some (r, _) -> cbv_eq lay.SB.bytecode r.SB.share_point r.SB.share_value

/// The bus's result as the frame sees it.
let bus_of (res: SB.bus_result) : SV.bus_result forms_t =
  { SV.bus_point = res.SB.gkr_point; SV.totals = res.SB.totals; SV.forms = res.SB.forms;
    SV.bus_claims = SV.seq_map bus_claim_conv res.SB.claims }

let run_inst_bus (lay: vlayout) (s: pstate)
  : Lemma (run (inst_bus (SV.computed_bytecode_value ph) lay) s ==
           (match run (SB.verify_bus_balance 6 SB.padding_of (SB.require_of BC.computed_bytecode_value) lay.vbus) s with
            | None -> None
            | Some (res, s1) -> Some (bus_of res, s1)))
  = bus_bv_eq lay.vbus s;
    run_bind (SB.verify_bus_balance 6 SB.padding_of (SV.computed_bytecode_value ph) lay.vbus) bus_conv s

/// What `bus_of` keeps of the bus's tail, from the reads.
let bus_tail_facts (lm lb: U32.t) (bc: Seq.seq k) (vh: Seq.seq U32.t) (vr: Seq.seq U64.t)
                   (vw vpt vtv vmem vslot: Seq.seq e) (r: LeanVm.Bus.Share.rres)
  : Lemma (requires Seq.length vpt == 63 /\ U32.v r.LeanVm.Bus.Share.bdepth <= 63 /\ Seq.length vmem == 2)
          (ensures (let res = SB.bus_tail 6 SB.padding_of (LeanVm.Bus.Side.lay_of (U32.v lm) (U32.v lb) bc vh vr)
                                (LeanVm.Bus.Share.reads_of (U32.v lb) vw vpt vtv vmem vslot r) in
                    let d = U32.v r.LeanVm.Bus.Share.bdepth in
                    (bus_of res).SV.bus_point == G.gsl vpt d /\
                    (bus_of res).SV.bus_claims ==
                      bus_claims4 (Seq.slice vpt 0 (mn (U32.v lm) d)) (Seq.slice vpt 0 (mn (U32.v lb) d))
                                  (Seq.index vmem 0) (Seq.index vmem 1) r.LeanVm.Bus.Share.bmf r.LeanVm.Bus.Share.bbf))
  = let d = U32.v r.LeanVm.Bus.Share.bdepth in
    take_prefix vpt d (U32.v lm);
    take_prefix vpt d (U32.v lb);
    bus_claims_eq (Seq.slice vpt 0 (mn (U32.v lm) d)) (Seq.slice vpt 0 (mn (U32.v lb) d)) vmem
      r.LeanVm.Bus.Share.bmf r.LeanVm.Bus.Share.bbf

/// The bus's arrays.
noeq type bbufs = {
  rb: LeanVm.Bus.Share.rbuf;
  tb: LeanVm.Bus.Totals.tbuf;
  sb: TR.sbuf;
  cur: A.array e;
  sp: A.array e;
  sel: A.array e;
  tot: A.array e;
  xp: A.array e;
}

/// Their sizes; `cur` holds half the bytecode.
let bscr (b: bbufs) (wlen: nat) : slprop =
  exists* (vtv vpt vw vmem vslot vch vtpt vtvl vev vcur vsp vsel vtot vxp: Seq.seq e) (vtfl: Seq.seq bool).
    LeanVm.Bus.Share.rscratch b.rb ** LeanVm.Bus.Totals.tscratch b.tb **
    A.pts_to b.rb.LeanVm.Bus.Share.g.G.vals vtv ** A.pts_to b.rb.LeanVm.Bus.Share.g.G.pt vpt **
    A.pts_to b.rb.LeanVm.Bus.Share.wts vw ** A.pts_to b.rb.LeanVm.Bus.Share.mem vmem **
    A.pts_to b.rb.LeanVm.Bus.Share.slot vslot **
    A.pts_to b.sb.TR.ch vch ** A.pts_to b.sb.TR.tpt vtpt ** A.pts_to b.sb.TR.tfl vtfl ** A.pts_to b.sb.TR.tvl vtvl **
    A.pts_to b.sb.TR.ev vev ** A.pts_to b.cur vcur ** A.pts_to b.sp vsp ** A.pts_to b.sel vsel **
    A.pts_to b.tot vtot ** A.pts_to b.xp vxp **
    pure (Seq.length vtv == 3 /\ Seq.length vpt == 63 /\ Seq.length vw == 16 /\ Seq.length vmem == 2 /\
          Seq.length vslot == 4 /\ Seq.length vch == 30 /\ Seq.length vtpt == 30 /\ Seq.length vtfl == 30 /\
          TR.all_false vtfl /\ Seq.length vtvl == 30 /\ Seq.length vev == 153 /\ Seq.length vcur == wlen / 2 /\
          Seq.length vsp == 34 /\ Seq.length vsel == 153 /\ Seq.length vtot == 3 /\ Seq.length vxp == 5)

#push-options "--z3rlimit 200 --fuel 1 --ifuel 1"
/// `ve3`: the bus, then `tables_impl`.
fn bus_impl (w: warr) (wb: wbuf) (kb: kbufs) (pb: pbufs) (bb: bbufs) (s: store) (com: A.array bool)
            (vars: A.array U32.t) (idx: A.array U64.t) (heights: A.array U32.t) (rows: A.array U64.t)
            (words: A.array U64.t) (wlen: SZ.t) (lm lb: U32.t) (sl rate: SZ.t) (z: A.array e) (ov: e)
            (target: R.ref e) (pub: A.array U64.t)
            (#pd: erased pdata) (#o: erased (option pstate)) (#lay: erased vlayout)
            (#vcv #vcp: erased (Seq.seq e)) (#vcl #vcvc: erased (Seq.seq U32.t)) (#vci: erased (Seq.seq U64.t))
            (#pc: perm) (#vc: erased (Seq.seq bool)) (#pv: perm) (#vv: erased (Seq.seq U32.t)) (#pi: perm)
            (#vi: erased (Seq.seq U64.t)) (#phg: perm) (#vh: erased (Seq.seq U32.t)) (#pr: perm)
            (#vr: erased (Seq.seq U64.t)) (#pw: perm) (#vwords: erased (Seq.seq U64.t)) (#pz: perm)
            (#vz: erased (Seq.seq e)) (#vt: erased e) (#pp: perm) (#vpub: erased (Seq.seq U64.t))
requires world w pd o ** wscr wb ** kscr kb ** pscr pb ** bscr bb (SZ.v wlen) **
         A.pts_to s.cv vcv ** A.pts_to s.cp vcp ** A.pts_to s.cl vcl ** A.pts_to s.cvc vcvc ** A.pts_to s.ci vci **
         A.pts_to com #pc vc ** A.pts_to vars #pv vv ** A.pts_to idx #pi vi ** A.pts_to heights #phg vh **
         A.pts_to rows #pr vr ** A.pts_to words #pw vwords **
         A.pts_to z #pz vz ** R.pts_to target vt ** A.pts_to pub #pp vpub **
         pure (Some? o /\ nroots o + 5 <= SZ.v w.mr /\ store_lens vcv vcp vcl vcvc vci /\ places_ok lay vc vv vi /\
               lay.vstack_log == SZ.v sl /\ SZ.v sl <= 30 /\ SZ.v sl <= Seq.length vz /\ Seq.length vpub == 4 /\
               LeanVm.Bus.Side.sizes_ok lm lb vh /\ Seq.length vr == 6 /\ 9 <= U32.v (Seq.index vh 5) /\
               lay.vbus == LeanVm.Bus.Side.lay_of (U32.v lm) (U32.v lb) vwords vh vr /\
               lay.vheights == L.nats32 vh /\ SZ.v wlen == Seq.length vwords /\
               Seq.length vwords == pow2 (U32.v lb + 4))
returns r: bool
ensures exists* o' vcv' vcp' vcl' vcvc' vci' vt'.
  world w pd o' ** wscr wb ** kscr kb ** pscr pb ** bscr bb (SZ.v wlen) **
  A.pts_to s.cv vcv' ** A.pts_to s.cp vcp' ** A.pts_to s.cl vcl' ** A.pts_to s.cvc vcvc' ** A.pts_to s.ci vci' **
  A.pts_to com #pc vc ** A.pts_to vars #pv vv ** A.pts_to idx #pi vi ** A.pts_to heights #phg vh **
  A.pts_to rows #pr vr ** A.pts_to words #pw vwords **
  A.pts_to z #pz vz ** R.pts_to target vt' ** A.pts_to pub #pp vpub **
  pure (Some? o /\ SZ.v sl <= Seq.length vz /\ store_lens vcv' vcp' vcl' vcvc' vci' /\
        r == fin (run (ve3 ph (SV.computed_bytecode_value ph) vpub lay (SZ.v rate)
                           (ML.eq_eval (Seq.slice vz 0 (SZ.v sl)), ov)) (Some?.v o)))
{
  let s0 : erased pstate = hide (Some?.v (reveal o));
  let ood : erased SV.stack_claim = hide (ML.eq_eval (Seq.slice vz 0 (SZ.v sl)), ov);
  run_bind (inst_bus (SV.computed_bytecode_value ph) lay) (ve4 ph vpub lay (SZ.v rate) ood) s0;
  run_inst_bus lay s0;
  unfold (bscr bb (SZ.v wlen));
  A.pts_to_len bb.cur;
  A.pts_to_len bb.tot;
  let r = LeanVm.Bus.verify_bus_balance_impl w bb.rb bb.tb lm lb heights rows words wlen bb.cur bb.sp bb.sel bb.tot;
  A.pts_to_len bb.cur;
  A.pts_to_len bb.tot;
  if (not r.LeanVm.Bus.Share.bok) {
    fold (bscr bb (SZ.v wlen));
    false
  } else {
    with vtv1 vpt1 vw1 vmem1 vslot1.
      assert (A.pts_to bb.rb.LeanVm.Bus.Share.g.G.vals vtv1 ** A.pts_to bb.rb.LeanVm.Bus.Share.g.G.pt vpt1 **
              A.pts_to bb.rb.LeanVm.Bus.Share.wts vw1 ** A.pts_to bb.rb.LeanVm.Bus.Share.mem vmem1 **
              A.pts_to bb.rb.LeanVm.Bus.Share.slot vslot1);
    bus_tail_facts lm lb vwords vh vr vw1 vpt1 vtv1 vmem1 vslot1 r;
    let res : erased SB.bus_result =
      hide (SB.bus_tail 6 SB.padding_of (LeanVm.Bus.Side.lay_of (U32.v lm) (U32.v lb) vwords vh vr)
              (LeanVm.Bus.Share.reads_of (U32.v lb) vw1 vpt1 vtv1 vmem1 vslot1 r));
    let ok = tables_impl w wb kb pb bb.sb bb.xp s com vars idx heights bb.rb.LeanVm.Bus.Share.g.G.pt
               bb.rb.LeanVm.Bus.Share.wts bb.sel bb.tot bb.rb.LeanVm.Bus.Share.mem r.LeanVm.Bus.Share.bdepth
               r.LeanVm.Bus.Share.bbeta r.LeanVm.Bus.Share.bmf r.LeanVm.Bus.Share.bbf lm lb sl rate z ov target pub
               #_ #_ #lay #(hide (bus_of res));
    fold (bscr bb (SZ.v wlen));
    ok
  }
}
#pop-options
