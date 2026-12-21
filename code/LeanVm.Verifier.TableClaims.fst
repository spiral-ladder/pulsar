module LeanVm.Verifier.TableClaims

/// The claims of step 3 (the bus's framework columns) and step 4 (`tableColumnClaims`), in closed form over the
/// arrays the bus and the table sumcheck leave, and the loops that put them in the store.

#lang-pulse

open Pulse.Lib.Pervasives
open LeanVm.Field
open LeanVm.Spec.Top
open LeanVm.Verifier.Claims

module A = Pulse.Lib.Array
module SZ = FStar.SizeT
module Seq = FStar.Seq
module U32 = FStar.UInt32
module U64 = FStar.UInt64
module R = Pulse.Lib.Reference
module LT = FStar.List.Tot
module SV = LeanVm.Spec.Verifier
module LY = LeanVm.Spec.Layout
module LD = LeanVm.Spec.LayoutData
module SB = LeanVm.Spec.Bus
module TS = LeanVm.Bus.TableSpec
module VS = LeanVm.Verifier.Sizes

/// {2 The tables' constants}

let table_consts ()
  : Lemma (LD.width_of 0 == 13 /\ LD.width_of 1 == 13 /\ LD.width_of 2 == 7 /\ LD.width_of 3 == 14 /\
           LD.width_of 4 == 14 /\ LD.width_of 5 == 92 /\
           LD.padding_base 0 == 0 /\ LD.padding_base 1 == 13 /\ LD.padding_base 2 == 26 /\ LD.padding_base 3 == 33 /\
           LD.padding_base 4 == 47 /\ LD.padding_base 5 == 61 /\ LD.padding_base 6 == 153 /\
           LY.global_column_bases == [5; 18; 31; 38; 52; 66])
  = assert (LD.width_of 0 == 13 /\ LD.width_of 1 == 13 /\ LD.width_of 2 == 7 /\ LD.width_of 3 == 14 /\
            LD.width_of 4 == 14 /\ LD.width_of 5 == 92 /\
            LD.padding_base 0 == 0 /\ LD.padding_base 1 == 13 /\ LD.padding_base 2 == 26 /\ LD.padding_base 3 == 33 /\
            LD.padding_base 4 == 47 /\ LD.padding_base 5 == 61 /\ LD.padding_base 6 == 153 /\
            LY.global_column_bases == [5; 18; 31; 38; 52; 66])
      by (FStar.Tactics.V2.norm [nbe; delta; zeta; iota; primops]; FStar.Tactics.V2.trivial ())

/// {2 The tables' rows}

/// Table `t`'s point and evaluations, as `out_upto` lays them out.
let entry (tp: Seq.seq e) (hh: Seq.seq nat) (vev: Seq.seq e) (t: nat) : Seq.seq e & Seq.seq e =
  let b = LD.padding_base t in
  let w = LD.width_of t in
  (SB.take_s tp (SB.get_d hh t 0), (if b + w <= Seq.length vev then Seq.slice vev b (b + w) else Seq.empty))

let rec lindex_snoc (#a: Type) (l: list a) (x: a) (i: nat { i <= LT.length l })
  : Lemma (ensures LT.length (l @ [x]) == LT.length l + 1 /\
                   LT.index (l @ [x]) i == (if i < LT.length l then LT.index l i else x))
          (decreases l)
  = LT.append_length l [x];
    match l with [] -> () | _ :: t -> if i = 0 then () else lindex_snoc t x (i - 1)

let rec out_index (tp: Seq.seq e) (hh: Seq.seq nat) (vev: Seq.seq e) (u: nat) (t: nat)
  : Lemma (ensures LT.length (TS.out_upto tp hh vev u) == u /\
                   (t < u ==> LT.index (TS.out_upto tp hh vev u) t == entry tp hh vev t))
          (decreases u)
  = if u = 0 then ()
    else begin
      out_index tp hh vev (u - 1) t;
      if t < u then lindex_snoc (TS.out_upto tp hh vev (u - 1)) (entry tp hh vev (u - 1)) t
      else LT.append_length (TS.out_upto tp hh vev (u - 1)) [entry tp hh vev (u - 1)]
    end

/// The evaluations the table sumcheck returns, as a sequence.
let evals_of (tp: Seq.seq e) (hh: Seq.seq nat) (vev: Seq.seq e) : Seq.seq (Seq.seq e & Seq.seq e) =
  Seq.seq_of_list (TS.out_upto tp hh vev 6)

let evals_index (tp: Seq.seq e) (hh: Seq.seq nat) (vev: Seq.seq e) (t: nat)
  : Lemma (requires t < 6)
          (ensures Seq.length (evals_of tp hh vev) == 6 /\ Seq.index (evals_of tp hh vev) t == entry tp hh vev t)
  = out_index tp hh vev 6 t;
    FStar.Seq.Properties.lemma_seq_of_list_index (TS.out_upto tp hh vev 6) t

/// {2 The tables' claims}

let rec vcl_index (base: nat) (point values: Seq.seq e) (col: nat)
  : Lemma (ensures Seq.length (SV.values_claims base point values col) == Seq.length values /\
                   (forall (i: nat). i < Seq.length values ==>
                      Seq.index (SV.values_claims base point values col) i ==
                        ({ SV.column = base + col + i; SV.point = point; SV.value = Seq.index values i } <: SV.column_claim)))
          (decreases Seq.length values)
  = if Seq.length values = 0 then ()
    else begin
      vcl_index base point (Seq.tail values) (col + 1);
      assert (forall (i: nat). i < Seq.length values /\ i > 0 ==> Seq.index values i == Seq.index (Seq.tail values) (i - 1))
    end

/// Column claim `k` of the tables: column `5 + k`, its table's point, `ev[k]`.
let tclaim (tp: Seq.seq e) (hh: Seq.seq nat) (vev: Seq.seq e) (k: nat) : SV.column_claim =
  { SV.column = 5 + k; SV.point = SB.take_s tp (SB.get_d hh (VS.owner k) 0);
    SV.value = (if k < Seq.length vev then Seq.index vev k else zero) }

let owner_in (t: nat) (i: nat)
  : Lemma (requires t < 6 /\ i < LD.width_of t) (ensures VS.owner (LD.padding_base t + i) == t)
  = table_consts ()

let bases : Seq.seq nat = Seq.seq_of_list LY.global_column_bases

let bases_index (t: nat) : Lemma (requires t < 6) (ensures Seq.length bases == 6 /\ Seq.index bases t == 5 + LD.padding_base t)
  = table_consts ();
    assert_norm (LT.length [5; 18; 31; 38; 52; 66] == 6);
    FStar.Seq.Properties.lemma_seq_of_list_index LY.global_column_bases t;
    assert_norm (LT.index [5; 18; 31; 38; 52; 66] 0 == 5);
    assert_norm (LT.index [5; 18; 31; 38; 52; 66] 1 == 18);
    assert_norm (LT.index [5; 18; 31; 38; 52; 66] 2 == 31);
    assert_norm (LT.index [5; 18; 31; 38; 52; 66] 3 == 38);
    assert_norm (LT.index [5; 18; 31; 38; 52; 66] 4 == 52);
    assert_norm (LT.index [5; 18; 31; 38; 52; 66] 5 == 66)

#push-options "--z3rlimit 100"
let rec zc_from (tp: Seq.seq e) (hh: Seq.seq nat) (vev: Seq.seq e) (t: nat)
  : Lemma (requires t <= 6 /\ Seq.length vev == 153)
          (ensures (let z = SV.zip_claims (Seq.slice bases t 6) (Seq.slice (evals_of tp hh vev) t 6) in
                    Seq.length z == 153 - LD.padding_base t /\
                    (forall (i: nat). i < Seq.length z ==> Seq.index z i == tclaim tp hh vev (LD.padding_base t + i))))
          (decreases 6 - t)
  = table_consts ();
    bases_index 0;
    evals_index tp hh vev 0;
    if t = 6 then ()
    else begin
      zc_from tp hh vev (t + 1);
      bases_index t;
      evals_index tp hh vev t;
      let b = Seq.slice bases t 6 in
      let ev = Seq.slice (evals_of tp hh vev) t 6 in
      assert (Seq.equal (Seq.tail b) (Seq.slice bases (t + 1) 6));
      assert (Seq.equal (Seq.tail ev) (Seq.slice (evals_of tp hh vev) (t + 1) 6));
      let (point, values) = Seq.head ev in
      vcl_index (Seq.head b) point values 0;
      let aux (i: nat { i < LD.width_of t }) : Lemma (VS.owner (LD.padding_base t + i) == t) = owner_in t i in
      FStar.Classical.forall_intro aux
    end
#pop-options

let tcc_eq (tp: Seq.seq e) (hh: Seq.seq nat) (vev: Seq.seq e)
  : Lemma (requires Seq.length vev == 153)
          (ensures SV.table_column_claims ph (evals_of tp hh vev) == Seq.init 153 (tclaim tp hh vev))
  = zc_from tp hh vev 0;
    bases_index 0;
    table_consts ();
    evals_index tp hh vev 0;
    assert (Seq.equal (Seq.slice bases 0 6) bases);
    assert (Seq.equal (Seq.slice (evals_of tp hh vev) 0 6) (evals_of tp hh vev));
    assert (Seq.equal (SV.table_column_claims ph (evals_of tp hh vev)) (Seq.init 153 (tclaim tp hh vev)))

/// {2 Into the store}

let add_snoc (lay: vlayout) (xs: Seq.seq SV.column_claim) (c: SV.column_claim)
  : Lemma (add_spec lay (SV.seq_filter_map (on_stack lay) xs) c == SV.seq_filter_map (on_stack lay) (Seq.snoc xs c))
  = sfm_snoc (on_stack lay) xs c

/// The first `k` coordinates of `point[0, n)`, as `take` on the prefix.
let take_prefix (v: Seq.seq e) (n k: nat)
  : Lemma (requires n <= Seq.length v)
          (ensures SB.take_s (Seq.slice v 0 n) k == Seq.slice v 0 (if k <= n then k else n))
  = ()

/// The bus's claims (`BusResult.claims`), from the reads.
let bclaim (col: nat) (point: Seq.seq e) (v: e) : SV.column_claim = { SV.column = col; SV.point = point; SV.value = v }

let bus_claims4 (mlow blow: Seq.seq e) (m0 m1 mf bf: e) : Seq.seq SV.column_claim =
  Seq.snoc (Seq.snoc (Seq.snoc (Seq.snoc Seq.empty (bclaim 0 mlow m0)) (bclaim 1 mlow m1))
                     (bclaim 2 mlow mf)) (bclaim 3 blow bf)

let bus_claims_eq (mlow blow: Seq.seq e) (mem: Seq.seq e) (mf bf: e)
  : Lemma (requires Seq.length mem == 2)
          (ensures SV.seq_map bus_claim_conv (SB.bus_claims mlow blow mem mf bf) ==
                   bus_claims4 mlow blow (Seq.index mem 0) (Seq.index mem 1) mf bf)
  = VS.seq_map_index bus_claim_conv (SB.bus_claims mlow blow mem mf bf);
    assert (Seq.equal (SV.seq_map bus_claim_conv (SB.bus_claims mlow blow mem mf bf))
                      (bus_claims4 mlow blow (Seq.index mem 0) (Seq.index mem 1) mf bf))

#push-options "--z3rlimit 100"
/// The bus's four claims into the store: the memory image's two limbs and its final count at `point[0, ml)`, the
/// bytecode's final count at `point[0, bl)`.
fn bus_claims_impl (s: store) (com: A.array bool) (vars: A.array U32.t) (idx: A.array U64.t) (pt mem: A.array e)
                   (ml bl: SZ.t) (mf bf: e)
                   (#lay: erased vlayout) (#vcv #vcp: erased (Seq.seq e)) (#vcl #vcvc: erased (Seq.seq U32.t))
                   (#vci: erased (Seq.seq U64.t)) (#pc: perm) (#vc: erased (Seq.seq bool)) (#pv: perm)
                   (#vv: erased (Seq.seq U32.t)) (#pi: perm) (#vi: erased (Seq.seq U64.t)) (#pp: perm)
                   (#vpt: erased (Seq.seq e)) (#pm: perm) (#vmem: erased (Seq.seq e))
requires A.pts_to s.cv vcv ** A.pts_to s.cp vcp ** A.pts_to s.cl vcl ** A.pts_to s.cvc vcvc ** A.pts_to s.ci vci **
         A.pts_to com #pc vc ** A.pts_to vars #pv vv ** A.pts_to idx #pi vi ** A.pts_to pt #pp vpt **
         A.pts_to mem #pm vmem **
         pure (store_lens vcv vcp vcl vcvc vci /\ places_ok lay vc vv vi /\ Seq.length vmem == 2 /\
               SZ.v ml <= 64 /\ SZ.v bl <= 64 /\ SZ.v ml <= Seq.length vpt /\ SZ.v bl <= Seq.length vpt)
returns n: SZ.t
ensures exists* vcv' vcp' vcl' vcvc' vci'.
  A.pts_to s.cv vcv' ** A.pts_to s.cp vcp' ** A.pts_to s.cl vcl' ** A.pts_to s.cvc vcvc' ** A.pts_to s.ci vci' **
  A.pts_to com #pc vc ** A.pts_to vars #pv vv ** A.pts_to idx #pi vi ** A.pts_to pt #pp vpt **
  A.pts_to mem #pm vmem **
  pure (SZ.v n <= 5 /\ SZ.v ml <= Seq.length vpt /\ SZ.v bl <= Seq.length vpt /\ Seq.length vmem == 2 /\
        store_rep lay.vstack_log vcv' vcp' vcl' vcvc' vci' (SZ.v n)
          (SV.seq_filter_map (on_stack lay)
             (bus_claims4 (Seq.slice vpt 0 (SZ.v ml)) (Seq.slice vpt 0 (SZ.v bl)) (Seq.index vmem 0) (Seq.index vmem 1)
                          mf bf)))
{
  store_empty lay.vstack_log vcv vcp vcl vcvc vci;
  let mlow : erased (Seq.seq e) = hide (Seq.slice vpt 0 (SZ.v ml));
  let blow : erased (Seq.seq e) = hide (Seq.slice vpt 0 (SZ.v bl));
  let m0 = A.(mem.(0sz));
  let m1 = A.(mem.(1sz));
  let c0 : erased SV.column_claim = hide (bclaim 0 mlow m0);
  let c1 : erased SV.column_claim = hide (bclaim 1 mlow m1);
  let c2 : erased SV.column_claim = hide (bclaim 2 mlow mf);
  let c3 : erased SV.column_claim = hide (bclaim 3 blow bf);
  assert (pure (Seq.equal (SV.seq_filter_map (on_stack lay) Seq.empty) Seq.empty));
  let n1 = add_claim s 1sz com vars idx 0sz pt 0sz ml m0 #lay #c0 #Seq.empty;
  add_snoc lay Seq.empty c0;
  let n2 = add_claim s n1 com vars idx 1sz pt 0sz ml m1 #lay #c1
             #(hide (SV.seq_filter_map (on_stack lay) (Seq.snoc Seq.empty (reveal c0))));
  add_snoc lay (Seq.snoc Seq.empty (reveal c0)) c1;
  let n3 = add_claim s n2 com vars idx 2sz pt 0sz ml mf #lay #c2
             #(hide (SV.seq_filter_map (on_stack lay) (Seq.snoc (Seq.snoc Seq.empty (reveal c0)) (reveal c1))));
  add_snoc lay (Seq.snoc (Seq.snoc Seq.empty (reveal c0)) (reveal c1)) c2;
  let n4 = add_claim s n3 com vars idx 3sz pt 0sz bl bf #lay #c3
             #(hide (SV.seq_filter_map (on_stack lay)
                     (Seq.snoc (Seq.snoc (Seq.snoc Seq.empty (reveal c0)) (reveal c1)) (reveal c2))));
  add_snoc lay (Seq.snoc (Seq.snoc (Seq.snoc Seq.empty (reveal c0)) (reveal c1)) (reveal c2)) c3;
  n4
}
#pop-options

let tclaims_step (lay: vlayout) (busc tcs: Seq.seq SV.column_claim) (k: nat)
  : Lemma (requires k < Seq.length tcs)
          (ensures add_spec lay (SV.seq_filter_map (on_stack lay) (Seq.append busc (Seq.slice tcs 0 k))) (Seq.index tcs k) ==
                   SV.seq_filter_map (on_stack lay) (Seq.append busc (Seq.slice tcs 0 (k + 1))))
  = add_snoc lay (Seq.append busc (Seq.slice tcs 0 k)) (Seq.index tcs k);
    assert (Seq.equal (Seq.snoc (Seq.append busc (Seq.slice tcs 0 k)) (Seq.index tcs k))
                      (Seq.append busc (Seq.slice tcs 0 (k + 1))))

let tclaim_point (vtpt: Seq.seq e) (hh: Seq.seq nat) (vev: Seq.seq e) (mh h k: nat)
  : Lemma (requires mh <= Seq.length vtpt /\ k < 153 /\ SB.get_d hh (VS.owner k) 0 == h)
          (ensures (tclaim (Seq.slice vtpt 0 mh) hh vev k).SV.point == Seq.slice vtpt 0 (if h <= mh then h else mh))
  = ()

#push-options "--z3rlimit 100"
/// The tables' 153 column claims into the store: column `5 + k` at its table's point `tpt[0, min (h, mh))`, value
/// `ev[k]`.
fn table_claims_impl (s: store) (n0: SZ.t) (com: A.array bool) (vars: A.array U32.t) (idx: A.array U64.t)
                     (heights: A.array U32.t) (tpt ev: A.array e) (mh: SZ.t)
                     (#lay: erased vlayout) (#busc: erased (Seq.seq SV.column_claim))
                     (#vcv #vcp: erased (Seq.seq e)) (#vcl #vcvc: erased (Seq.seq U32.t))
                     (#vci: erased (Seq.seq U64.t)) (#pc: perm) (#vc: erased (Seq.seq bool)) (#pv: perm)
                     (#vv: erased (Seq.seq U32.t)) (#pi: perm) (#vi: erased (Seq.seq U64.t)) (#phg: perm)
                     (#vh: erased (Seq.seq U32.t)) (#ptp: perm) (#vtpt: erased (Seq.seq e)) (#pev: perm)
                     (#vev: erased (Seq.seq e))
requires A.pts_to s.cv vcv ** A.pts_to s.cp vcp ** A.pts_to s.cl vcl ** A.pts_to s.cvc vcvc ** A.pts_to s.ci vci **
         A.pts_to com #pc vc ** A.pts_to vars #pv vv ** A.pts_to idx #pi vi ** A.pts_to heights #phg vh **
         A.pts_to tpt #ptp vtpt ** A.pts_to ev #pev vev **
         pure (store_rep lay.vstack_log vcv vcp vcl vcvc vci (SZ.v n0) (SV.seq_filter_map (on_stack lay) busc) /\
               SZ.v n0 <= 5 /\ places_ok lay vc vv vi /\ Seq.length vh == 6 /\
               (forall (t: nat). t < 6 ==> U32.v (Seq.index vh t) <= 30) /\
               Seq.length vtpt == 30 /\ SZ.v mh <= 30 /\ Seq.length vev == 153)
returns n: SZ.t
ensures exists* vcv' vcp' vcl' vcvc' vci'.
  A.pts_to s.cv vcv' ** A.pts_to s.cp vcp' ** A.pts_to s.cl vcl' ** A.pts_to s.cvc vcvc' ** A.pts_to s.ci vci' **
  A.pts_to com #pc vc ** A.pts_to vars #pv vv ** A.pts_to idx #pi vi ** A.pts_to heights #phg vh **
  A.pts_to tpt #ptp vtpt ** A.pts_to ev #pev vev **
  pure (SZ.v n <= 158 /\ SZ.v mh <= Seq.length vtpt /\
        store_rep lay.vstack_log vcv' vcp' vcl' vcvc' vci' (SZ.v n)
          (SV.seq_filter_map (on_stack lay)
             (Seq.append busc (Seq.init 153 (tclaim (Seq.slice vtpt 0 (SZ.v mh)) (LeanVm.Layout.nats32 vh) vev)))))
{
  let tcs : erased (Seq.seq SV.column_claim) =
    hide (Seq.init 153 (tclaim (Seq.slice vtpt 0 (SZ.v mh)) (LeanVm.Layout.nats32 vh) vev));
  assert (pure (Seq.equal (Seq.append busc (Seq.slice tcs 0 0)) busc));
  let mut k = 0sz;
  let mut n = n0;
  while (let vk = !k; SZ.lt vk 153sz)
  invariant exists* (vk vn: SZ.t) (vcv1 vcp1: Seq.seq e) (vcl1 vcvc1: Seq.seq U32.t) (vci1: Seq.seq U64.t).
    R.pts_to k vk ** R.pts_to n vn **
    A.pts_to s.cv vcv1 ** A.pts_to s.cp vcp1 ** A.pts_to s.cl vcl1 ** A.pts_to s.cvc vcvc1 ** A.pts_to s.ci vci1 **
    A.pts_to com #pc vc ** A.pts_to vars #pv vv ** A.pts_to idx #pi vi ** A.pts_to heights #phg vh **
    A.pts_to tpt #ptp vtpt ** A.pts_to ev #pev vev **
    pure (SZ.v vk <= 153 /\ SZ.v vn <= 5 + SZ.v vk /\
          store_rep lay.vstack_log vcv1 vcp1 vcl1 vcvc1 vci1 (SZ.v vn)
            (SV.seq_filter_map (on_stack lay) (Seq.append busc (Seq.slice tcs 0 (SZ.v vk)))))
  decreases (153 - SZ.v (!k))
  {
    let vk = !k;
    let vn = !n;
    let t = VS.owner_u (SZ.sizet_to_uint32 vk);
    let h = A.(heights.(t));
    let hz = SZ.uint32_to_sizet h;
    let plen = (if SZ.lte hz mh then hz else mh);
    let v = A.(ev.(vk));
    tclaim_point vtpt (LeanVm.Layout.nats32 vh) vev (SZ.v mh) (SZ.v hz) (SZ.v vk);
    tclaims_step lay busc tcs (SZ.v vk);
    let n1 = add_claim s vn com vars idx (SZ.add 5sz vk) tpt 0sz plen v #lay #(hide (Seq.index tcs (SZ.v vk)))
               #(hide (SV.seq_filter_map (on_stack lay) (Seq.append busc (Seq.slice tcs 0 (SZ.v vk)))));
    n := n1;
    k := SZ.add vk 1sz;
  };
  assert (pure (Seq.equal (Seq.slice tcs 0 153) tcs));
  !n
}
#pop-options
