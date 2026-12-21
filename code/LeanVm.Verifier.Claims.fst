module LeanVm.Verifier.Claims

/// The stacked opening's claims in memory. The frame collects column claims and keeps those with a placement
/// (`seq_filter_map (on_stack layout) claims`); the code keeps each kept claim's point, its placement and its value
/// in a slot of `store`, and evaluates the claim's weight once WHIR has drawn the point (`slot_weight`). Slot 0 is
/// the ring-switched claim's, filled last.

#lang-pulse

open Pulse.Lib.Pervasives
open LeanVm.Field
open LeanVm.Spec.Top

module A = Pulse.Lib.Array
module SZ = FStar.SizeT
module Seq = FStar.Seq
module U32 = FStar.UInt32
module U64 = FStar.UInt64
module R = Pulse.Lib.Reference
module SV = LeanVm.Spec.Verifier
module ML = LeanVm.Spec.Multilinear
module LY = LeanVm.Spec.Layout
module L = LeanVm.Layout
module MI = LeanVm.Multilinear

/// {2 `filterMap`}

let rec sfm_append (#a #b: Type) (f: a -> option b) (x y: Seq.seq a)
  : Lemma (ensures SV.seq_filter_map f (Seq.append x y) == Seq.append (SV.seq_filter_map f x) (SV.seq_filter_map f y))
          (decreases Seq.length x)
  = if Seq.length x = 0 then begin
      assert (Seq.equal (Seq.append x y) y);
      assert (Seq.equal (Seq.append (SV.seq_filter_map f x) (SV.seq_filter_map f y)) (SV.seq_filter_map f y))
    end else begin
      let xy = Seq.append x y in
      assert (Seq.head xy == Seq.head x);
      assert (Seq.equal (Seq.tail xy) (Seq.append (Seq.tail x) y));
      sfm_append f (Seq.tail x) y;
      match f (Seq.head x) with
      | Some z ->
        assert (Seq.equal (Seq.cons z (Seq.append (SV.seq_filter_map f (Seq.tail x)) (SV.seq_filter_map f y)))
                          (Seq.append (Seq.cons z (SV.seq_filter_map f (Seq.tail x))) (SV.seq_filter_map f y)))
      | None -> ()
    end

let sfm_one (#a #b: Type) (f: a -> option b) (x: a)
  : Lemma (SV.seq_filter_map f (Seq.create 1 x) == (match f x with Some y -> Seq.create 1 y | None -> Seq.empty))
  = assert (Seq.head (Seq.create 1 x) == x);
    assert (Seq.equal (Seq.tail (Seq.create 1 x)) Seq.empty);
    match f x with
    | Some y -> assert (Seq.equal (Seq.cons y Seq.empty) (Seq.create 1 y))
    | None -> ()

let sfm_snoc (#a #b: Type) (f: a -> option b) (x: Seq.seq a) (y: a)
  : Lemma (SV.seq_filter_map f (Seq.snoc x y) == Seq.append (SV.seq_filter_map f x) (SV.seq_filter_map f (Seq.create 1 y)))
  = sfm_append f x (Seq.create 1 y)

/// {2 The layout's placements in memory}

let places_ok (lay: vlayout) (vc: Seq.seq bool) (vv: Seq.seq U32.t) (vi: Seq.seq U64.t) : prop =
  Seq.length lay.vplacements == 158 /\ Seq.length vc == 158 /\ Seq.length vv == 158 /\ Seq.length vi == 158 /\
  (forall (c: nat). c < 158 ==>
     L.placement_ok (Seq.index lay.vplacements c) (Seq.index vc c) (Seq.index vv c) (Seq.index vi c)) /\
  (forall (c: nat). c < 158 ==> U32.v (Seq.index vv c) <= 36)

/// `Layout.placement`, from memory: a column without one reads as zeros, which is the default placement.
let placement_at (lay: vlayout) (vc: Seq.seq bool) (vv: Seq.seq U32.t) (vi: Seq.seq U64.t) (c: nat)
  : Lemma (requires places_ok lay vc vv vi /\ c < 158)
          (ensures placement_of lay c == LY.Mkplacement (U32.v (Seq.index vv c)) (U64.v (Seq.index vi c)))
  = ()

/// {2 The store}

noeq type store = { cv: A.array e; cp: A.array e; cl: A.array U32.t; cvc: A.array U32.t; ci: A.array U64.t }

let slot_point (vcp: Seq.seq e) (vcl: Seq.seq U32.t) (i: nat) : Seq.seq e =
  if i < 256 && Seq.length vcp = 16384 && Seq.length vcl = 256 && U32.v (Seq.index vcl i) <= 64
  then Seq.slice vcp (64 * i) (64 * i + U32.v (Seq.index vcl i)) else Seq.empty

let slot_place (vcvc: Seq.seq U32.t) (vci: Seq.seq U64.t) (i: nat) : LY.placement =
  if i < Seq.length vcvc && i < Seq.length vci then LY.Mkplacement (U32.v (Seq.index vcvc i)) (U64.v (Seq.index vci i))
  else no_placement

/// Slot `i` holds the claim `c`.
let slot_ok (sl: nat) (vcv vcp: Seq.seq e) (vcl vcvc: Seq.seq U32.t) (vci: Seq.seq U64.t) (i: nat) (c: SV.stack_claim)
  : prop =
  i < 256 /\ i < Seq.length vcv /\ i < Seq.length vcl /\ i < Seq.length vcvc /\ U32.v (Seq.index vcl i) <= 64 /\ U32.v (Seq.index vcvc i) <= 64 /\
  fst c == ML.eq_eval (LY.stack_point (slot_place vcvc vci i) (slot_point vcp vcl i) sl) /\
  snd c == Seq.index vcv i

let store_lens (vcv vcp: Seq.seq e) (vcl vcvc: Seq.seq U32.t) (vci: Seq.seq U64.t) : prop =
  Seq.length vcv == 256 /\ Seq.length vcp == 16384 /\ Seq.length vcl == 256 /\ Seq.length vcvc == 256 /\
  Seq.length vci == 256

/// Slots `1` to `n - 1` hold `cs`.
[@@"opaque_to_smt"]
let store_rep (sl: nat) (vcv vcp: Seq.seq e) (vcl vcvc: Seq.seq U32.t) (vci: Seq.seq U64.t) (n: nat)
              (cs: Seq.seq SV.stack_claim) : prop =
  store_lens vcv vcp vcl vcvc vci /\ 1 <= n /\ n <= 256 /\ Seq.length cs == n - 1 /\
  (forall (i: nat). 1 <= i /\ i < n ==> slot_ok sl vcv vcp vcl vcvc vci i (Seq.index cs (i - 1)))

let store_empty (sl: nat) (vcv vcp: Seq.seq e) (vcl vcvc: Seq.seq U32.t) (vci: Seq.seq U64.t)
  : Lemma (requires store_lens vcv vcp vcl vcvc vci) (ensures store_rep sl vcv vcp vcl vcvc vci 1 Seq.empty)
  = reveal_opaque (`%store_rep) store_rep

let store_facts (sl: nat) (vcv vcp: Seq.seq e) (vcl vcvc: Seq.seq U32.t) (vci: Seq.seq U64.t) (n: nat)
                (cs: Seq.seq SV.stack_claim)
  : Lemma (requires store_rep sl vcv vcp vcl vcvc vci n cs)
          (ensures store_lens vcv vcp vcl vcvc vci /\ 1 <= n /\ n <= 256 /\ Seq.length cs == n - 1)
  = reveal_opaque (`%store_rep) store_rep

let store_slot (sl: nat) (vcv vcp: Seq.seq e) (vcl vcvc: Seq.seq U32.t) (vci: Seq.seq U64.t) (n: nat)
               (cs: Seq.seq SV.stack_claim) (i: nat)
  : Lemma (requires store_rep sl vcv vcp vcl vcvc vci n cs /\ 1 <= i /\ i < n /\ Seq.length cs == n - 1)
          (ensures slot_ok sl vcv vcp vcl vcvc vci i (Seq.index cs (i - 1)))
  = reveal_opaque (`%store_rep) store_rep

let slot_frame (sl: nat) (vcv vcp: Seq.seq e) (vcl vcvc: Seq.seq U32.t) (vci: Seq.seq U64.t)
               (vcv' vcp': Seq.seq e) (vcl' vcvc': Seq.seq U32.t) (vci': Seq.seq U64.t) (i: nat) (c: SV.stack_claim)
  : Lemma (requires slot_ok sl vcv vcp vcl vcvc vci i c /\ store_lens vcv vcp vcl vcvc vci /\
                    store_lens vcv' vcp' vcl' vcvc' vci' /\
                    Seq.index vcv' i == Seq.index vcv i /\ Seq.index vcl' i == Seq.index vcl i /\
                    Seq.index vcvc' i == Seq.index vcvc i /\ Seq.index vci' i == Seq.index vci i /\
                    Seq.slice vcp' (64 * i) (64 * i + 64) == Seq.slice vcp (64 * i) (64 * i + 64))
          (ensures slot_ok sl vcv' vcp' vcl' vcvc' vci' i c)
  = let n = U32.v (Seq.index vcl i) in
    assert (Seq.equal (Seq.slice vcp' (64 * i) (64 * i + n)) (Seq.slice (Seq.slice vcp' (64 * i) (64 * i + 64)) 0 n));
    assert (Seq.equal (Seq.slice vcp (64 * i) (64 * i + n)) (Seq.slice (Seq.slice vcp (64 * i) (64 * i + 64)) 0 n))

/// The claim a slot gets from a column claim with a placement.
let on_stack_slot (lay: vlayout) (vc: Seq.seq bool) (vv: Seq.seq U32.t) (vi: Seq.seq U64.t) (c: SV.column_claim)
  : Lemma (requires places_ok lay vc vv vi /\ c.SV.column < 158)
          (ensures (Seq.index vc c.SV.column == true <==> Some? (on_stack lay c)) /\
                   (Seq.index vc c.SV.column == true ==>
                      on_stack lay c == Some (ML.eq_eval (LY.stack_point (LY.Mkplacement (U32.v (Seq.index vv c.SV.column))
                                                                                      (U64.v (Seq.index vi c.SV.column)))
                                                                    c.SV.point lay.vstack_log), c.SV.value)))
  = ()

let slot_new (lay: vlayout) (vc: Seq.seq bool) (vv: Seq.seq U32.t) (vi: Seq.seq U64.t) (c: SV.column_claim)
             (vcv1 vcp1: Seq.seq e) (vcl1 vcvc1: Seq.seq U32.t) (vci1: Seq.seq U64.t) (n: nat)
  : Lemma (requires places_ok lay vc vv vi /\ c.SV.column < 158 /\ Seq.index vc c.SV.column == true /\
                    store_lens vcv1 vcp1 vcl1 vcvc1 vci1 /\ n < 256 /\
                    U32.v (Seq.index vcl1 n) <= 64 /\ slot_point vcp1 vcl1 n == c.SV.point /\
                    Seq.index vcvc1 n == Seq.index vv c.SV.column /\ Seq.index vci1 n == Seq.index vi c.SV.column /\
                    Seq.index vcv1 n == c.SV.value)
          (ensures Some? (on_stack lay c) /\ slot_ok lay.vstack_log vcv1 vcp1 vcl1 vcvc1 vci1 n (Some?.v (on_stack lay c)))
  = on_stack_slot lay vc vv vi c

let add_spec (lay: vlayout) (cs: Seq.seq SV.stack_claim) (c: SV.column_claim) : Seq.seq SV.stack_claim =
  Seq.append cs (SV.seq_filter_map (on_stack lay) (Seq.create 1 c))

let store_step (sl: nat) (vcv vcp: Seq.seq e) (vcl vcvc: Seq.seq U32.t) (vci: Seq.seq U64.t)
               (vcv1 vcp1: Seq.seq e) (vcl1 vcvc1: Seq.seq U32.t) (vci1: Seq.seq U64.t) (n: nat)
               (cs: Seq.seq SV.stack_claim) (c: SV.stack_claim)
  : Lemma (requires store_rep sl vcv vcp vcl vcvc vci n cs /\ n < 256 /\ store_lens vcv vcp vcl vcvc vci /\ Seq.length cs == n - 1 /\ 1 <= n /\
                    store_lens vcv1 vcp1 vcl1 vcvc1 vci1 /\
                    (forall (i: nat). i < n ==> Seq.index vcv1 i == Seq.index vcv i /\ Seq.index vcl1 i == Seq.index vcl i /\
                                          Seq.index vcvc1 i == Seq.index vcvc i /\ Seq.index vci1 i == Seq.index vci i) /\
                    (forall (k: nat). k < 64 * n ==> Seq.index vcp1 k == Seq.index vcp k) /\
                    slot_ok sl vcv1 vcp1 vcl1 vcvc1 vci1 n c)
          (ensures store_rep sl vcv1 vcp1 vcl1 vcvc1 vci1 (n + 1) (Seq.snoc cs c))
  = reveal_opaque (`%store_rep) store_rep;
    let cs1 = Seq.snoc cs c in
    let keep (i: nat { 1 <= i /\ i < n + 1 })
      : Lemma (slot_ok sl vcv1 vcp1 vcl1 vcvc1 vci1 i (Seq.index cs1 (i - 1))) =
      if i < n then begin
        assert (Seq.index cs1 (i - 1) == Seq.index cs (i - 1));
        assert (Seq.equal (Seq.slice vcp1 (64 * i) (64 * i + 64)) (Seq.slice vcp (64 * i) (64 * i + 64)));
        slot_frame sl vcv vcp vcl vcvc vci vcv1 vcp1 vcl1 vcvc1 vci1 i (Seq.index cs (i - 1))
      end else begin assert (i == n); assert (Seq.index cs1 (n - 1) == c) end
    in
    let all (i: nat) : Lemma (1 <= i /\ i < n + 1 ==> slot_ok sl vcv1 vcp1 vcl1 vcvc1 vci1 i (Seq.index cs1 (i - 1))) =
      if 1 <= i && i < n + 1 then keep i
    in
    FStar.Classical.forall_intro all

#push-options "--z3rlimit 100"
/// Append `c` to the store when its column has a placement. `c`'s point is `pt[po, po + plen)`.
fn add_claim (s: store) (n: SZ.t) (com: A.array bool) (vars: A.array U32.t) (idx: A.array U64.t)
             (column: SZ.t) (pt: A.array e) (po plen: SZ.t) (value: e)
             (#lay: erased vlayout) (#c: erased SV.column_claim) (#cs: erased (Seq.seq SV.stack_claim))
             (#vcv #vcp: erased (Seq.seq e)) (#vcl #vcvc: erased (Seq.seq U32.t)) (#vci: erased (Seq.seq U64.t))
             (#pc: perm) (#vc: erased (Seq.seq bool)) (#pv: perm) (#vv: erased (Seq.seq U32.t))
             (#pi: perm) (#vi: erased (Seq.seq U64.t)) (#pp: perm) (#vpt: erased (Seq.seq e))
requires A.pts_to s.cv vcv ** A.pts_to s.cp vcp ** A.pts_to s.cl vcl ** A.pts_to s.cvc vcvc ** A.pts_to s.ci vci **
         A.pts_to com #pc vc ** A.pts_to vars #pv vv ** A.pts_to idx #pi vi ** A.pts_to pt #pp vpt **
         pure (store_rep lay.vstack_log vcv vcp vcl vcvc vci (SZ.v n) cs /\ SZ.v n < 256 /\
               places_ok lay vc vv vi /\ SZ.v column < 158 /\ SZ.v plen <= 64 /\
               SZ.v po + SZ.v plen <= Seq.length vpt /\
               c.SV.column == SZ.v column /\ c.SV.point == Seq.slice vpt (SZ.v po) (SZ.v po + SZ.v plen) /\
               c.SV.value == value)
returns n': SZ.t
ensures exists* vcv' vcp' vcl' vcvc' vci'.
  A.pts_to s.cv vcv' ** A.pts_to s.cp vcp' ** A.pts_to s.cl vcl' ** A.pts_to s.cvc vcvc' ** A.pts_to s.ci vci' **
  A.pts_to com #pc vc ** A.pts_to vars #pv vv ** A.pts_to idx #pi vi ** A.pts_to pt #pp vpt **
  pure (store_rep lay.vstack_log vcv' vcp' vcl' vcvc' vci' (SZ.v n') (add_spec lay cs c) /\
        SZ.v n' <= SZ.v n + 1)
{
  on_stack_slot lay vc vv vi c;
  sfm_one (on_stack lay) c;
  store_facts lay.vstack_log vcv vcp vcl vcvc vci (SZ.v n) cs;
  let b = A.(com.(column));
  if (not b) {
    assert (pure (Seq.equal (add_spec lay cs c) cs));
    n
  } else {
    let base = SZ.mul 64sz n;
    A.pts_to_len pt;
    A.pts_to_len s.cp;
    let mut j = 0sz;
    while (let vj = !j; SZ.lt vj plen)
    invariant exists* (vj: SZ.t) (vcp1: Seq.seq e).
      R.pts_to j vj ** A.pts_to s.cp vcp1 ** A.pts_to pt #pp vpt **
      pure (SZ.v vj <= SZ.v plen /\ Seq.length vcp1 == 16384 /\ SZ.fits (SZ.v po + SZ.v plen) /\
            (forall (k: nat). k < 16384 /\ (k < SZ.v base \/ SZ.v base + SZ.v vj <= k) ==>
               Seq.index vcp1 k == Seq.index vcp k) /\
            (forall (k: nat). k < SZ.v vj ==> Seq.index vcp1 (SZ.v base + k) == Seq.index vpt (SZ.v po + k)))
    decreases (SZ.v plen - SZ.v (!j))
    {
      let vj = !j;
      let x = A.(pt.(SZ.add po vj));
      A.(s.cp.(SZ.add base vj) <- x);
      j := SZ.add vj 1sz;
    };
    let vvar = A.(vars.(column));
    let vidx = A.(idx.(column));
    let pl32 = SZ.sizet_to_uint32 plen;
    A.(s.cv.(n) <- value);
    A.(s.cl.(n) <- pl32);
    A.(s.cvc.(n) <- vvar);
    A.(s.ci.(n) <- vidx);
    with vcv1 vcp1 vcl1 vcvc1 vci1.
      assert (A.pts_to s.cv vcv1 ** A.pts_to s.cp vcp1 ** A.pts_to s.cl vcl1 ** A.pts_to s.cvc vcvc1 ** A.pts_to s.ci vci1);
    assert (pure (Seq.equal (slot_point vcp1 vcl1 (SZ.v n)) (Seq.slice vpt (SZ.v po) (SZ.v po + SZ.v plen))));
    assert (pure (Seq.index vcl1 (SZ.v n) == pl32 /\ Seq.index vcvc1 (SZ.v n) == vvar /\
                  Seq.index vci1 (SZ.v n) == vidx /\ Seq.index vcv1 (SZ.v n) == value));
    slot_new lay vc vv vi c vcv1 vcp1 vcl1 vcvc1 vci1 (SZ.v n);
    assert (pure (Seq.equal (add_spec lay cs c) (Seq.snoc cs (Some?.v (on_stack lay c)))));
    store_step lay.vstack_log vcv vcp vcl vcvc vci vcv1 vcp1 vcl1 vcvc1 vci1 (SZ.v n) cs (Some?.v (on_stack lay c));
    SZ.add n 1sz
  }
}
#pop-options

/// {2 Weights}

/// Entry `j` of the stack point: the claim's coordinates, then the selector's bits.
let sp_entry (pt: Seq.seq e) (sel: nat) (j: nat) : e =
  if j < Seq.length pt then Seq.index pt j else ML.e_of_bit (ML.nbit sel (j - Seq.length pt))

let stack_point_entry (p: LY.placement) (pt: Seq.seq e) (sl: nat) (j: nat)
  : Lemma (requires j < Seq.length (LY.stack_point p pt sl))
          (ensures Seq.index (LY.stack_point p pt sl) j == sp_entry pt (p.LY.index / pow2 p.LY.variable_count) j)
  = ()

#push-options "--z3rlimit 60"
/// `eqEval (placement.stackPoint point stackLog) x`, `x` of `sl` coordinates.
fn stack_weight (pt: A.array e) (po plen: SZ.t) (vc: U32.t) (index: U64.t) (x: A.array e) (sl: SZ.t)
                (#pp: perm) (#vpt: erased (Seq.seq e)) (#px: perm) (#vx: erased (Seq.seq e))
requires A.pts_to pt #pp vpt ** A.pts_to x #px vx **
         pure (SZ.v po + SZ.v plen <= Seq.length vpt /\ SZ.v plen <= 64 /\ U32.v vc <= 64 /\ SZ.v sl <= 32 /\
               Seq.length vx == SZ.v sl)
returns w: e
ensures A.pts_to pt #pp vpt ** A.pts_to x #px vx **
  pure (SZ.v po + SZ.v plen <= Seq.length vpt /\
        w == ML.eq_eval (LY.stack_point (LY.Mkplacement (U32.v vc) (U64.v index))
                                        (Seq.slice vpt (SZ.v po) (SZ.v po + SZ.v plen)) (SZ.v sl)) vx)
{
  let p : erased LY.placement = hide (LY.Mkplacement (U32.v vc) (U64.v index));
  let spt : erased (Seq.seq e) = hide (Seq.slice vpt (SZ.v po) (SZ.v po + SZ.v plen));
  let sp : erased (Seq.seq e) = hide (LY.stack_point p spt (SZ.v sl));
  let sel = L.selector index vc;
  A.pts_to_len pt;
  let spl = SZ.add plen (if SZ.gte sl (SZ.uint32_to_sizet vc) then SZ.sub sl (SZ.uint32_to_sizet vc) else 0sz);
  assert (pure (Seq.length sp == SZ.v spl));
  let m = (if SZ.lte spl sl then spl else sl);
  let mut acc = one;
  let mut j = 0sz;
  while (let vj = !j; SZ.lt vj m)
  invariant exists* (vj: SZ.t) (vacc: e).
    R.pts_to j vj ** R.pts_to acc vacc ** A.pts_to pt #pp vpt ** A.pts_to x #px vx **
    pure (SZ.v vj <= SZ.v m /\ SZ.fits (SZ.v po + SZ.v plen) /\ vacc == ML.eq_eval_n sp vx (SZ.v vj))
  decreases (SZ.v m - SZ.v (!j))
  {
    let vj = !j;
    stack_point_entry p spt (SZ.v sl) (SZ.v vj);
    let y : e = (if SZ.lt vj plen then A.(pt.(SZ.add po vj))
                 else L.bit sel (SZ.sizet_to_uint32 (SZ.sub vj plen)));
    assert (pure (y == Seq.index sp (SZ.v vj)));
    let xj = A.(x.(vj));
    let vacc = !acc;
    acc := emul vacc (eadd (eadd one y) xj);
    j := SZ.add vj 1sz;
  };
  !acc
}
#pop-options

#push-options "--z3rlimit 60"
/// The weight of the claim in slot `i` at `x`.
fn slot_weight (s: store) (i: SZ.t) (x: A.array e) (sl: SZ.t)
               (#vcv #vcp: erased (Seq.seq e)) (#vcl #vcvc: erased (Seq.seq U32.t)) (#vci: erased (Seq.seq U64.t))
               (#px: perm) (#vx: erased (Seq.seq e))
requires A.pts_to s.cv vcv ** A.pts_to s.cp vcp ** A.pts_to s.cl vcl ** A.pts_to s.cvc vcvc ** A.pts_to s.ci vci **
         A.pts_to x #px vx **
         pure (store_lens vcv vcp vcl vcvc vci /\ SZ.v i < 256 /\ U32.v (Seq.index vcl (SZ.v i)) <= 64 /\
               U32.v (Seq.index vcvc (SZ.v i)) <= 64 /\ SZ.v sl <= 32 /\ Seq.length vx == SZ.v sl)
returns w: e
ensures A.pts_to s.cv vcv ** A.pts_to s.cp vcp ** A.pts_to s.cl vcl ** A.pts_to s.cvc vcvc ** A.pts_to s.ci vci **
        A.pts_to x #px vx **
  pure (w == ML.eq_eval (LY.stack_point (slot_place vcvc vci (SZ.v i)) (slot_point vcp vcl (SZ.v i)) (SZ.v sl)) vx)
{
  let plen = A.(s.cl.(i));
  let vc = A.(s.cvc.(i));
  let index = A.(s.ci.(i));
  stack_weight s.cp (SZ.mul 64sz i) (SZ.uint32_to_sizet plen) vc index x sl
}
#pop-options
