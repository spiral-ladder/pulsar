module LeanVm.Verifier.Sizes

/// Step 1 of the verifier, `readAnnouncedSizes`: eight scalars read, checked, and the layout they give built in
/// memory (`buildLayout`: the tables' heights, every column's log-size, the placements and the stack's log-size),
/// proved against `run` of `LeanVm.Spec.Top.ras` (the frame's `read_announced_sizes`, `ras_eq`).

#lang-pulse

open Pulse.Lib.Pervasives
open LeanVm.Field
open LeanVm.Spec.Program
open LeanVm.Spec.Top
open LeanVm.Whir.World
open LeanVm.Bus.Steps

module A = Pulse.Lib.Array
module SZ = FStar.SizeT
module Seq = FStar.Seq
module U32 = FStar.UInt32
module U64 = FStar.UInt64
module R = Pulse.Lib.Reference
module LT = FStar.List.Tot
module SV = LeanVm.Spec.Verifier
module ML = LeanVm.Spec.Multilinear
module LY = LeanVm.Spec.Layout
module SB = LeanVm.Spec.Bus
module L = LeanVm.Layout
module MI = LeanVm.Multilinear
module BS = LeanVm.Bus.Side

/// {2 Lists and sequences}

let rec seq_all_iff (#a: Type) (f: a -> bool) (xs: Seq.seq a)
  : Lemma (ensures SV.seq_all f xs <==> (forall (i: nat). i < Seq.length xs ==> f (Seq.index xs i)))
          (decreases Seq.length xs)
  = if Seq.length xs = 0 then ()
    else begin
      seq_all_iff f (Seq.tail xs);
      assert (forall (i: nat). i < Seq.length (Seq.tail xs) ==> Seq.index (Seq.tail xs) i == Seq.index xs (i + 1));
      assert (forall (i: nat). i < Seq.length xs /\ i > 0 ==> Seq.index xs i == Seq.index (Seq.tail xs) (i - 1))
    end

let rec seq_map_index (#a #b: Type) (f: a -> b) (xs: Seq.seq a)
  : Lemma (ensures Seq.length (SV.seq_map f xs) == Seq.length xs /\
                   (forall (i: nat). i < Seq.length xs ==> Seq.index (SV.seq_map f xs) i == f (Seq.index xs i)))
          (decreases Seq.length xs)
  = if Seq.length xs = 0 then ()
    else begin
      seq_map_index f (Seq.tail xs);
      assert (forall (i: nat). i < Seq.length xs /\ i > 0 ==> Seq.index xs i == Seq.index (Seq.tail xs) (i - 1))
    end

let rec lget_d (l: list nat) (i d: nat)
  : Lemma (ensures LY.get_d l i d == (if i < LT.length l then LT.index l i else d)) (decreases l)
  = match l with [] -> () | _ :: t -> if i = 0 then () else lget_d t (i - 1) d

let rec lindex_append (l1 l2: list nat) (i: nat { i < LT.length l1 + LT.length l2 })
  : Lemma (ensures LT.length (LT.append l1 l2) == LT.length l1 + LT.length l2 /\
                   LT.index (LT.append l1 l2) i == (if i < LT.length l1 then LT.index l1 i else LT.index l2 (i - LT.length l1)))
          (decreases l1)
  = match l1 with
    | [] -> ()
    | _ :: t -> LT.append_length l1 l2; if i = 0 then () else lindex_append t l2 (i - 1)

let rec replicate_index (n x: nat) (i: nat)
  : Lemma (ensures LT.length (LY.replicate n x) == n /\ (i < n ==> LT.index (LY.replicate n x) i == x)) (decreases n)
  = if n = 0 then () else if i = 0 then replicate_index (n - 1) x 0 else replicate_index (n - 1) x (i - 1)

/// The table whose block holds entry `k` of `table_kappas`, counted from the first.
let rec owner_l (ws: list nat) (k: nat) : Tot nat (decreases ws) =
  match ws with [] -> 0 | w :: ws' -> if k < w then 0 else 1 + owner_l ws' (k - w)

let rec tk_index (hl: list nat) (t: nat) (ws: list nat) (k: nat)
  : Lemma (ensures LT.length (LY.table_kappas hl t ws) == LY.list_sum ws /\
                   (k < LY.list_sum ws ==> LT.index (LY.table_kappas hl t ws) k == LY.get_d hl (t + owner_l ws k) 0))
          (decreases ws)
  = match ws with
    | [] -> ()
    | w :: ws' ->
      replicate_index w (LY.get_d hl t 0) k;
      tk_index hl (t + 1) ws' (if k >= w then k - w else 0);
      if k < LY.list_sum ws then
        lindex_append (LY.replicate w (LY.get_d hl t 0)) (LY.table_kappas hl (t + 1) ws') k
      else LT.append_length (LY.replicate w (LY.get_d hl t 0)) (LY.table_kappas hl (t + 1) ws')

/// The table of column `5 + k`.
let owner (k: nat) : nat =
  if k < 13 then 0 else if k < 26 then 1 else if k < 33 then 2 else if k < 47 then 3 else if k < 61 then 4 else 5

let owner_eq (k: nat) : Lemma (requires k < 153) (ensures owner_l LY.table_widths k == owner k /\ LY.list_sum LY.table_widths == 153)
  = assert_norm (LY.table_widths == [13; 13; 7; 14; 14; 92]);
    assert_norm (LY.list_sum [13; 13; 7; 14; 14; 92] == 153)

let front_index (a b c d f: nat) (i: nat { i < 5 })
  : Lemma (LT.index [a; b; c; d; f] i == (if i = 0 then a else if i = 1 then b else if i = 2 then c else if i = 3 then d else f))
  = if i = 0 then assert_norm (LT.index [a; b; c; d; f] 0 == a)
    else if i = 1 then assert_norm (LT.index [a; b; c; d; f] 1 == b)
    else if i = 2 then assert_norm (LT.index [a; b; c; d; f] 2 == c)
    else if i = 3 then assert_norm (LT.index [a; b; c; d; f] 3 == d)
    else assert_norm (LT.index [a; b; c; d; f] 4 == f)

/// Column `c`'s log-size (`columnKappas`).
let kappa_at (lm lb: nat) (vh: Seq.seq nat { Seq.length vh == 6 }) (c: nat) : nat =
  if c < 3 then lm else if c = 3 then lb else if c = 4 then Seq.index vh 5 + 6
  else if c < 158 then Seq.index vh (owner (c - 5)) else 0

let front_of (lm lb: nat) (hl: list nat) : list nat =
  [lm; lm; lm; lb; LY.get_d hl LY.op_keccak 0 + LY.qkeccak_slot_bits]

let col_split (lm lb: nat) (hl: list nat)
  : Lemma (LY.column_kappas lm lb hl == LT.append (front_of lm lb hl) (LY.table_kappas hl 0 LY.table_widths) /\
           LT.length (front_of lm lb hl) == 5)
  = assert_norm (LT.length (front_of lm lb hl) == 5)

let h5_eq (vh: Seq.seq nat)
  : Lemma (requires Seq.length vh == 6)
          (ensures LY.get_d (Seq.seq_to_list vh) LY.op_keccak 0 + LY.qkeccak_slot_bits == Seq.index vh 5 + 6)
  = LY.keccak_constants ();
    assert_norm (LY.op_keccak == 5);
    lget_d (Seq.seq_to_list vh) 5 0;
    FStar.Seq.Properties.lemma_index_is_nth vh 5

let col_low (lm lb: nat) (vh: Seq.seq nat) (c: nat)
  : Lemma (requires Seq.length vh == 6 /\ c < 5)
          (ensures LT.index (front_of lm lb (Seq.seq_to_list vh)) c == kappa_at lm lb vh c)
  = h5_eq vh;
    front_index lm lm lm lb (LY.get_d (Seq.seq_to_list vh) LY.op_keccak 0 + LY.qkeccak_slot_bits) c

let col_high (lm lb: nat) (vh: Seq.seq nat) (c: nat)
  : Lemma (requires Seq.length vh == 6 /\ 5 <= c /\ c < 158)
          (ensures LT.length (LY.table_kappas (Seq.seq_to_list vh) 0 LY.table_widths) == 153 /\
                   LT.index (LY.table_kappas (Seq.seq_to_list vh) 0 LY.table_widths) (c - 5) == kappa_at lm lb vh c)
  = let hl = Seq.seq_to_list vh in
    tk_index hl 0 LY.table_widths (c - 5);
    owner_eq (c - 5);
    lget_d hl (owner (c - 5)) 0;
    FStar.Seq.Properties.lemma_index_is_nth vh (owner (c - 5))

let col_kappa (lm lb: nat) (vh: Seq.seq nat) (c: nat)
  : Lemma (requires Seq.length vh == 6 /\ c < 158)
          (ensures LT.length (LY.column_kappas lm lb (Seq.seq_to_list vh)) == 158 /\
                   LT.index (LY.column_kappas lm lb (Seq.seq_to_list vh)) c == kappa_at lm lb vh c)
  = let hl = Seq.seq_to_list vh in
    col_split lm lb hl;
    col_high lm lb vh 5;
    lindex_append (front_of lm lb hl) (LY.table_kappas hl 0 LY.table_widths) c;
    if c < 5 then col_low lm lb vh c else col_high lm lb vh c

let kappas_eq (lm lb: nat) (vh: Seq.seq nat) (vk: Seq.seq nat)
  : Lemma (requires Seq.length vh == 6 /\ Seq.length vk == 158 /\
                    (forall (c: nat). c < 158 ==> Seq.index vk c == kappa_at lm lb vh c))
          (ensures vk == Seq.seq_of_list (LY.column_kappas lm lb (Seq.seq_to_list vh)))
  = let l = LY.column_kappas lm lb (Seq.seq_to_list vh) in
    col_kappa lm lb vh 0;
    let aux (c: nat { c < 158 }) : Lemma (Seq.index (Seq.seq_of_list l) c == Seq.index vk c) =
      col_kappa lm lb vh c;
      FStar.Seq.Properties.lemma_seq_of_list_index l c
    in
    FStar.Classical.forall_intro aux;
    assert (Seq.equal vk (Seq.seq_of_list l))

/// {2 The announced sizes}

/// A layout to name when there is none.
let no_layout : vlayout =
  { vbus = SB.layout_of 0 0 Seq.empty Seq.empty Seq.empty; vplacements = Seq.empty; vstack_log = 0; vheights = Seq.empty }

/// The layout of the announced sizes, `no_layout` if none.
let blay (bc: Seq.seq k) (lm: nat) (vr: Seq.seq U64.t) : vlayout =
  match build_layout bc lm (L.nats64 vr) with Some l -> l | None -> no_layout

/// What steps 1's checks leave, as a pure function of the eight scalars.
let ras_res (bc: Seq.seq k) (ann: Seq.seq e) : option (vlayout & nat) =
  if SV.seq_all high_zero ann then
    let log_memory = SV.k_to_nat (SV.get_d ann 0 zero).c0 in
    let table_rows = SV.seq_map low_nat (SV.drop_take ann 1 6) in
    let lir = SV.k_to_nat (SV.get_last_d ann zero).c0 in
    if 1 <= lir && lir <= 4 then
      match build_layout bc log_memory table_rows with
      | Some lay -> if 16 <= lay.vstack_log && lay.vstack_log <= 30 then Some (lay, lir) else None
      | None -> None
    else None
  else None

let ph_fields () : Lemma (ph.SV.n_tables == 6 /\ ph.SV.min_log_stack == 16 /\ ph.SV.max_log_stack == 30 /\
                         ph.SV.build_layout == build_layout /\ ph.SV.stack_log == inst_stack_log)
  = assert_norm (LY.min_log_stack == 16)

#push-options "--z3rlimit 40"
let run_ras1 (bc: Seq.seq k) (ann: Seq.seq e) (s: pstate)
  : Lemma (run (ras1 ph bc ann) s == (match ras_res bc ann with Some x -> Some (x, s) | None -> None))
  = ph_fields ();
    run_bind (require (SV.seq_all high_zero ann)) (ras2 ph bc ann) s;
    if SV.seq_all high_zero ann then begin
      let log_memory = SV.k_to_nat (SV.get_d ann 0 zero).c0 in
      let table_rows = SV.seq_map low_nat (SV.drop_take ann 1 ph.SV.n_tables) in
      let lir = SV.k_to_nat (SV.get_last_d ann zero).c0 in
      run_bind (require (1 <= lir && lir <= 4)) (ras3 ph bc log_memory table_rows lir) s;
      if 1 <= lir && lir <= 4 then begin
        run_bind (SV.lift_option (ph.SV.build_layout bc log_memory table_rows)) (ras4 ph lir) s;
        match build_layout bc log_memory table_rows with
        | Some lay ->
          run_bind (require (ph.SV.min_log_stack <= ph.SV.stack_log lay && ph.SV.stack_log lay <= ph.SV.max_log_stack))
                   (ras5 lay lir) s
        | None -> ()
      end
    end
#pop-options

/// The layout in memory: the bus's view, the heights, the stack's log-size, and every column's placement
/// (`LeanVm.Layout.placement_ok`).
let lay_rep (lay: vlayout) (bc: Seq.seq k) (lm lb sl: U32.t) (vh: Seq.seq U32.t) (vr: Seq.seq U64.t) (vc: Seq.seq bool)
            (vv: Seq.seq U32.t) (vi: Seq.seq U64.t) : prop =
  BS.sizes_ok lm lb vh /\ 1 <= U32.v lm /\ Seq.length vr == 6 /\ 9 <= U32.v (Seq.index vh 5) /\
  lay.vbus == BS.lay_of (U32.v lm) (U32.v lb) bc vh vr /\
  lay.vheights == L.nats32 vh /\ lay.vstack_log == U32.v sl /\ 16 <= U32.v sl /\ U32.v sl <= 30 /\
  Seq.length bc == pow2 (U32.v lb + 4) /\
  Seq.length lay.vplacements == 158 /\ Seq.length vc == 158 /\ Seq.length vv == 158 /\ Seq.length vi == 158 /\
  (forall (c: nat). c < 158 ==>
     L.placement_ok (Seq.index lay.vplacements c) (Seq.index vc c) (Seq.index vv c) (Seq.index vi c)) /\
  (forall (c: nat). c < 158 ==> U32.v (Seq.index vv c) <= 36)

/// What `sizes_impl` returns: whether step 1 passed, the memory's and the bytecode's log-sizes, the stack's
/// log-size and the rate exponent.
type sres = { sok: bool; slm: U32.t; slb: U32.t; ssl: U32.t; srate: U32.t }

inline_for_extraction
let fail_s : sres = Mksres false 0ul 0ul 0ul 0ul

/// {2 The heights}

let rows_le (vr: Seq.seq U64.t) : prop = forall (i: nat). i < Seq.length vr ==> U64.v (Seq.index vr i) <= pow2 30

let heights_ok (vr: Seq.seq U64.t) (vh: Seq.seq U32.t) (n: nat) : prop =
  Seq.length vr == 6 /\ Seq.length vh == 6 /\ n <= 6 /\
  (forall (t: nat). t < n ==> U32.v (Seq.index vh t) == height_at (L.nats64 vr) t)

let rec bit_length_le (n: nat) (k: nat) : Lemma (requires n < pow2 k) (ensures ML.bit_length n <= k) (decreases k) =
  if k = 0 then () else if n = 0 then () else begin
    FStar.Math.Lemmas.pow2_double_mult (k - 1);
    bit_length_le (n / 2) (k - 1)
  end

let log2_ceil_le (r: nat) : Lemma (requires r <= pow2 30) (ensures ML.log2_ceil r <= 30) =
  bit_length_le (if r = 0 then 0 else r - 1) 30

#push-options "--z3rlimit 60"
fn heights_impl (rows: A.array U64.t) (heights: A.array U32.t)
                (#pr: perm) (#vr: erased (Seq.seq U64.t)) (#vh: erased (Seq.seq U32.t))
requires A.pts_to rows #pr vr ** A.pts_to heights vh **
         pure (Seq.length vr == 6 /\ Seq.length vh == 6 /\ rows_le vr)
ensures exists* vh'. A.pts_to rows #pr vr ** A.pts_to heights vh' **
  pure (heights_ok vr vh' 6 /\ (forall (t: nat). t < 6 ==> U32.v (Seq.index vh' t) <= 30) /\
        9 <= U32.v (Seq.index vh' 5))
{
  let mut t = 0sz;
  while (let vt = !t; SZ.lt vt 6sz)
  invariant exists* (vt: SZ.t) (vh1: Seq.seq U32.t).
    R.pts_to t vt ** A.pts_to rows #pr vr ** A.pts_to heights vh1 **
    pure (SZ.v vt <= 6 /\ heights_ok vr vh1 (SZ.v vt) /\
          (forall (j: nat). j < SZ.v vt ==> U32.v (Seq.index vh1 j) <= 30) /\
          (SZ.v vt == 6 ==> 9 <= U32.v (Seq.index vh1 5)))
  decreases (6 - SZ.v (!t))
  {
    let vt = !t;
    let r = A.(rows.(vt));
    log2_ceil_le (U64.v r);
    let h = MI.log2_ceil_impl r;
    let fl = (if SZ.eq vt 5sz then 9ul else 0ul);
    let v = (if U32.gte h fl then h else fl);
    assert (pure (U32.v v == height_at (L.nats64 vr) (SZ.v vt)));
    A.(heights.(vt) <- v);
    t := SZ.add vt 1sz;
  };
  ()
}
#pop-options

/// {2 The columns' log-sizes}

inline_for_extraction
let owner_u (k: U32.t { U32.v k < 153 }) : r: SZ.t { SZ.v r == owner (U32.v k) } =
  if U32.lt k 13ul then 0sz else if U32.lt k 26ul then 1sz else if U32.lt k 33ul then 2sz
  else if U32.lt k 47ul then 3sz else if U32.lt k 61ul then 4sz else 5sz

let kappas_done (lm lb: U32.t) (vh: Seq.seq U32.t) (vk: Seq.seq U32.t) (n: nat) : prop =
  Seq.length vh == 6 /\ Seq.length vk == 158 /\ n <= 158 /\
  (forall (c: nat). c < n ==> U32.v (Seq.index vk c) == kappa_at (U32.v lm) (U32.v lb) (L.nats32 vh) c)

#push-options "--z3rlimit 80"
fn kappas_impl (lm lb: U32.t) (heights: A.array U32.t) (kap: A.array U32.t)
               (#ph: perm) (#vh: erased (Seq.seq U32.t)) (#vk: erased (Seq.seq U32.t))
requires A.pts_to heights #ph vh ** A.pts_to kap vk **
         pure (Seq.length vh == 6 /\ Seq.length vk == 158 /\ U32.v lm <= 30 /\ U32.v lb <= 30 /\
               (forall (t: nat). t < 6 ==> U32.v (Seq.index vh t) <= 30))
ensures exists* vk'. A.pts_to heights #ph vh ** A.pts_to kap vk' **
  pure (kappas_done lm lb vh vk' 158 /\ (forall (c: nat). c < 158 ==> U32.v (Seq.index vk' c) <= 36))
{
  A.(kap.(0sz) <- lm);
  A.(kap.(1sz) <- lm);
  A.(kap.(2sz) <- lm);
  A.(kap.(3sz) <- lb);
  let h5 = A.(heights.(5sz));
  A.(kap.(4sz) <- U32.add h5 6ul);
  let mut c = 5sz;
  while (let vc = !c; SZ.lt vc 158sz)
  invariant exists* (vc: SZ.t) (vk1: Seq.seq U32.t).
    R.pts_to c vc ** A.pts_to heights #ph vh ** A.pts_to kap vk1 **
    pure (5 <= SZ.v vc /\ SZ.v vc <= 158 /\ kappas_done lm lb vh vk1 (SZ.v vc) /\
          (forall (j: nat). j < SZ.v vc ==> U32.v (Seq.index vk1 j) <= 36))
  decreases (158 - SZ.v (!c))
  {
    let vc = !c;
    let kk = SZ.sizet_to_uint32 (SZ.sub vc 5sz);
    let t = owner_u kk;
    let h = A.(heights.(t));
    A.(kap.(vc) <- h);
    c := SZ.add vc 1sz;
  };
  ()
}
#pop-options

/// {2 Step 1}

let high_ok (ann: Seq.seq e) (n: nat) : prop =
  Seq.length ann == 8 /\ n <= 8 /\ (forall (i: nat). i < n ==> high_zero (Seq.index ann i))

#push-options "--z3rlimit 40"
fn high_zero_impl (ann: A.array e) (#pa: perm) (#va: erased (Seq.seq e))
requires A.pts_to ann #pa va ** pure (Seq.length va == 8)
returns ok: bool
ensures A.pts_to ann #pa va ** pure (Seq.length va == 8 /\ ok == SV.seq_all high_zero va)
{
  seq_all_iff high_zero va;
  let mut i = 0sz;
  let mut ok = true;
  while (let vi = !i; SZ.lt vi 8sz)
  invariant exists* (vi: SZ.t) (vok: bool).
    R.pts_to i vi ** R.pts_to ok vok ** A.pts_to ann #pa va **
    pure (SZ.v vi <= 8 /\ (vok <==> high_ok va (SZ.v vi)))
  decreases (8 - SZ.v (!i))
  {
    let vi = !i;
    let x = A.(ann.(vi));
    let vok = !ok;
    ok := (vok && U64.eq x.c1 0uL);
    i := SZ.add vi 1sz;
  };
  !ok
}
#pop-options

let rows_spec (ann: Seq.seq e) (vr: Seq.seq U64.t)
  : Lemma (requires Seq.length ann == 8 /\ Seq.length vr == 6 /\
                    (forall (i: nat). i < 6 ==> Seq.index vr i == (Seq.index ann (i + 1)).c0))
          (ensures SV.seq_map low_nat (SV.drop_take ann 1 6) == L.nats64 vr)
  = seq_map_index low_nat (SV.drop_take ann 1 6);
    assert (Seq.equal (SV.seq_map low_nat (SV.drop_take ann 1 6)) (L.nats64 vr))

let rows_all (vr: Seq.seq U64.t)
  : Lemma (SV.seq_all row_ok (L.nats64 vr) <==> rows_le vr)
  = seq_all_iff row_ok (L.nats64 vr)

/// The layout's facts once `buildLayout` succeeded, from the code's arrays.
let build_facts (bc: Seq.seq k) (lm lb: U32.t) (ll: nat) (vr: Seq.seq U64.t) (vh: Seq.seq U32.t) (vk: Seq.seq U32.t)
  : Lemma (requires ML.log2_strict (Seq.length bc) == Some ll /\ 4 <= ll /\ U32.v lb == ll - 4 /\ U32.v lb <= 30 /\
                    1 <= U32.v lm /\ U32.v lm <= 30 /\ rows_le vr /\ Seq.length vr == 6 /\
                    heights_ok vr vh 6 /\ kappas_done lm lb vh vk 158)
          (ensures Some? (build_layout bc (U32.v lm) (L.nats64 vr)) /\
                   (let lay = Some?.v (build_layout bc (U32.v lm) (L.nats64 vr)) in
                    lay.vbus == BS.lay_of (U32.v lm) (U32.v lb) bc vh vr /\ lay.vheights == L.nats32 vh /\
                    (lay.vplacements, lay.vstack_log) == LY.placements_of (L.nats32 vk)))
  = rows_all vr;
    let rows = L.nats64 vr in
    assert (Seq.equal (heights_of rows) (L.nats32 vh));
    kappas_eq (U32.v lm) (U32.v lb) (L.nats32 vh) (L.nats32 vk)

/// A power of two's exponent.
let rec pow2_strict (n: nat) : Lemma (requires ML.is_pow2 n) (ensures n == pow2 (ML.bit_length n - 1)) (decreases n) =
  if n = 1 then () else pow2_strict (n / 2)

let placement_vc (kn: Seq.seq nat) (c: nat)
  : Lemma (requires c < Seq.length kn)
          (ensures Seq.length (fst (LY.placements_of kn)) == Seq.length kn /\
                   (match Seq.index (fst (LY.placements_of kn)) c with
                    | Some p -> p.LY.variable_count == Seq.index kn c
                    | None -> True))
  = ()

let placements_facts (vk: Seq.seq U32.t) (vc: Seq.seq bool) (vv: Seq.seq U32.t) (vi: Seq.seq U64.t)
  : Lemma (requires Seq.length vk == 158 /\ Seq.length vc == 158 /\ Seq.length vv == 158 /\ Seq.length vi == 158 /\
                    Seq.length (fst (LY.placements_of (L.nats32 vk))) == 158 /\
                    (forall (c: nat). c < 158 ==> U32.v (Seq.index vk c) <= 36) /\
                    (forall (c: nat). c < 158 ==>
                       L.placement_ok (Seq.index (fst (LY.placements_of (L.nats32 vk))) c) (Seq.index vc c)
                         (Seq.index vv c) (Seq.index vi c)))
          (ensures forall (c: nat). c < 158 ==> U32.v (Seq.index vv c) <= 36)
  = let aux (c: nat) : Lemma (c < 158 ==> U32.v (Seq.index vv c) <= 36) =
      if c < 158 then placement_vc (L.nats32 vk) c
    in
    FStar.Classical.forall_intro aux

/// Step 1's checks fail before the layout.
let ras_fail_head (bc: Seq.seq k) (ann: Seq.seq e)
  : Lemma (requires Seq.length ann == 8 /\
                    (not (SV.seq_all high_zero ann) \/ U64.v (Seq.index ann 7).c0 < 1 \/ U64.v (Seq.index ann 7).c0 > 4))
          (ensures ras_res bc ann == None)
  = ()

/// `buildLayout` fails.
let build_none (bc: Seq.seq k) (lm: nat) (vr: Seq.seq U64.t)
  : Lemma (requires Seq.length vr == 6 /\
                    (None? (ML.log2_strict (Seq.length bc)) \/
                     (Some? (ML.log2_strict (Seq.length bc)) /\
                      (Some?.v (ML.log2_strict (Seq.length bc)) < 4 \/ Some?.v (ML.log2_strict (Seq.length bc)) - 4 > 30)) \/
                     lm < 1 \/ lm > 30 \/ ~(rows_le vr)))
          (ensures build_layout bc lm (L.nats64 vr) == None)
  = rows_all vr

let ras_fail_build (bc: Seq.seq k) (ann: Seq.seq e) (vr: Seq.seq U64.t)
  : Lemma (requires Seq.length ann == 8 /\ Seq.length vr == 6 /\
                    (forall (i: nat). i < 6 ==> Seq.index vr i == (Seq.index ann (i + 1)).c0) /\
                    build_layout bc (U64.v (Seq.index ann 0).c0) (L.nats64 vr) == None)
          (ensures ras_res bc ann == None)
  = rows_spec ann vr

#push-options "--z3rlimit 100 --fuel 1 --ifuel 1"
/// Step 1 once the scalars pass: the result is the layout the arrays hold, if its stack is in range.
let ras_ok (bc: Seq.seq k) (ann: Seq.seq e) (lm lb t: U32.t) (rate: U64.t) (ll: nat) (vr: Seq.seq U64.t)
           (vh vk: Seq.seq U32.t) (vc: Seq.seq bool) (vv: Seq.seq U32.t) (vi: Seq.seq U64.t)
  : Lemma (requires Seq.length ann == 8 /\ SV.seq_all high_zero ann /\ rate == (Seq.index ann 7).c0 /\
                    1 <= U64.v rate /\ U64.v rate <= 4 /\ Seq.length vr == 6 /\
                    (forall (i: nat). i < 6 ==> Seq.index vr i == (Seq.index ann (i + 1)).c0) /\
                    U32.v lm == U64.v (Seq.index ann 0).c0 /\ 1 <= U32.v lm /\ U32.v lm <= 30 /\
                    ML.log2_strict (Seq.length bc) == Some ll /\ 4 <= ll /\ U32.v lb == ll - 4 /\ U32.v lb <= 30 /\
                    rows_le vr /\ heights_ok vr vh 6 /\ (forall (q: nat). q < 6 ==> U32.v (Seq.index vh q) <= 30) /\
                    9 <= U32.v (Seq.index vh 5) /\ kappas_done lm lb vh vk 158 /\
                    (forall (c: nat). c < 158 ==> U32.v (Seq.index vk c) <= 36) /\
                    Seq.length vc == 158 /\ Seq.length vv == 158 /\ Seq.length vi == 158 /\
                    Seq.length (fst (LY.placements_of (L.nats32 vk))) == 158 /\
                    (forall (c: nat). c < 158 ==>
                       L.placement_ok (Seq.index (fst (LY.placements_of (L.nats32 vk))) c) (Seq.index vc c)
                         (Seq.index vv c) (Seq.index vi c)) /\
                    U32.v t == snd (LY.placements_of (L.nats32 vk)))
          (ensures ras_res bc ann == (if 16 <= U32.v t && U32.v t <= 30 then Some (blay bc (U32.v lm) vr, U64.v rate)
                                      else None) /\
                   (16 <= U32.v t /\ U32.v t <= 30 ==> lay_rep (blay bc (U32.v lm) vr) bc lm lb t vh vr vc vv vi))
  = rows_spec ann vr;
    build_facts bc lm lb ll vr vh vk;
    placements_facts vk vc vv vi;
    pow2_strict (Seq.length bc);
    let rows = L.nats64 vr in
    let lay = blay bc (U32.v lm) vr in
    assert (SV.k_to_nat (SV.get_d ann 0 zero).c0 == U32.v lm);
    assert (SV.k_to_nat (SV.get_last_d ann zero).c0 == U64.v rate);
    assert (build_layout bc (U32.v lm) rows == Some lay);
    assert (lay.vstack_log == U32.v t);
    assert (lay.vplacements == fst (LY.placements_of (L.nats32 vk)))
#pop-options

inline_for_extraction
let cast_small (x: U64.t { U64.v x <= 30 }) : r: U32.t { U32.v r == U64.v x } = FStar.Int.Cast.uint64_to_uint32 x

let ras_done (bc: Seq.seq k) (s0 s1: pstate) (ann: Seq.seq e) (x: vlayout & nat)
  : Lemma (requires run (read_scalars 8) s0 == Some (ann, s1) /\ ras_res bc ann == Some x)
          (ensures run (ras ph bc) s0 == Some (x, s1))
  = ph_fields ();
    run_bind (read_scalars 8) (ras1 ph bc) s0;
    run_ras1 bc ann s1

let rows_copied (ann: Seq.seq e) (vr: Seq.seq U64.t) (n: nat) : prop =
  Seq.length ann == 8 /\ Seq.length vr == 6 /\ n <= 6 /\
  (forall (j: nat). j < n ==> Seq.index vr j == (Seq.index ann (j + 1)).c0)

#push-options "--z3rlimit 60"
/// The six row counts, and whether each is at most `2^30`.
fn rows_impl (ann: A.array e) (rows: A.array U64.t) (#pa: perm) (#va: erased (Seq.seq e)) (#vr: erased (Seq.seq U64.t))
requires A.pts_to ann #pa va ** A.pts_to rows vr ** pure (Seq.length va == 8 /\ Seq.length vr == 6)
returns ok: bool
ensures exists* vr'. A.pts_to ann #pa va ** A.pts_to rows vr' ** pure (rows_copied va vr' 6 /\ (ok <==> rows_le vr'))
{
  let mut i = 0sz;
  let mut rok = true;
  assert_norm (pow2 30 == 1073741824);
  while (let vi = !i; SZ.lt vi 6sz)
  invariant exists* (vi1: SZ.t) (vrok: bool) (vr1: Seq.seq U64.t).
    R.pts_to i vi1 ** R.pts_to rok vrok ** A.pts_to ann #pa va ** A.pts_to rows vr1 **
    pure (SZ.v vi1 <= 6 /\ rows_copied va vr1 (SZ.v vi1) /\
          (vrok <==> (forall (q: nat). q < SZ.v vi1 ==> U64.v (Seq.index vr1 q) <= pow2 30)))
  decreases (6 - SZ.v (!i))
  {
    let vi1 = !i;
    let x = A.(ann.(SZ.add vi1 1sz));
    A.(rows.(vi1) <- x.c0);
    let vrok = !rok;
    rok := (vrok && U64.lte x.c0 1073741824uL);
    i := SZ.add vi1 1sz;
  };
  !rok
}
#pop-options

#push-options "--z3rlimit 100"
/// `buildLayout`'s tables of heights, log-sizes and placements, once its checks pass; returns the stack's log-size.
fn build_impl (lm lb: U32.t) (heights: A.array U32.t) (rows: A.array U64.t) (kap lsz: A.array U32.t)
              (loff: A.array U64.t) (com: A.array bool) (vars: A.array U32.t) (idx: A.array U64.t)
              (#pr: perm) (#vr: erased (Seq.seq U64.t)) (#vh #vk #vs: erased (Seq.seq U32.t)) (#vo: erased (Seq.seq U64.t))
              (#vc: erased (Seq.seq bool)) (#vv: erased (Seq.seq U32.t)) (#vi: erased (Seq.seq U64.t))
requires A.pts_to heights vh ** A.pts_to rows #pr vr ** A.pts_to kap vk ** A.pts_to lsz vs ** A.pts_to loff vo **
         A.pts_to com vc ** A.pts_to vars vv ** A.pts_to idx vi **
         pure (U32.v lm <= 30 /\ U32.v lb <= 30 /\ Seq.length vr == 6 /\ rows_le vr /\ Seq.length vh == 6 /\
               Seq.length vk == 158 /\ Seq.length vs == 158 /\ Seq.length vo == 158 /\ Seq.length vc == 158 /\
               Seq.length vv == 158 /\ Seq.length vi == 158)
returns t: U32.t
ensures exists* vh' vk' vs' vo' vc' vv' vi'.
  A.pts_to heights vh' ** A.pts_to rows #pr vr ** A.pts_to kap vk' ** A.pts_to lsz vs' ** A.pts_to loff vo' **
  A.pts_to com vc' ** A.pts_to vars vv' ** A.pts_to idx vi' **
  pure (Seq.length vs' == 158 /\ Seq.length vo' == 158 /\
        heights_ok vr vh' 6 /\ (forall (q: nat). q < 6 ==> U32.v (Seq.index vh' q) <= 30) /\
        9 <= U32.v (Seq.index vh' 5) /\ kappas_done lm lb vh' vk' 158 /\
        (forall (c: nat). c < 158 ==> U32.v (Seq.index vk' c) <= 36) /\
        Seq.length vc' == 158 /\ Seq.length vv' == 158 /\ Seq.length vi' == 158 /\
        Seq.length (fst (LY.placements_of (L.nats32 vk'))) == 158 /\
        (forall (c: nat). c < 158 ==>
           L.placement_ok (Seq.index (fst (LY.placements_of (L.nats32 vk'))) c) (Seq.index vc' c)
             (Seq.index vv' c) (Seq.index vi' c)) /\
        U32.v t == snd (LY.placements_of (L.nats32 vk')))
{
  A.pts_to_len lsz;
  A.pts_to_len loff;
  heights_impl rows heights;
  kappas_impl lm lb heights kap;
  let t = L.placements_of_impl kap 158sz lsz loff com vars idx;
  A.pts_to_len lsz;
  A.pts_to_len loff;
  t
}
#pop-options

#push-options "--z3rlimit 100 --fuel 1 --ifuel 1"
/// `readAnnouncedSizes bytecode`: on success the arrays hold the layout (`lay_rep`) and the run returns it with the
/// rate exponent. `ann` (8) and `lsz`, `loff` (158) are scratch.
fn sizes_impl (w: warr) (ann: A.array e) (heights: A.array U32.t) (rows: A.array U64.t) (kap lsz: A.array U32.t)
              (loff: A.array U64.t) (com: A.array bool) (vars: A.array U32.t) (idx: A.array U64.t)
              (bc: A.array U64.t) (len: SZ.t)
              (#pd: erased pdata) (#o: erased (option pstate)) (#pb: perm) (#vbc: erased (Seq.seq U64.t))
              (#va: erased (Seq.seq e)) (#vh #vk #vs: erased (Seq.seq U32.t)) (#vr #vo: erased (Seq.seq U64.t))
              (#vc: erased (Seq.seq bool)) (#vv: erased (Seq.seq U32.t)) (#vi: erased (Seq.seq U64.t))
requires world w pd o ** A.pts_to ann va ** A.pts_to heights vh ** A.pts_to rows vr ** A.pts_to kap vk **
         A.pts_to lsz vs ** A.pts_to loff vo ** A.pts_to com vc ** A.pts_to vars vv ** A.pts_to idx vi **
         A.pts_to bc #pb vbc **
         pure (Some? o /\ SZ.v len == Seq.length vbc /\ Seq.length vbc < pow2 64 /\ Seq.length va == 8 /\
               Seq.length vh == 6 /\ Seq.length vr == 6 /\ Seq.length vk == 158 /\ Seq.length vs == 158 /\
               Seq.length vo == 158 /\ Seq.length vc == 158 /\ Seq.length vv == 158 /\ Seq.length vi == 158)
returns r: sres
ensures exists* o' va' vh' vr' vk' vs' vo' vc' vv' vi'.
  world w pd o' ** A.pts_to ann va' ** A.pts_to heights vh' ** A.pts_to rows vr' ** A.pts_to kap vk' **
  A.pts_to lsz vs' ** A.pts_to loff vo' ** A.pts_to com vc' ** A.pts_to vars vv' ** A.pts_to idx vi' **
  A.pts_to bc #pb vbc **
  pure (Some? o /\ Seq.length va' == 8 /\ Seq.length vh' == 6 /\ Seq.length vr' == 6 /\ Seq.length vk' == 158 /\
        Seq.length vs' == 158 /\ Seq.length vo' == 158 /\ Seq.length vc' == 158 /\ Seq.length vv' == 158 /\
        Seq.length vi' == 158 /\
        ran_to (ras ph vbc) (Some?.v o) r.sok (blay vbc (U32.v r.slm) vr', U32.v r.srate) o' /\
        (r.sok ==> nroots o' == nroots o /\
                   lay_rep (blay vbc (U32.v r.slm) vr') vbc r.slm r.slb r.ssl vh' vr' vc' vv' vi'))
{
  let s0 : erased pstate = hide (Some?.v (reveal o));
  ph_fields ();
  run_bind (read_scalars 8) (ras1 ph vbc) s0;
  let ok1 = w_read w ann 0sz 8sz;
  if (not ok1) {
    fail_s
  } else {
    with o1 va1. assert (world w pd o1 ** A.pts_to ann va1);
    let s1 : erased pstate = hide (st_of o1 s0);
    assert (pure (Seq.equal (Seq.slice va1 0 8) va1));
    run_ras1 vbc va1 s1;
    let hz = high_zero_impl ann;
    let a7 = A.(ann.(7sz));
    let rate = a7.c0;
    if (not hz || U64.lt rate 1uL || U64.gt rate 4uL) {
      ras_fail_head vbc va1;
      fail_s
    } else {
      let rows_ok = rows_impl ann rows;
      with vr1. assert (A.pts_to rows vr1);
      let a0 = A.(ann.(0sz));
      let lm64 = a0.c0;
      assert (pure (lm64 == (Seq.index va1 0).c0));
      let len64 = SZ.sizet_to_uint64 len;
      assert (pure (U64.v len64 == Seq.length vbc));
      let lg = MI.log2_strict_impl len64;
      assert (pure (lg.MI.ok ==> ML.log2_strict (Seq.length vbc) == Some (U32.v lg.MI.log)));
      if (not lg.ok || U32.lt lg.log 4ul || U64.lt lm64 1uL || U64.gt lm64 30uL || not rows_ok ||
          U32.gt (U32.sub lg.log 4ul) 30ul) {
        build_none vbc (U64.v lm64) vr1;
        ras_fail_build vbc va1 vr1;
        fail_s
      } else {
        let lm = cast_small lm64;
        assert (pure (U32.v lm == U64.v (Seq.index va1 0).c0));
        let lb = U32.sub lg.log 4ul;
        let t = build_impl lm lb heights rows kap lsz loff com vars idx;
        with vh1 vk1 vc1 vv1 vi1.
          assert (A.pts_to heights vh1 ** A.pts_to kap vk1 ** A.pts_to com vc1 ** A.pts_to vars vv1 ** A.pts_to idx vi1);
        ras_ok vbc va1 lm lb t rate (U32.v lg.log) vr1 vh1 vk1 vc1 vv1 vi1;
        if (U32.lt t 16ul || U32.gt t 30ul) {
          fail_s
        } else {
          let rate32 = cast_small rate;
          assert (pure (run (read_scalars 8) s0 == Some (reveal va1, reveal s1)));
          ras_done vbc s0 s1 va1 (blay vbc (U32.v lm) vr1, U64.v rate);
          Mksres true lm lb t rate32
        }
      }
    }
  }
}
#pop-options
