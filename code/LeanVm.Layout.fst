module LeanVm.Layout

/// The stack layout: `eq_above`, `stack_point`, `stack_offsets_impl` and `placements_of_impl`, proved equal to
/// `LeanVm.Spec.Layout`'s `eq_above`, `stack_point`, `stack_offsets` and `placements_of`.
///
/// `stack_offsets_impl` places blocks size by size from the largest down, each size in index order, as the Low* port
/// does; `S.enum_is_order` proves that order is the spec's sort.

#lang-pulse

#set-options "--smtencoding.nl_arith_repr wrapped --smtencoding.l_arith_repr native --smtencoding.elim_box true"

open Pulse.Lib.Pervasives
open LeanVm.Field

module S = LeanVm.Spec.Layout
module A = Pulse.Lib.Array
module SZ = FStar.SizeT
module Seq = FStar.Seq
module U32 = FStar.UInt32
module U64 = FStar.UInt64
module R = Pulse.Lib.Reference

/// `index >> variables`, zero once the shift passes the word.
inline_for_extraction
let selector (index: U64.t) (variables: U32.t { U32.v variables <= 64 })
  : r: U64.t { U64.v r == U64.v index / pow2 (U32.v variables) }
  = if U32.lt variables 64ul then begin
      FStar.UInt.shift_right_value_lemma #64 (U64.v index) (U32.v variables);
      U64.shift_right index variables
    end else begin
      S.div_pow2_big (U64.v index) (U32.v variables);
      0uL
    end

/// Bit `k` of `sel` as `0` or `1` in E.
inline_for_extraction
let bit (sel: U64.t) (k: U32.t { U32.v k < 64 }) : r: e { r == S.bit_of (U64.v sel) (U32.v k) } =
  LeanVm.Multilinear.bit_e sel k

/// `Placement::eq_above`: the equality weight of `point`'s coordinates above the window.
fn eq_above (point: A.array e) (n variables: U32.t) (index: U64.t) (#pm: perm) (#vp: erased (Seq.seq e))
requires A.pts_to point #pm vp **
         pure (Seq.length vp == U32.v n /\ U32.v n <= 64 /\ U32.v variables <= U32.v n)
returns r: e
ensures A.pts_to point #pm vp ** pure (r == S.eq_above (S.Mkplacement (U32.v variables) (U64.v index)) vp)
{
  let sel = selector index variables;
  S.eq_above_loop (S.Mkplacement (U32.v variables) (U64.v index)) vp;
  let mut acc = one;
  let mut k = 0ul;
  while (let vk = !k; U32.lt (U32.add variables vk) n)
  invariant exists* (vk: U32.t) (vacc: e).
    R.pts_to k vk ** R.pts_to acc vacc ** A.pts_to point #pm vp **
    pure (U32.v variables + U32.v vk <= U32.v n /\
          vacc == S.eq_above_upto (U64.v sel) (U32.v variables) vp (U32.v vk))
  decreases (U32.v n - U32.v variables - U32.v (!k))
  {
    let vk = !k;
    let x = A.(point.(SZ.uint32_to_sizet (U32.add variables vk)));
    let b = bit sel vk;
    let vacc = !acc;
    acc := emul vacc (eadd (eadd one b) x);
    k := U32.add vk 1ul;
  };
  !acc
}

/// `Placement::stack_point`: `point` in the low `variables` coordinates of `out`, the bits of
/// `index >> variables` above it.
fn stack_point (point: A.array e) (variables: U32.t) (index: U64.t) (stack_log: U32.t) (out: A.array e)
  (#pm: perm) (#vp: erased (Seq.seq e)) (#vout: erased (Seq.seq e))
requires A.pts_to point #pm vp ** A.pts_to out vout **
         pure (Seq.length vp == U32.v variables /\ U32.v variables <= U32.v stack_log /\
               U32.v stack_log <= 64 /\ Seq.length vout == U32.v stack_log)
ensures A.pts_to point #pm vp **
        (exists* (v: Seq.seq e). A.pts_to out v **
          pure (v == S.stack_point (S.Mkplacement (U32.v variables) (U64.v index)) vp (U32.v stack_log)))
{
  let sel = selector index variables;
  let mut j = 0ul;
  while (let vj = !j; U32.lt vj stack_log)
  invariant exists* (vj: U32.t) (vo: Seq.seq e).
    R.pts_to j vj ** A.pts_to out vo ** A.pts_to point #pm vp **
    pure (U32.v vj <= U32.v stack_log /\ Seq.length vo == U32.v stack_log /\
          (forall (i: nat). i < U32.v vj ==>
            Seq.index vo i ==
            Seq.index (S.stack_point (S.Mkplacement (U32.v variables) (U64.v index)) vp (U32.v stack_log)) i))
  decreases (U32.v stack_log - U32.v (!j))
  {
    let vj = !j;
    S.stack_point_index (S.Mkplacement (U32.v variables) (U64.v index)) vp (U32.v stack_log) (U32.v vj);
    let v =
      if U32.lt vj variables then A.(point.(SZ.uint32_to_sizet vj))
      else bit sel (U32.sub vj variables);
    assert (pure (v == Seq.index (S.stack_point (S.Mkplacement (U32.v variables) (U64.v index)) vp
                                   (U32.v stack_log)) (U32.v vj)));
    A.(out.(SZ.uint32_to_sizet vj) <- v);
    j := U32.add vj 1ul;
  };
  with vo. assert (A.pts_to out vo);
  assert (pure (Seq.equal vo (S.stack_point (S.Mkplacement (U32.v variables) (U64.v index)) vp (U32.v stack_log))));
}

/// {2 Stack offsets}

/// The words of an array as naturals.
let nats32 (s: Seq.seq U32.t) : Seq.seq nat = Seq.init (Seq.length s) (fun i -> (U32.v (Seq.index s i) <: nat))
let nats64 (s: Seq.seq U64.t) : Seq.seq nat = Seq.init (Seq.length s) (fun i -> (U64.v (Seq.index s i) <: nat))

let nats64_upd (s: Seq.seq U64.t) (i: nat { i < Seq.length s }) (x: U64.t)
  : Lemma (nats64 (Seq.upd s i x) == Seq.upd (nats64 s) i (U64.v x))
  = assert (Seq.equal (nats64 (Seq.upd s i x)) (Seq.upd (nats64 s) i (U64.v x)))

/// What is left to place from index `i` of size `s`, then every smaller size.
let rest (ss: Seq.seq nat) (n s i: nat) : list nat =
  FStar.List.Tot.append (S.blocks_of ss s i n) (S.enum_below ss n s)

/// The fold over what is left, from the code's state.
let left (ss: Seq.seq nat) (vo: Seq.seq U64.t) (run: nat) (l: list nat) : Seq.seq nat & nat =
  FStar.List.Tot.fold_left (S.place ss) (nats64 vo, run) l

let rest_place (ss: Seq.seq nat) (n s i: nat) (vo: Seq.seq U64.t) (run: U64.t) (x: U64.t)
  : Lemma (requires i < n /\ i < Seq.length vo /\ S.size_of ss i = s /\ U64.v x == U64.v run + pow2 s)
          (ensures rest ss n s i == i :: rest ss n s (i + 1) /\
                   left ss vo (U64.v run) (rest ss n s i) ==
                   left ss (Seq.upd vo i run) (U64.v x) (rest ss n s (i + 1)) /\
                   S.weight ss (rest ss n s i) == pow2 s + S.weight ss (rest ss n s (i + 1)))
  = nats64_upd vo i run

let rest_skip (ss: Seq.seq nat) (n s i: nat)
  : Lemma (requires i < n /\ S.size_of ss i <> s) (ensures rest ss n s i == rest ss n s (i + 1))
  = ()

let rest_end (ss: Seq.seq nat) (n s: nat)
  : Lemma (rest ss n s n == S.enum_below ss n s)
  = ()

let rest_start (ss: Seq.seq nat) (n k: nat)
  : Lemma (requires k > 0) (ensures S.enum_below ss n k == rest ss n (k - 1) 0)
  = ()

#push-options "--z3rlimit 40"
/// `offsets[0, n)` gets zero.
fn zero_offsets (offsets: A.array U64.t) (n: SZ.t) (#vo: erased (Seq.seq U64.t))
requires A.pts_to offsets vo ** pure (Seq.length vo == SZ.v n)
ensures exists* vo'. A.pts_to offsets vo' ** pure (Seq.length vo' == SZ.v n /\ nats64 vo' == Seq.create (SZ.v n) 0)
{
  let mut i = 0sz;
  while (let vi = !i; SZ.lt vi n)
  invariant exists* (vi: SZ.t) (v: Seq.seq U64.t).
    R.pts_to i vi ** A.pts_to offsets v **
    pure (SZ.v vi <= SZ.v n /\ Seq.length v == SZ.v n /\ (forall (j: nat). j < SZ.v vi ==> U64.v (Seq.index v j) == 0))
  decreases (SZ.v n - SZ.v (!i))
  {
    let vi = !i;
    A.(offsets.(vi) <- 0uL);
    i := SZ.add vi 1sz;
  };
  with v. assert (A.pts_to offsets v);
  assert (pure (Seq.equal (nats64 v) (Seq.create (SZ.v n) 0)));
}
#pop-options

let place_bound (n top: nat) (s: nat { s < 64 }) (run w: nat)
  : Lemma (requires run + pow2 s + w + n <= n * pow2 (top + 1) /\ n * pow2 (top + 1) <= pow2 64)
          (ensures run + pow2 s < pow2 64 /\ FStar.UInt.fits (run + pow2 s) 64)
  = ()

#push-options "--z3rlimit 80"
/// The blocks of size `s`, in index order, from `run`: each block's offset; returns the total after them.
fn place_size (sizes: A.array U32.t) (n: SZ.t) (s: U32.t) (offsets: A.array U64.t) (run0: U64.t)
  (#ps: perm) (#vs: erased (Seq.seq U32.t)) (#vo: erased (Seq.seq U64.t)) (#top: erased nat) (#target: erased (Seq.seq nat & nat))
requires A.pts_to sizes #ps vs ** A.pts_to offsets vo **
  pure (Seq.length vs == SZ.v n /\ Seq.length vo == SZ.v n /\ U32.v s < 64 /\ SZ.v n * pow2 (top + 1) <= pow2 64 /\
        left (nats32 vs) vo (U64.v run0) (rest (nats32 vs) (SZ.v n) (U32.v s) 0) == reveal target /\
        U64.v run0 + S.weight (nats32 vs) (rest (nats32 vs) (SZ.v n) (U32.v s) 0) + SZ.v n <= SZ.v n * pow2 (top + 1))
returns run: U64.t
ensures A.pts_to sizes #ps vs ** (exists* vo'. A.pts_to offsets vo' **
  pure (Seq.length vo' == SZ.v n /\
        left (nats32 vs) vo' (U64.v run) (S.enum_below (nats32 vs) (SZ.v n) (U32.v s)) == reveal target /\
        U64.v run + S.weight (nats32 vs) (S.enum_below (nats32 vs) (SZ.v n) (U32.v s)) + SZ.v n <= SZ.v n * pow2 (top + 1)))
{
  let mut i = 0sz;
  let mut run = run0;
  while (let vi = !i; SZ.lt vi n)
  invariant exists* (vi: SZ.t) (vrun: U64.t) (v: Seq.seq U64.t).
    R.pts_to i vi ** R.pts_to run vrun ** A.pts_to offsets v ** A.pts_to sizes #ps vs **
    pure (SZ.v vi <= SZ.v n /\ Seq.length v == SZ.v n /\
          left (nats32 vs) v (U64.v vrun) (rest (nats32 vs) (SZ.v n) (U32.v s) (SZ.v vi)) == reveal target /\
          U64.v vrun + S.weight (nats32 vs) (rest (nats32 vs) (SZ.v n) (U32.v s) (SZ.v vi)) + SZ.v n <=
            SZ.v n * pow2 (top + 1))
  decreases (SZ.v n - SZ.v (!i))
  {
    let vi = !i;
    let vrun = !run;
    let size = A.(sizes.(vi));
    if (size = s) {
      with v. assert (A.pts_to offsets v);
      FStar.UInt.shift_left_value_lemma #64 1 (U32.v s);
      FStar.Math.Lemmas.pow2_lt_compat 64 (U32.v s);
      FStar.Math.Lemmas.small_mod (pow2 (U32.v s)) (pow2 64);
      let w = U64.shift_left 1uL s;
      place_bound (SZ.v n) top (U32.v s) (U64.v vrun)
        (S.weight (nats32 vs) (rest (nats32 vs) (SZ.v n) (U32.v s) (SZ.v vi + 1)));
      let x = U64.add vrun w;
      rest_place (nats32 vs) (SZ.v n) (U32.v s) (SZ.v vi) v vrun x;
      A.(offsets.(vi) <- vrun);
      run := x;
      i := SZ.add vi 1sz;
    } else {
      rest_skip (nats32 vs) (SZ.v n) (U32.v s) (SZ.v vi);
      i := SZ.add vi 1sz;
    }
  };
  rest_end (nats32 vs) (SZ.v n) (U32.v s);
  !run
}
#pop-options

let offsets_done (ss: Seq.seq nat) (vo: Seq.seq U64.t) (run: nat) (top: nat) (target: Seq.seq nat & nat)
  : Lemma (requires left ss vo run (S.enum_below ss (Seq.length ss) 0) == target /\
                    target == FStar.List.Tot.fold_left (S.place ss) (Seq.create (Seq.length ss) 0, 0)
                                (S.enum_below ss (Seq.length ss) (top + 1)) /\
                    (forall (i: nat). i < Seq.length ss ==> Seq.index ss i <= top))
          (ensures S.stack_offsets ss == (nats64 vo, LeanVm.Spec.Multilinear.log2_ceil run))
  = S.enum_is_order ss top

#push-options "--z3rlimit 80"
/// `stackOffsets`: blocks of `2^sizes[i]` laid end to end, largest first, ties by index; `offsets[i]` gets block
/// `i`'s offset, and the result is the log size of the total. Every size is at most `top`, and `n 2^(top + 1)`
/// fits in 64 bits.
fn stack_offsets_impl (sizes: A.array U32.t) (n: SZ.t) (top: U32.t) (offsets: A.array U64.t)
  (#ps: perm) (#vs: erased (Seq.seq U32.t)) (#vo: erased (Seq.seq U64.t))
requires A.pts_to sizes #ps vs ** A.pts_to offsets vo **
  pure (Seq.length vs == SZ.v n /\ Seq.length vo == SZ.v n /\ U32.v top < 64 /\
        SZ.v n * pow2 (U32.v top + 1) <= pow2 64 /\
        (forall (i: nat). i < SZ.v n ==> U32.v (Seq.index vs i) <= U32.v top))
returns log: U32.t
ensures A.pts_to sizes #ps vs ** (exists* vo'. A.pts_to offsets vo' **
  pure (Seq.length vo' == SZ.v n /\ S.stack_offsets (nats32 vs) == (nats64 vo', U32.v log)))
{
  let ss : erased (Seq.seq nat) = hide (nats32 vs);
  zero_offsets offsets n;
  with v0. assert (A.pts_to offsets v0);
  let target : erased (Seq.seq nat & nat) =
    hide (FStar.List.Tot.fold_left (S.place ss) (Seq.create (SZ.v n) 0, 0) (S.enum_below ss (SZ.v n) (U32.v top + 1)));
  S.weight_enum ss (SZ.v n) (U32.v top + 1);
  let mut k = U32.add top 1ul;
  let mut run = 0uL;
  while (let vk = !k; U32.gt vk 0ul)
  invariant exists* (vk: U32.t) (vrun: U64.t) (v: Seq.seq U64.t).
    R.pts_to k vk ** R.pts_to run vrun ** A.pts_to offsets v ** A.pts_to sizes #ps vs **
    pure (U32.v vk <= U32.v top + 1 /\ Seq.length v == SZ.v n /\
          left ss v (U64.v vrun) (S.enum_below ss (SZ.v n) (U32.v vk)) == reveal target /\
          U64.v vrun + S.weight ss (S.enum_below ss (SZ.v n) (U32.v vk)) + SZ.v n <= SZ.v n * pow2 (U32.v top + 1))
  decreases (U32.v (!k))
  {
    let vk = !k;
    let vrun = !run;
    let s = U32.sub vk 1ul;
    rest_start ss (SZ.v n) (U32.v vk);
    let r = place_size sizes n s offsets vrun #ps #vs #_ #(U32.v top) #target;
    run := r;
    k := s;
  };
  with v. assert (A.pts_to offsets v);
  let vrun = !run;
  offsets_done ss v (U64.v vrun) (U32.v top) target;
  LeanVm.Multilinear.log2_ceil_impl vrun
}
#pop-options

/// {2 Placements}
///
/// `placementsOf` over `n` columns' log sizes, each at most `max_kappa = 36` (a `KECCAK` height of 30 and
/// `qkeccakSlotBits`), `n <= 2^16`. The result is three arrays, as the Low* port has: whether the column is committed,
/// its window, its index; an uncommitted column (an output lane) gets zeros.

module L = FStar.List.Tot
module Sub = Hacl.Impl.Sub

inline_for_extraction
let max_kappa : U32.t = 36ul

/// Whether a column has a block of its own: below `KECCAK`, `KECCAK`'s `free` column (80), its read counts (131 on).
inline_for_extraction
let is_block (c: SZ.t) : b: bool { b == S.is_block (SZ.v c) } =
  S.keccak_slot_closed (SZ.v c);
  SZ.lt c 66sz || c = 80sz || SZ.gte c 131sz

/// `sizes[0, length (blocks_below c))` holds the sizes of the block columns below `c`.
let gathered (kn: Seq.seq nat) (vs: Seq.seq U32.t) (c: nat) : prop =
  L.length (S.blocks_below c) <= Seq.length vs /\
  (forall (j: nat). j < L.length (S.blocks_below c) ==>
     U32.v (Seq.index vs j) == S.size_of kn (L.index (S.blocks_below c) j))

let gathered_skip (kn: Seq.seq nat) (vs: Seq.seq U32.t) (c: nat)
  : Lemma (requires gathered kn vs c /\ not (S.is_block c)) (ensures gathered kn vs (c + 1))
  = S.blocks_below_snoc c; L.append_l_nil (S.blocks_below c)

let gathered_add (kn: Seq.seq nat) (vs: Seq.seq U32.t) (c: nat) (x: U32.t)
  : Lemma (requires gathered kn vs c /\ S.is_block c /\ L.length (S.blocks_below c) < Seq.length vs /\
                    U32.v x == S.size_of kn c)
          (ensures gathered kn (Seq.upd vs (L.length (S.blocks_below c)) x) (c + 1))
  = S.blocks_below_snoc c;
    L.append_length (S.blocks_below c) [c];
    let aux (j: nat) : Lemma (j < L.length (S.blocks_below (c + 1)) ==>
                              U32.v (Seq.index (Seq.upd vs (L.length (S.blocks_below c)) x) j) ==
                              S.size_of kn (L.index (S.blocks_below (c + 1)) j)) =
      if j < L.length (S.blocks_below (c + 1)) then S.index_append (S.blocks_below c) [c] j
    in
    FStar.Classical.forall_intro aux

let blocks_le (c: nat) : Lemma (L.length (S.blocks_below c) <= c) =
  let rec go (c: nat) : Lemma (ensures L.length (S.blocks_below c) <= c) (decreases c) =
    if c = 0 then ()
    else begin
      S.blocks_below_snoc (c - 1); go (c - 1);
      L.append_length (S.blocks_below (c - 1)) (if S.is_block (c - 1) then [c - 1] else [])
    end
  in go c

#push-options "--z3rlimit 60"
/// `sizes[0, cnt)` gets the block columns' sizes; returns `cnt`.
fn gather_sizes (kappas: A.array U32.t) (n: SZ.t) (sizes: A.array U32.t)
  (#pk: perm) (#vk: erased (Seq.seq U32.t)) (#vs: erased (Seq.seq U32.t))
requires A.pts_to kappas #pk vk ** A.pts_to sizes vs ** pure (Seq.length vk == SZ.v n /\ Seq.length vs == SZ.v n)
returns cnt: SZ.t
ensures A.pts_to kappas #pk vk ** (exists* vs'. A.pts_to sizes vs' **
  pure (Seq.length vs' == SZ.v n /\ SZ.v cnt == L.length (S.blocks_below (SZ.v n)) /\ gathered (nats32 vk) vs' (SZ.v n)))
{
  let mut c = 0sz;
  let mut cnt = 0sz;
  while (let vc = !c; SZ.lt vc n)
  invariant exists* (vc vcnt: SZ.t) (v: Seq.seq U32.t).
    R.pts_to c vc ** R.pts_to cnt vcnt ** A.pts_to sizes v ** A.pts_to kappas #pk vk **
    pure (SZ.v vc <= SZ.v n /\ Seq.length v == SZ.v n /\ SZ.v vcnt == L.length (S.blocks_below (SZ.v vc)) /\
          SZ.v vcnt <= SZ.v vc /\ gathered (nats32 vk) v (SZ.v vc))
  decreases (SZ.v n - SZ.v (!c))
  {
    let vc = !c;
    let vcnt = !cnt;
    with v. assert (A.pts_to sizes v);
    if (is_block vc) {
      let x = A.(kappas.(vc));
      gathered_add (nats32 vk) v (SZ.v vc) x;
      S.blocks_below_snoc (SZ.v vc);
      L.append_length (S.blocks_below (SZ.v vc)) [SZ.v vc];
      A.(sizes.(vcnt) <- x);
      cnt := SZ.add vcnt 1sz;
      c := SZ.add vc 1sz;
    } else {
      gathered_skip (nats32 vk) v (SZ.v vc);
      S.blocks_below_snoc (SZ.v vc);
      L.append_l_nil (S.blocks_below (SZ.v vc));
      c := SZ.add vc 1sz;
    }
  };
  !cnt
}
#pop-options

let sizes_done (kn: Seq.seq nat) (vs: Seq.seq U32.t) (cnt: nat)
  : Lemma (requires gathered kn vs (Seq.length kn) /\ cnt == L.length (S.blocks_below (Seq.length kn)))
          (ensures nats32 (Seq.slice vs 0 cnt) == S.block_sizes kn)
  = let aux (j: nat { j < cnt }) : Lemma (Seq.index (nats32 (Seq.slice vs 0 cnt)) j == Seq.index (S.block_sizes kn) j) =
      S.block_sizes_index kn j
    in
    FStar.Classical.forall_intro aux;
    if cnt > 0 then S.block_sizes_index kn 0
    else (S.length_map (S.block_cols kn) (S.size_of kn));
    assert (Seq.equal (nats32 (Seq.slice vs 0 cnt)) (S.block_sizes kn))

/// A column's placement in the three arrays.
let placement_ok (p: option S.placement) (b: bool) (v: U32.t) (i: U64.t) : prop =
  match p with
  | None -> b == false /\ U32.v v == 0 /\ U64.v i == 0
  | Some p -> b == true /\ U32.v v == p.S.variable_count /\ U64.v i == p.S.index

/// The stack's offsets: `offs[j]` is the `j`-th block column's.
let stacked (kn: Seq.seq nat) (vo: Seq.seq U64.t) (cnt: nat) : prop =
  cnt == L.length (S.block_cols kn) /\ cnt <= Seq.length vo /\
  Seq.length (fst (S.stack_offsets (S.block_sizes kn))) == cnt /\
  (forall (j: nat). j < cnt ==> U64.v (Seq.index vo j) == Seq.index (fst (S.stack_offsets (S.block_sizes kn))) j)

let block_offset (kn: Seq.seq nat) (vo: Seq.seq U64.t) (cnt: nat) (c: nat)
  : Lemma (requires stacked kn vo cnt /\ S.is_block c /\ c < Seq.length kn)
          (ensures L.length (S.blocks_below c) < cnt /\
                   S.offset_of kn c == U64.v (Seq.index vo (L.length (S.blocks_below c))))
  = S.idx_block c (Seq.length kn);
    S.idx_of_mem c (S.blocks_below (Seq.length kn))

let offsets_small (kn: Seq.seq nat) (cnt: nat) (j: nat)
  : Lemma (requires (forall (i: nat). i < Seq.length kn ==> Seq.index kn i <= 36) /\ cnt <= 65536 /\
                    cnt == L.length (S.block_cols kn) /\ j < cnt)
          (ensures Seq.length (fst (S.stack_offsets (S.block_sizes kn))) == cnt /\
                   Seq.index (fst (S.stack_offsets (S.block_sizes kn))) j < pow2 53)
  = S.block_sizes_index kn j;
    let bs = S.block_sizes kn in
    let aux (i: nat) : Lemma (i < Seq.length bs ==> Seq.index bs i <= 36) =
      if i < Seq.length bs then S.block_sizes_index kn i
    in
    FStar.Classical.forall_intro aux;
    S.stack_offsets_le bs 36 j;
    assert_norm (pow2 37 == 137438953472);
    assert_norm (pow2 53 == 9007199254740992)

/// A `q_keccak` slot's column: its slot.
inline_for_extraction
let slot_of (c: SZ.t { not (S.is_block (SZ.v c)) /\ SZ.v c < 106 })
  : r: U64.t { U64.v r < 64 /\ S.keccak_slot (SZ.v c) == Some (U64.v r) }
  = S.keccak_slot_closed (SZ.v c);
    if SZ.gte c 81sz then FStar.SizeT.sizet_to_uint64 (SZ.sub c 81sz)
    else FStar.SizeT.sizet_to_uint64 (SZ.add 50sz (SZ.sub c 66sz))

/// `q + slot 2^kappa`, which does not wrap.
inline_for_extraction
let slot_index (q slot: U64.t) (kappa: U32.t)
  : Pure U64.t (requires U64.v q < pow2 53 /\ U64.v slot < 64 /\ U32.v kappa <= 36)
               (ensures fun r -> U64.v r == U64.v q + U64.v slot * pow2 (U32.v kappa))
  = FStar.Math.Lemmas.pow2_le_compat 36 (U32.v kappa);
    FStar.Math.Lemmas.lemma_mult_le_right (pow2 (U32.v kappa)) (U64.v slot) 63;
    FStar.Math.Lemmas.lemma_mult_le_left 63 (pow2 (U32.v kappa)) (pow2 36);
    assert_norm (63 * pow2 36 + pow2 53 < pow2 64);
    FStar.UInt.shift_left_value_lemma #64 (U64.v slot) (U32.v kappa);
    FStar.Math.Lemmas.small_mod (U64.v slot * pow2 (U32.v kappa)) (pow2 64);
    U64.add q (U64.shift_left slot kappa)

inline_for_extraction
let below_106 (c: SZ.t) : b: bool { b == (SZ.v c < 106) } = SZ.lt c 106sz

let index_of (p: option S.placement) : nat = match p with None -> 0 | Some p -> p.S.index

#push-options "--z3rlimit 100 --fuel 1 --ifuel 1"
/// Column `c`'s index in the stack, `j` the number of block columns below it; zero for an output lane.
fn column_index (kappas: A.array U32.t) (n: SZ.t) (offsets: A.array U64.t) (cnt: SZ.t) (c j: SZ.t)
  (#pk: perm) (#vk: erased (Seq.seq U32.t)) (#po: perm) (#vo: erased (Seq.seq U64.t))
requires A.pts_to kappas #pk vk ** A.pts_to offsets #po vo **
  pure (Seq.length vk == SZ.v n /\ SZ.v n <= 65536 /\ SZ.v c < SZ.v n /\
        (forall (i: nat). i < SZ.v n ==> U32.v (Seq.index vk i) <= 36) /\
        stacked (nats32 vk) vo (SZ.v cnt) /\ SZ.v j == L.length (S.blocks_below (SZ.v c)))
returns r: U64.t
ensures A.pts_to kappas #pk vk ** A.pts_to offsets #po vo **
  pure (SZ.v c < Seq.length vk /\ U64.v r == index_of (S.column_placement (nats32 vk) (SZ.v c)))
{
  S.keccak_slot_closed (SZ.v c);
  if (is_block c) {
    block_offset (nats32 vk) vo (SZ.v cnt) (SZ.v c);
    A.(offsets.(j))
  } else if (below_106 c) {
    let kappa = A.(kappas.(c));
    let slot = slot_of c;
    S.keccak_slot_closed 4;
    S.blocks_low 4;
    blocks_le (SZ.v n);
    block_offset (nats32 vk) vo (SZ.v cnt) 4;
    offsets_small (nats32 vk) (SZ.v cnt) 4;
    let q = A.(offsets.(4sz));
    slot_index q slot kappa
  } else {
    0uL
  }
}
#pop-options

#push-options "--z3rlimit 60 --fuel 1 --ifuel 1"
/// Column `c`'s placement, `j` the number of block columns below it.
fn write_column (kappas: A.array U32.t) (n: SZ.t) (offsets: A.array U64.t) (cnt: SZ.t)
  (committed: A.array bool) (variables: A.array U32.t) (index: A.array U64.t) (c j: SZ.t)
  (#pk: perm) (#vk: erased (Seq.seq U32.t)) (#po: perm) (#vo: erased (Seq.seq U64.t))
  (#bc: erased (Seq.seq bool)) (#bv: erased (Seq.seq U32.t)) (#bi: erased (Seq.seq U64.t))
requires A.pts_to kappas #pk vk ** A.pts_to offsets #po vo **
  A.pts_to committed bc ** A.pts_to variables bv ** A.pts_to index bi **
  pure (Seq.length vk == SZ.v n /\ SZ.v n <= 65536 /\ SZ.v c < SZ.v n /\ Seq.length bc == SZ.v n /\
        Seq.length bv == SZ.v n /\ Seq.length bi == SZ.v n /\
        (forall (i: nat). i < SZ.v n ==> U32.v (Seq.index vk i) <= 36) /\
        stacked (nats32 vk) vo (SZ.v cnt) /\ SZ.v j == L.length (S.blocks_below (SZ.v c)))
ensures A.pts_to kappas #pk vk ** A.pts_to offsets #po vo **
  (exists* (bc': Seq.seq bool) (bv': Seq.seq U32.t) (bi': Seq.seq U64.t).
    A.pts_to committed bc' ** A.pts_to variables bv' ** A.pts_to index bi' **
    pure (SZ.v c < Seq.length vk /\ Seq.length bc' == Seq.length bc /\ Seq.length bv' == Seq.length bv /\
          Seq.length bi' == Seq.length bi /\ SZ.v c < Seq.length bc /\ SZ.v c < Seq.length bv /\ SZ.v c < Seq.length bi /\
          bc' == Seq.upd bc (SZ.v c) (Seq.index bc' (SZ.v c)) /\ bv' == Seq.upd bv (SZ.v c) (Seq.index bv' (SZ.v c)) /\
          bi' == Seq.upd bi (SZ.v c) (Seq.index bi' (SZ.v c)) /\
          placement_ok (S.column_placement (nats32 vk) (SZ.v c)) (Seq.index bc' (SZ.v c)) (Seq.index bv' (SZ.v c))
            (Seq.index bi' (SZ.v c))))
{
  S.keccak_slot_closed (SZ.v c);
  let x = column_index kappas n offsets cnt c j;
  let kappa = A.(kappas.(c));
  let some = (is_block c || below_106 c);
  let v : U32.t = (if some then kappa else 0ul);
  A.(committed.(c) <- some);
  A.(variables.(c) <- v);
  A.(index.(c) <- x);
  with bc'. assert (A.pts_to committed bc');
  with bv'. assert (A.pts_to variables bv');
  with bi'. assert (A.pts_to index bi');
  assert (pure (Seq.equal bc' (Seq.upd bc (SZ.v c) (Seq.index bc' (SZ.v c)))));
  assert (pure (Seq.equal bv' (Seq.upd bv (SZ.v c) (Seq.index bv' (SZ.v c)))));
  assert (pure (Seq.equal bi' (Seq.upd bi (SZ.v c) (Seq.index bi' (SZ.v c)))));
}
#pop-options

/// Columns below `c` hold their placements.
let placed (kn: Seq.seq nat) (bc: Seq.seq bool) (bv: Seq.seq U32.t) (bi: Seq.seq U64.t) (c: nat) : prop =
  c <= Seq.length kn /\ c <= Seq.length bc /\ c <= Seq.length bv /\ c <= Seq.length bi /\
  (forall (c': nat). c' < c ==>
     placement_ok (S.column_placement kn c') (Seq.index bc c') (Seq.index bv c') (Seq.index bi c'))

let placed_step (kn: Seq.seq nat) (bc bc': Seq.seq bool) (bv bv': Seq.seq U32.t) (bi bi': Seq.seq U64.t) (c: nat)
  : Lemma (requires placed kn bc bv bi c /\ c < Seq.length kn /\ c < Seq.length bc /\ c < Seq.length bv /\
                    c < Seq.length bi /\ Seq.length bc' == Seq.length bc /\ Seq.length bv' == Seq.length bv /\
                    Seq.length bi' == Seq.length bi /\
                    bc' == Seq.upd bc c (Seq.index bc' c) /\ bv' == Seq.upd bv c (Seq.index bv' c) /\
                    bi' == Seq.upd bi c (Seq.index bi' c) /\
                    placement_ok (S.column_placement kn c) (Seq.index bc' c) (Seq.index bv' c) (Seq.index bi' c))
          (ensures placed kn bc' bv' bi' (c + 1))
  = ()

let next_rank (c: nat) : Lemma (L.length (S.blocks_below (c + 1)) == L.length (S.blocks_below c) + (if S.is_block c then 1 else 0)) =
  S.blocks_below_snoc c;
  L.append_length (S.blocks_below c) (if S.is_block c then [c] else [])

#push-options "--z3rlimit 60"
/// Every column's placement, from the stacked offsets.
fn write_placements (kappas: A.array U32.t) (n: SZ.t) (offsets: A.array U64.t) (cnt: SZ.t)
  (committed: A.array bool) (variables: A.array U32.t) (index: A.array U64.t)
  (#pk: perm) (#vk: erased (Seq.seq U32.t)) (#po: perm) (#vo: erased (Seq.seq U64.t))
  (#vc0: erased (Seq.seq bool)) (#vv0: erased (Seq.seq U32.t)) (#vi0: erased (Seq.seq U64.t))
requires A.pts_to kappas #pk vk ** A.pts_to offsets #po vo **
  A.pts_to committed vc0 ** A.pts_to variables vv0 ** A.pts_to index vi0 **
  pure (Seq.length vk == SZ.v n /\ SZ.v n <= 65536 /\ Seq.length vc0 == SZ.v n /\ Seq.length vv0 == SZ.v n /\
        Seq.length vi0 == SZ.v n /\ (forall (i: nat). i < SZ.v n ==> U32.v (Seq.index vk i) <= 36) /\
        stacked (nats32 vk) vo (SZ.v cnt))
ensures A.pts_to kappas #pk vk ** A.pts_to offsets #po vo **
  (exists* vc vv vi. A.pts_to committed vc ** A.pts_to variables vv ** A.pts_to index vi **
    pure (Seq.length vk == SZ.v n /\ Seq.length vc == SZ.v n /\ Seq.length vv == SZ.v n /\ Seq.length vi == SZ.v n /\
          (forall (c: nat). c < SZ.v n ==>
            placement_ok (S.column_placement (nats32 vk) c) (Seq.index vc c) (Seq.index vv c) (Seq.index vi c))))
{
  let mut c = 0sz;
  let mut j = 0sz;
  while (let vc = !c; SZ.lt vc n)
  invariant exists* (vc vj: SZ.t) (bc: Seq.seq bool) (bv: Seq.seq U32.t) (bi: Seq.seq U64.t).
    R.pts_to c vc ** R.pts_to j vj ** A.pts_to kappas #pk vk ** A.pts_to offsets #po vo **
    A.pts_to committed bc ** A.pts_to variables bv ** A.pts_to index bi **
    pure (SZ.v vc <= SZ.v n /\ Seq.length vk == SZ.v n /\ SZ.v vj == L.length (S.blocks_below (SZ.v vc)) /\
          Seq.length bc == SZ.v n /\ Seq.length bv == SZ.v n /\ Seq.length bi == SZ.v n /\
          placed (nats32 vk) bc bv bi (SZ.v vc))
  decreases (SZ.v n - SZ.v (!c))
  {
    let vc = !c;
    let vj = !j;
    with bc bv bi. assert (A.pts_to committed bc ** A.pts_to variables bv ** A.pts_to index bi);
    write_column kappas n offsets cnt committed variables index vc vj;
    with bc' bv' bi'. assert (A.pts_to committed bc' ** A.pts_to variables bv' ** A.pts_to index bi');
    placed_step (nats32 vk) bc bc' bv bv' bi bi' (SZ.v vc);
    next_rank (SZ.v vc);
    blocks_le (SZ.v vc + 1);
    j := (if is_block vc then SZ.add vj 1sz else vj);
    c := SZ.add vc 1sz;
  };
}
#pop-options

let gathered_bound (vk: Seq.seq U32.t) (vs: Seq.seq U32.t) (cnt: nat)
  : Lemma (requires gathered (nats32 vk) vs (Seq.length vk) /\ cnt == L.length (S.blocks_below (Seq.length vk)) /\
                    (forall (i: nat). i < Seq.length vk ==> U32.v (Seq.index vk i) <= 36))
          (ensures cnt <= Seq.length vs /\
                   (forall (j: nat). j < cnt ==> U32.v (Seq.index (Seq.slice vs 0 cnt) j) <= 36))
  = ()

let stacked_intro (kn: Seq.seq nat) (vs: Seq.seq U32.t) (cnt: nat) (vo1 vo2: Seq.seq U64.t) (t: nat)
  : Lemma (requires cnt <= Seq.length vs /\ nats32 (Seq.slice vs 0 cnt) == S.block_sizes kn /\
                    S.stack_offsets (nats32 (Seq.slice vs 0 cnt)) == (nats64 vo1, t) /\ Seq.length vo1 == cnt /\
                    cnt <= Seq.length vo2 /\ cnt == L.length (S.block_cols kn) /\
                    (forall (k: nat). k < cnt ==> Seq.index vo2 k == Seq.index vo1 k))
          (ensures stacked kn vo2 cnt /\ snd (S.stack_offsets (S.block_sizes kn)) == t)
  = ()

let placements_init (kn: Seq.seq nat) (c: nat { c < Seq.length kn })
  : Lemma (Seq.length (fst (S.placements_of kn)) == Seq.length kn /\
           Seq.index (fst (S.placements_of kn)) c == S.column_placement kn c)
  = ()

let pow2_37_16 () : Lemma (65536 * pow2 37 <= pow2 64) = assert_norm (65536 * pow2 37 <= pow2 64)

#push-options "--z3rlimit 100"
/// `placementsOf`: each of the `n` columns' placement in `committed`, `variables`, `index`, and the stack's log size,
/// from their log sizes `kappas`, each at most 36, `n <= 2^16`. `sizes` and `offsets` are scratch of `n` entries.
fn placements_of_impl (kappas: A.array U32.t) (n: SZ.t) (sizes: A.array U32.t) (offsets: A.array U64.t)
  (committed: A.array bool) (variables: A.array U32.t) (index: A.array U64.t)
  (#pk: perm) (#vk: erased (Seq.seq U32.t)) (#vs: erased (Seq.seq U32.t)) (#vo: erased (Seq.seq U64.t))
  (#vc0: erased (Seq.seq bool)) (#vv0: erased (Seq.seq U32.t)) (#vi0: erased (Seq.seq U64.t))
requires A.pts_to kappas #pk vk ** A.pts_to sizes vs ** A.pts_to offsets vo **
  A.pts_to committed vc0 ** A.pts_to variables vv0 ** A.pts_to index vi0 **
  pure (Seq.length vk == SZ.v n /\ SZ.v n <= 65536 /\ Seq.length vs == SZ.v n /\ Seq.length vo == SZ.v n /\
        Seq.length vc0 == SZ.v n /\ Seq.length vv0 == SZ.v n /\ Seq.length vi0 == SZ.v n /\
        (forall (i: nat). i < SZ.v n ==> U32.v (Seq.index vk i) <= 36))
returns log: U32.t
ensures A.pts_to kappas #pk vk **
  (exists* vs' vo' vc vv vi. A.pts_to sizes vs' ** A.pts_to offsets vo' **
    A.pts_to committed vc ** A.pts_to variables vv ** A.pts_to index vi **
    pure (Seq.length vk == SZ.v n /\ Seq.length vc == SZ.v n /\ Seq.length vv == SZ.v n /\ Seq.length vi == SZ.v n /\
          Seq.length (fst (S.placements_of (nats32 vk))) == SZ.v n /\
          (forall (c: nat). c < SZ.v n ==>
            placement_ok (Seq.index (fst (S.placements_of (nats32 vk))) c) (Seq.index vc c) (Seq.index vv c)
              (Seq.index vi c)) /\
          U32.v log == snd (S.placements_of (nats32 vk))))
{
  let cnt = gather_sizes kappas n sizes;
  with vs1. assert (A.pts_to sizes vs1);
  A.pts_to_len sizes;
  A.pts_to_len offsets;
  blocks_le (SZ.v n);
  sizes_done (nats32 vk) vs1 (SZ.v cnt);
  gathered_bound vk vs1 (SZ.v cnt);
  pow2_37_16 ();
  let ss = Sub.sub sizes 0sz cnt;
  let so = Sub.sub offsets 0sz cnt;
  let t = stack_offsets_impl ss cnt max_kappa so;
  with vo1. assert (A.pts_to so vo1);
  Sub.unsub_id sizes 0 (SZ.v cnt) ss;
  Sub.unsub offsets 0 (SZ.v cnt) so;
  with vo2. assert (A.pts_to offsets vo2);
  stacked_intro (nats32 vk) vs1 (SZ.v cnt) vo1 vo2 (U32.v t);
  write_placements kappas n offsets cnt committed variables index;
  FStar.Classical.forall_intro (FStar.Classical.move_requires (placements_init (nats32 vk)));
  (if U32.lt t 16ul then 16ul else t)
}
#pop-options
