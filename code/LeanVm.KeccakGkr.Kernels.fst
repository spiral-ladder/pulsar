module LeanVm.KeccakGkr.Kernels

/// The field computations of a Keccak GKR layer over arrays, each proved equal to its spec function in
/// `LeanVm.Spec.KeccakGkr`: the projection, iota, the instance weights, the local check's dot product, the next
/// weights and the transpose of theta, rho and pi. Each loop computes the spec's fold in the spec's order, so no field
/// law is needed.

#lang-pulse

open Pulse.Lib.Pervasives
open LeanVm.Field
open LeanVm.Spec.Sumcheck
open LeanVm.Spec.RingSwitch
open LeanVm.Spec.Multilinear
open LeanVm.Spec.KeccakGkr
open LeanVm.KeccakGkr.Data

module A = Pulse.Lib.Array
module SZ = FStar.SizeT
module Seq = FStar.Seq
module U32 = FStar.UInt32
module U64 = FStar.UInt64
module R = Pulse.Lib.Reference
module L = FStar.List.Tot
module MI = LeanVm.Multilinear
module SC = LeanVm.Sumcheck

#set-options "--fuel 1 --ifuel 1"

/// {2 The projection}

#push-options "--z3rlimit 40"
/// `projection_weight mu c`: the sum of the `mu[i]` whose mask has bit `c`.
fn proj_weight (mu: A.array e) (c: SZ.t) (#pm: perm) (#vmu: erased (Seq.seq e))
requires A.pts_to mu #pm vmu ** pure (Seq.length vmu == 16 /\ SZ.v c < 47)
returns acc: e
ensures A.pts_to mu #pm vmu ** pure (acc == projection_weight vmu (SZ.v c))
{
  rmfe_values ();
  A.pts_to_len mu;
  let cc = SZ.sizet_to_uint32 c;
  let mut acc = zero;
  let mut i = 0sz;
  while (let vi = !i; SZ.lt vi 16sz)
  invariant exists* (vi: SZ.t) (vacc: e).
    R.pts_to i vi ** R.pts_to acc vacc ** A.pts_to mu #pm vmu **
    pure (SZ.v vi <= 16 /\ vacc == sum_select (SZ.v vi) (project_bit (SZ.v c)) (get_d vmu))
  decreases (16 - SZ.v (!i))
  {
    let vi = !i;
    let pj = project_at vi;
    let x = A.(mu.(vi));
    let vacc = !acc;
    sum_select_step (SZ.v vi) (project_bit (SZ.v c)) (get_d vmu);
    let b = test_bit_u64 pj cc;
    let nacc = (if b then eadd vacc x else vacc);
    acc := nacc;
    i := SZ.add vi 1sz;
  };
  !acc
}
#pop-options

#push-options "--z3rlimit 40"
/// `projected mu product`.
fn projected_impl (mu product: A.array e) (#pm #pp: perm) (#vmu #vprod: erased (Seq.seq e))
requires A.pts_to mu #pm vmu ** A.pts_to product #pp vprod ** pure (Seq.length vmu == 16 /\ Seq.length vprod == 47)
returns acc: e
ensures A.pts_to mu #pm vmu ** A.pts_to product #pp vprod ** pure (acc == projected vmu vprod)
{
  A.pts_to_len product;
  let mut acc = zero;
  let mut c = 0sz;
  while (let vc = !c; SZ.lt vc 47sz)
  invariant exists* (vc: SZ.t) (vacc: e).
    R.pts_to c vc ** R.pts_to acc vacc ** A.pts_to mu #pm vmu ** A.pts_to product #pp vprod **
    pure (SZ.v vc <= 47 /\ vacc == sum_range (SZ.v vc) (projected_term vmu vprod))
  decreases (47 - SZ.v (!c))
  {
    let vc = !c;
    let w = proj_weight mu vc;
    let x = A.(product.(vc));
    let vacc = !acc;
    sum_range_step (SZ.v vc) (projected_term vmu vprod);
    acc := eadd vacc (emul w x);
    c := SZ.add vc 1sz;
  };
  !acc
}
#pop-options

/// {2 Iota}

#push-options "--z3rlimit 40"
/// `sum_select 64 (test_bit cst) (get_d w)`: the weights of the set bits of a round constant.
fn rc_weight (w: A.array e) (cst: U64.t) (#pw: perm) (#vw: erased (Seq.seq e))
requires A.pts_to w #pw vw ** pure (Seq.length vw == 1600)
returns acc: e
ensures A.pts_to w #pw vw ** pure (acc == sum_select 64 (test_bit (U64.v cst)) (get_d vw))
{
  A.pts_to_len w;
  let mut acc = zero;
  let mut z = 0ul;
  while (let vz = !z; U32.lt vz 64ul)
  invariant exists* (vz: U32.t) (vacc: e).
    R.pts_to z vz ** R.pts_to acc vacc ** A.pts_to w #pw vw **
    pure (U32.v vz <= 64 /\ vacc == sum_select (U32.v vz) (test_bit (U64.v cst)) (get_d vw))
  decreases (64 - U32.v (!z))
  {
    let vz = !z;
    let x = A.(w.(SZ.uint32_to_sizet vz));
    let vacc = !acc;
    sum_select_step (U32.v vz) (test_bit (U64.v cst)) (get_d vw);
    let b = test_bit_u64 cst vz;
    let nacc = (if b then eadd vacc x else vacc);
    acc := nacc;
    z := U32.add vz 1ul;
  };
  !acc
}
#pop-options

#push-options "--z3rlimit 40"
/// `sum_range 2 (iota_term segs w step)`, the segments' weights given as `seg0`, `seg1`.
fn iota_impl (w: A.array e) (seg0 seg1: e) (step: SZ.t) (#pw: perm) (#vw: erased (Seq.seq e))
             (#segs: erased (Seq.seq e))
requires A.pts_to w #pw vw **
         pure (Seq.length vw == 1600 /\ SZ.v step < 12 /\ get_d segs 0 == seg0 /\ get_d segs 1 == seg1)
returns acc: e
ensures A.pts_to w #pw vw ** pure (acc == sum_range 2 (iota_term segs vw (SZ.v step)))
{
  sum_range_two (iota_term segs vw (SZ.v step));
  let c0 = rc_at (SZ.sub 11sz step);
  let c1 = rc_at (SZ.sub 23sz step);
  let a0 = rc_weight w c0;
  let a1 = rc_weight w c1;
  eadd (eadd zero (emul seg0 a0)) (emul seg1 a1)
}
#pop-options

/// {2 Sums}

/// `sum_e` of all sixteen.
fn sum16 (mu: A.array e) (#pm: perm) (#vmu: erased (Seq.seq e))
requires A.pts_to mu #pm vmu ** pure (Seq.length vmu == 16)
returns acc: e
ensures A.pts_to mu #pm vmu ** pure (acc == sum_e vmu)
{
  let r = SC.sum_range mu 0sz 16sz;
  assert (pure (Seq.equal (Seq.slice vmu 0 16) vmu));
  r
}

/// {2 The instance weights}

#push-options "--z3rlimit 40"
/// `embed_weight pw em`.
fn embed_one (pw: A.array e) (em: U64.t) (#pp: perm) (#vpw: erased (Seq.seq e))
requires A.pts_to pw #pp vpw ** pure (Seq.length vpw == 24)
returns acc: e
ensures A.pts_to pw #pp vpw ** pure (acc == embed_weight vpw (U64.v em))
{
  A.pts_to_len pw;
  let mut acc = zero;
  let mut b = 0ul;
  while (let vb = !b; U32.lt vb 24ul)
  invariant exists* (vb: U32.t) (vacc: e).
    R.pts_to b vb ** R.pts_to acc vacc ** A.pts_to pw #pp vpw **
    pure (U32.v vb <= 24 /\ vacc == sum_select (U32.v vb) (test_bit (U64.v em)) (get_d vpw))
  decreases (24 - U32.v (!b))
  {
    let vb = !b;
    let x = A.(pw.(SZ.uint32_to_sizet vb));
    let vacc = !acc;
    sum_select_step (U32.v vb) (test_bit (U64.v em)) (get_d vpw);
    let t = test_bit_u64 em vb;
    let nacc = (if t then eadd vacc x else vacc);
    acc := nacc;
    b := U32.add vb 1ul;
  };
  !acc
}
#pop-options

let instance_weights_all (s: e) (vm: Seq.seq e)
  : Lemma (requires Seq.length vm == 16 /\
                    (forall (k: nat). k < 16 ==> Seq.index vm k == embed_weight (powers s embed_bits) (nat_get rmfe_embed k)))
          (ensures vm == keccak_instance_weights s)
  = instance_weights_index s 0;
    let aux (k: nat { k < 16 }) : Lemma (Seq.index vm k == Seq.index (keccak_instance_weights s) k) =
      instance_weights_index s k in
    FStar.Classical.forall_intro aux;
    assert (Seq.equal vm (keccak_instance_weights s))

#push-options "--z3rlimit 60"
/// `keccak_instance_weights s` into `mu`; `pw` is scratch for the 24 powers of `s`.
fn instance_weights_impl (s: e) (pw mu: A.array e) (#vpw #vmu: erased (Seq.seq e))
requires A.pts_to pw vpw ** A.pts_to mu vmu ** pure (Seq.length vpw == 24 /\ Seq.length vmu == 16)
ensures exists* vpw' vmu'. A.pts_to pw vpw' ** A.pts_to mu vmu' **
  pure (Seq.length vpw' == 24 /\ vmu' == keccak_instance_weights s)
{
  A.pts_to_len mu;
  A.pts_to_len pw;
  MI.powers_impl s 24sz pw;
  with vpw1. assert (A.pts_to pw vpw1);
  A.pts_to_len pw;
  let mut i = 0sz;
  while (let vi = !i; SZ.lt vi 16sz)
  invariant exists* (vi: SZ.t) (vm: Seq.seq e).
    R.pts_to i vi ** A.pts_to pw vpw1 ** A.pts_to mu vm **
    pure (SZ.v vi <= 16 /\ Seq.length vm == 16 /\ vpw1 == powers s embed_bits /\ Seq.length vpw1 == 24 /\
          (forall (k: nat). k < SZ.v vi ==> Seq.index vm k == embed_weight vpw1 (nat_get rmfe_embed k)))
  decreases (16 - SZ.v (!i))
  {
    let vi = !i;
    let em = embed_at vi;
    let x = embed_one pw em;
    A.(mu.(vi) <- x);
    i := SZ.add vi 1sz;
  };
  with vm. assert (A.pts_to mu vm);
  with vi. assert (R.pts_to i vi);
  assert (pure (SZ.v vi == 16));
  instance_weights_all s vm;
  ()
}
#pop-options

/// {2 The local check}

let rec dot_n_prefix (l l' r: Seq.seq e) (n: nat)
  : Lemma (requires n <= Seq.length l /\ n <= Seq.length l' /\ n <= Seq.length r /\
                    (forall (i: nat). i < n ==> Seq.index l i == Seq.index l' i))
          (ensures dot_n l r n == dot_n l' r n) (decreases n)
  = if n = 0 then () else dot_n_prefix l l' r (n - 1)

/// `dot (take eq 1600) w`, `eq` of 2048 entries.
fn local_dot (eq w: A.array e) (#pe #pw: perm) (#veq #vw: erased (Seq.seq e))
requires A.pts_to eq #pe veq ** A.pts_to w #pw vw ** pure (Seq.length veq == 2048 /\ Seq.length vw == 1600)
returns r: e
ensures A.pts_to eq #pe veq ** A.pts_to w #pw vw ** pure (r == dot (take veq keccak_bits) vw)
{
  let r = MI.dot_impl eq w 1600sz;
  dot_n_prefix veq (take veq keccak_bits) vw 1600;
  r
}

/// {2 The next weights}

/// `keccak_along j k` for `j < 1600`, `k < 5`.
inline_for_extraction
let along (j: SZ.t { SZ.v j < 1600 }) (k: SZ.t { SZ.v k < 5 }) : r: SZ.t { SZ.v r == keccak_along (SZ.v j) (SZ.v k) /\ SZ.v r < 1600 } =
  let lane = SZ.div j 64sz in
  let z = SZ.rem j 64sz in
  SZ.add (SZ.mul 64sz (SZ.add (SZ.rem (SZ.add (SZ.rem lane 5sz) k) 5sz) (SZ.mul 5sz (SZ.div lane 5sz)))) z

#push-options "--z3rlimit 60"
/// `Seq.init 1600 (next_weight eq beta)` into `nw`.
fn next_weights_impl (eq: A.array e) (beta: e) (nw: A.array e) (#pe: perm) (#veq #vnw: erased (Seq.seq e))
requires A.pts_to eq #pe veq ** A.pts_to nw vnw ** pure (Seq.length veq == 2048 /\ Seq.length vnw == 1600)
ensures exists* vnw'. A.pts_to eq #pe veq ** A.pts_to nw vnw' **
  pure (vnw' == Seq.init keccak_bits (next_weight veq beta))
{
  A.pts_to_len eq;
  A.pts_to_len nw;
  let mut j = 0sz;
  while (let vj = !j; SZ.lt vj 1600sz)
  invariant exists* (vj: SZ.t) (vn: Seq.seq e).
    R.pts_to j vj ** A.pts_to eq #pe veq ** A.pts_to nw vn **
    pure (SZ.v vj <= 1600 /\ Seq.length vn == 1600 /\
          (forall (k: nat). k < SZ.v vj ==> Seq.index vn k == next_weight veq beta k))
  decreases (1600 - SZ.v (!j))
  {
    let vj = !j;
    let a4 = along vj 4sz;
    let a3 = along vj 3sz;
    let x0 = A.(eq.(vj));
    let x4 = A.(eq.(a4));
    let x3 = A.(eq.(a3));
    A.(nw.(vj) <- eadd x0 (emul beta (eadd x4 (emul beta x3))));
    j := SZ.add vj 1sz;
  };
  with vn. assert (A.pts_to nw vn);
  assert (pure (Seq.equal vn (Seq.init keccak_bits (next_weight veq beta))));
}
#pop-options

/// {2 The transpose}

/// `keccak_pi lane` for `lane < 25`.
inline_for_extraction
let pi_of (lane: SZ.t { SZ.v lane < 25 }) : r: SZ.t { SZ.v r == keccak_pi (SZ.v lane) /\ SZ.v r < 25 } =
  SZ.add (SZ.div lane 5sz) (SZ.mul 5sz (SZ.rem (SZ.add (SZ.mul 2sz (SZ.rem lane 5sz)) (SZ.mul 3sz (SZ.div lane 5sz))) 5sz))

/// Entry `q` of `transpose_g w`, opaque so that loop invariants carry no division.
[@@"opaque_to_smt"]
let gsrc (vw: Seq.seq e) (q: nat) : e = transpose_source vw (q / 64) (q % 64)

let gsrc_def (vw: Seq.seq e) (q: nat) : Lemma (gsrc vw q == transpose_source vw (q / 64) (q % 64)) =
  reveal_opaque (`%gsrc) (gsrc vw q)

let transpose_g_all (vw v: Seq.seq e)
  : Lemma (requires Seq.length v == 1600 /\ (forall (q: nat). q < 1600 ==> Seq.index v q == gsrc vw q))
          (ensures v == transpose_g vw)
  = transpose_g_index vw 0;
    let aux (q: nat { q < 1600 }) : Lemma (Seq.index v q == Seq.index (transpose_g vw) q) =
      gsrc_def vw q; transpose_g_index vw q in
    FStar.Classical.forall_intro aux;
    assert (Seq.equal v (transpose_g vw))

#push-options "--z3rlimit 60"
/// `transpose_g w` into `g`.
fn transpose_g_impl (w g: A.array e) (#pw: perm) (#vw #vg: erased (Seq.seq e))
requires A.pts_to w #pw vw ** A.pts_to g vg ** pure (Seq.length vw == 1600 /\ Seq.length vg == 1600)
ensures exists* vg'. A.pts_to w #pw vw ** A.pts_to g vg' ** pure (vg' == transpose_g vw)
{
  A.pts_to_len w;
  A.pts_to_len g;
  let mut p = 0sz;
  while (let vp = !p; SZ.lt vp 1600sz)
  invariant exists* (vp: SZ.t) (v: Seq.seq e).
    R.pts_to p vp ** A.pts_to w #pw vw ** A.pts_to g v **
    pure (SZ.v vp <= 1600 /\ Seq.length v == 1600 /\
          (forall (q: nat). q < SZ.v vp ==> Seq.index v q == gsrc vw q))
  decreases (1600 - SZ.v (!p))
  {
    let vp = !p;
    let lane = SZ.div vp 64sz;
    let z = SZ.rem vp 64sz;
    let r = rho_at lane;
    let rz = SZ.uint64_to_sizet r;
    assert (pure (SZ.v rz == nat_get keccak_rho (SZ.v lane)));
    let src = SZ.add (SZ.mul 64sz (pi_of lane)) (SZ.rem (SZ.add z rz) 64sz);
    let x = A.(w.(src));
    gsrc_def vw (SZ.v vp);
    A.(g.(vp) <- x);
    p := SZ.add vp 1sz;
  };
  with v. assert (A.pts_to g v);
  with vp. assert (R.pts_to p vp);
  assert (pure (SZ.v vp == 1600));
  transpose_g_all vw v;
  ()
}
#pop-options

/// Column `i = 64 x + z` sums `g` at `i + 320 y`.
let column_index (i y: nat)
  : Lemma (requires i < 320 /\ y < 5) (ensures 64 * (i / 64 + 5 * y) + i % 64 == i + 320 * y /\ i + 320 * y < 1600)
  = FStar.Math.Lemmas.euclidean_division_definition i 64

#push-options "--z3rlimit 60"
/// `Seq.init 320 (column_sum g)` into `cols`.
fn columns_impl (g cols: A.array e) (#pg: perm) (#vg #vc: erased (Seq.seq e))
requires A.pts_to g #pg vg ** A.pts_to cols vc ** pure (Seq.length vg == 1600 /\ Seq.length vc == 320)
ensures exists* vc'. A.pts_to g #pg vg ** A.pts_to cols vc' ** pure (vc' == Seq.init 320 (column_sum vg))
{
  A.pts_to_len g;
  A.pts_to_len cols;
  let mut i = 0sz;
  while (let vi = !i; SZ.lt vi 320sz)
  invariant exists* (vi: SZ.t) (v: Seq.seq e).
    R.pts_to i vi ** A.pts_to g #pg vg ** A.pts_to cols v **
    pure (SZ.v vi <= 320 /\ Seq.length v == 320 /\
          (forall (k: nat). k < SZ.v vi ==> Seq.index v k == column_sum vg k))
  decreases (320 - SZ.v (!i))
  {
    let vi = !i;
    column_index (SZ.v vi) 0; column_index (SZ.v vi) 1; column_index (SZ.v vi) 2;
    column_index (SZ.v vi) 3; column_index (SZ.v vi) 4;
    sum_range_five (column_term vg (SZ.v vi / 64) (SZ.v vi % 64));
    let g0 = A.(g.(vi));
    let g1 = A.(g.(SZ.add vi 320sz));
    let g2 = A.(g.(SZ.add vi 640sz));
    let g3 = A.(g.(SZ.add vi 960sz));
    let g4 = A.(g.(SZ.add vi 1280sz));
    A.(cols.(vi) <- eadd (eadd (eadd (eadd (eadd zero g0) g1) g2) g3) g4);
    i := SZ.add vi 1sz;
  };
  with v. assert (A.pts_to cols v);
  assert (pure (Seq.equal v (Seq.init 320 (column_sum vg))));
}
#pop-options

/// The two columns position `i` takes, and its own position.
let out_index (i: nat)
  : Lemma (requires i < 1600)
          (ensures 64 * (i / 64) + i % 64 == i /\
                   64 * (((i / 64) % 5 + 1) % 5) + i % 64 < 320 /\
                   64 * (((i / 64) % 5 + 4) % 5) + (i % 64 + 1) % 64 < 320)
  = FStar.Math.Lemmas.euclidean_division_definition i 64

#push-options "--z3rlimit 60"
/// `Seq.init 1600 (transpose_out g cols)` into `out`.
fn transpose_out_impl (g cols out: A.array e) (#pg #pc: perm) (#vg #vc #vo: erased (Seq.seq e))
requires A.pts_to g #pg vg ** A.pts_to cols #pc vc ** A.pts_to out vo **
         pure (Seq.length vg == 1600 /\ Seq.length vc == 320 /\ Seq.length vo == 1600)
ensures exists* vo'. A.pts_to g #pg vg ** A.pts_to cols #pc vc ** A.pts_to out vo' **
  pure (vo' == Seq.init 1600 (transpose_out vg vc))
{
  A.pts_to_len g;
  A.pts_to_len cols;
  A.pts_to_len out;
  let mut i = 0sz;
  while (let vi = !i; SZ.lt vi 1600sz)
  invariant exists* (vi: SZ.t) (v: Seq.seq e).
    R.pts_to i vi ** A.pts_to g #pg vg ** A.pts_to cols #pc vc ** A.pts_to out v **
    pure (SZ.v vi <= 1600 /\ Seq.length v == 1600 /\
          (forall (k: nat). k < SZ.v vi ==> Seq.index v k == transpose_out vg vc k))
  decreases (1600 - SZ.v (!i))
  {
    let vi = !i;
    out_index (SZ.v vi);
    let lane = SZ.div vi 64sz;
    let z = SZ.rem vi 64sz;
    let x = SZ.rem lane 5sz;
    let gi = A.(g.(vi));
    let a = A.(cols.(SZ.add (SZ.mul 64sz (SZ.rem (SZ.add x 1sz) 5sz)) z));
    let b = A.(cols.(SZ.add (SZ.mul 64sz (SZ.rem (SZ.add x 4sz) 5sz)) (SZ.rem (SZ.add z 1sz) 64sz)));
    A.(out.(vi) <- eadd (eadd gi a) b);
    i := SZ.add vi 1sz;
  };
  with v. assert (A.pts_to out v);
  assert (pure (Seq.equal v (Seq.init 1600 (transpose_out vg vc))));
}
#pop-options

/// `keccak_linear_transpose w` from its parts.
let transpose_parts (w g cols: Seq.seq e)
  : Lemma (requires g == transpose_g w /\ cols == Seq.init 320 (column_sum g))
          (ensures Seq.init 1600 (transpose_out g cols) == keccak_linear_transpose w)
  = ()

/// `keccak_linear_transpose w` into `out`; `g` and `cols` are scratch.
fn transpose_impl (w g cols out: A.array e) (#pw: perm) (#vw #vg #vc #vo: erased (Seq.seq e))
requires A.pts_to w #pw vw ** A.pts_to g vg ** A.pts_to cols vc ** A.pts_to out vo **
         pure (Seq.length vw == 1600 /\ Seq.length vg == 1600 /\ Seq.length vc == 320 /\ Seq.length vo == 1600)
ensures exists* vg' vc' vo'. A.pts_to w #pw vw ** A.pts_to g vg' ** A.pts_to cols vc' ** A.pts_to out vo' **
  pure (Seq.length vg' == 1600 /\ Seq.length vc' == 320 /\ vo' == keccak_linear_transpose vw)
{
  transpose_g_impl w g;
  with vg1. assert (A.pts_to g vg1);
  transpose_g_index vw 0;
  columns_impl g cols;
  with vc1. assert (A.pts_to cols vc1);
  transpose_out_impl g cols out;
  transpose_parts vw vg1 vc1;
  ()
}

/// {2 The first claim's weights}

/// `e_of_nat (pow2 z)`, `z < 64`.
inline_for_extraction
let monomial (z: SZ.t { SZ.v z < 64 }) : r: e { r == e_of_nat (pow2 (SZ.v z)) } =
  let k = SZ.sizet_to_uint32 z in
  FStar.UInt.shift_left_value_lemma #64 1 (U32.v k);
  FStar.Math.Lemmas.pow2_lt_compat 64 (U32.v k);
  FStar.Math.Lemmas.small_mod (pow2 (U32.v k)) (pow2 64);
  let c0 = U64.shift_left 1uL k in
  assert (U64.v c0 == pow2 (SZ.v z) % pow2 64);
  { c0 = c0; c1 = 0uL }

#push-options "--z3rlimit 60"
/// `Seq.init 1600 (first_weight lanes)` into `w`, `lanes` of 32 entries.
fn first_weights_impl (lanes w: A.array e) (#pl: perm) (#vl #vw: erased (Seq.seq e))
requires A.pts_to lanes #pl vl ** A.pts_to w vw ** pure (Seq.length vl == 32 /\ Seq.length vw == 1600)
ensures exists* vw'. A.pts_to lanes #pl vl ** A.pts_to w vw' ** pure (vw' == Seq.init keccak_bits (first_weight vl))
{
  A.pts_to_len lanes;
  A.pts_to_len w;
  let mut j = 0sz;
  while (let vj = !j; SZ.lt vj 1600sz)
  invariant exists* (vj: SZ.t) (v: Seq.seq e).
    R.pts_to j vj ** A.pts_to lanes #pl vl ** A.pts_to w v **
    pure (SZ.v vj <= 1600 /\ Seq.length v == 1600 /\
          (forall (k: nat). k < SZ.v vj ==> Seq.index v k == first_weight vl k))
  decreases (1600 - SZ.v (!j))
  {
    let vj = !j;
    let lane = A.(lanes.(SZ.div vj 64sz));
    let m = monomial (SZ.rem vj 64sz);
    A.(w.(vj) <- emul lane m);
    j := SZ.add vj 1sz;
  };
  with v. assert (A.pts_to w v);
  assert (pure (Seq.equal v (Seq.init keccak_bits (first_weight vl))));
}
#pop-options
