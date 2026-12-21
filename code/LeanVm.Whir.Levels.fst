module LeanVm.Whir.Levels

/// A level of `whirLevels` after its fold rounds, in two halves each: a non-final level up to its out-of-domain
/// value, then from there to the glued state it hands to the next level; the final level up to its query check, then
/// its sumcheck, which stops before the terminal check. Each half is proved to continue the spec program: the run of
/// the program it starts from is the run of the program it hands over to, or fails.

#lang-pulse

open Pulse.Lib.Pervasives
open LeanVm.Field
open LeanVm.Spec.Merkle
open LeanVm.Spec.Program
open LeanVm.Spec.Whir
open LeanVm.Whir.Config
open LeanVm.Whir.World
open LeanVm.Whir.Glue
open LeanVm.Whir.Rounds
open LeanVm.Whir.Sums

module A = Pulse.Lib.Array
module SZ = FStar.SizeT
module Seq = FStar.Seq
module U32 = FStar.UInt32
module U64 = FStar.UInt64
module R = Pulse.Lib.Reference
module ML = LeanVm.Spec.Multilinear
module MK = LeanVm.Merkle
module K = LeanVm.Whir.Kernels
module Sub = Hacl.Impl.Sub
module MI = LeanVm.Multilinear

/// Running `p` from `st` is running `q` from the state `o` holds, or `p` fails.
let continues (#a: Type) (p: prog a) (st: pstate) (ok: bool) (q: prog a) (o: option pstate) : prop =
  (not ok ==> run p st == None) /\ (ok ==> Some? o /\ run p st == run q (Some?.v o))

/// `s` with a new claim and glued claims.
let glued_state (s: whir_state) (c: e) (g: Seq.seq glued_claim) : whir_state = { s with claim = c; glued = g }

/// `2^m` for `m <= 5`.
let pow2_sz (m: SZ.t { SZ.v m <= 5 }) : r: SZ.t { SZ.v r == pow2 (SZ.v m) } =
  assert_norm (pow2 0 == 1 /\ pow2 1 == 2 /\ pow2 2 == 4 /\ pow2 3 == 8 /\ pow2 4 == 16 /\ pow2 5 == 32);
  if m = 0sz then 1sz else if m = 1sz then 2sz else if m = 2sz then 4sz else if m = 3sz then 8sz
  else if m = 4sz then 16sz else 32sz

/// A small `size_t` as a `u64`.
let sz_u64 (x: SZ.t { SZ.v x < pow2 32 }) : r: U64.t { U64.v r == SZ.v x } =
  FStar.Math.Lemmas.pow2_lt_compat 64 32;
  FStar.Math.Lemmas.small_mod (SZ.v x) (pow2 64);
  SZ.sizet_to_uint64 x

/// {2 Queries}

let rec open_all_len (root: digest) (h w: nat) (ps: Seq.seq nat) (os: Seq.seq opening)
  : Lemma (ensures (match open_all root h w ps os with
                    | Some (rows, _) -> Seq.length rows == Seq.length ps
                    | None -> True))
          (decreases Seq.length ps)
  = if Seq.length ps = 0 || Seq.length os = 0 then ()
    else open_all_len root h w (Seq.tail ps) (Seq.tail os)

/// A query returns one row per position.
let query_len (i: nat) (ps: Seq.seq nat) (s: pstate)
  : Lemma (requires Some? (run (query_openings i ps) s))
          (ensures Seq.length (value_of (query_openings i ps) s) == Seq.length ps)
  = let (root, h, w) = Seq.index s.roots i in
    open_all_len root h w ps (Seq.head s.openings)

#push-options "--z3rlimit 100"
/// `query_openings i (gq[qo, qo + nq))`; the rows are phase `p`'s, one per position. The positions are a window of
/// `gq`, lent with hacl-pulse's `sub` and `unsub_id`:
/// https://github.com/FStarLang/hacl-pulse/blob/635c0d27561e05ef0c242db692faef1c09a4c9ab/lib/Hacl.Impl.Sub.fst#L76-L139
fn query_slot (w: warr) (i: SZ.t) (gq: A.array U64.t) (qo nq: SZ.t)
              (#pd: erased pdata) (#o: erased (option pstate)) (#vgq: erased (Seq.seq U64.t))
requires world w pd o ** A.pts_to gq vgq **
         pure (Some? o /\ SZ.v qo + SZ.v nq <= Seq.length vgq)
returns r: qv
ensures exists* o'. world w pd o' ** A.pts_to gq vgq **
  pure (Some? o /\ pdata_ok w pd /\ SZ.v qo + SZ.v nq <= Seq.length vgq /\
        stepped (query_openings (SZ.v i) (MK.positions_nat (Seq.slice vgq (SZ.v qo) (SZ.v qo + SZ.v nq)))) (Some?.v o) r.qok o' /\
        (r.qok ==> nroots o' == nroots o /\ SZ.v r.qphase < SZ.v w.nph /\
                   value_of (query_openings (SZ.v i) (MK.positions_nat (Seq.slice vgq (SZ.v qo) (SZ.v qo + SZ.v nq))))
                            (Some?.v o) == rows_of pd (SZ.v w.nph) (SZ.v r.qphase) /\
                   Seq.length (rows_of pd (SZ.v w.nph) (SZ.v r.qphase)) == SZ.v nq))
{
  A.pts_to_len gq;
  let hi = SZ.add qo nq;
  let pos = Sub.sub gq qo hi;
  let r = w_query w i pos nq;
  Sub.unsub_id gq (SZ.v qo) (SZ.v hi) pos;
  let ps : erased (Seq.seq nat) = hide (MK.positions_nat (Seq.slice vgq (SZ.v qo) (SZ.v qo + SZ.v nq)));
  if (r.qok) {
    query_len (SZ.v i) ps (Some?.v o);
    r
  } else {
    r
  }
}
#pop-options

/// {2 A non-final level}

#push-options "--z3rlimit 200 --fuel 1 --ifuel 1"
/// The root of the next level's commitment, the high part, the out-of-domain grind, point and value: the point goes
/// to `oz[30 i, 30 i + mu)`, the high part to `hi[0, fold)`, the value is returned.
fn nf_head (w: warr) (log_n rate i: SZ.t) (hi oz: A.array e)
           (#pd: erased pdata) (#o: erased (option pstate)) (#s: erased whir_state)
           (#rounds: erased (Seq.seq fold_round)) (#next: erased (whir_state -> prog unit))
           (#vhi #voz: erased (Seq.seq e))
requires world w pd o ** A.pts_to hi vhi ** A.pts_to oz voz **
         pure (Some? o /\ admissible (SZ.v log_n) (SZ.v rate) /\ SZ.v i + 1 < n_levels (SZ.v log_n) /\
               nroots o < SZ.v w.mr /\ Seq.length vhi == 6 /\ Seq.length voz == 150)
returns r: rv
ensures exists* o' vhi' voz'. world w pd o' ** A.pts_to hi vhi' ** A.pts_to oz voz' **
  pure (Some? o /\ Seq.length vhi' == 6 /\ Seq.length voz' == 150 /\ Seq.length voz == 150 /\
        30 * SZ.v i + mu_of (SZ.v log_n) (SZ.v i) <= 150 /\ lfold (SZ.v i) <= 6 /\
        (forall (k: nat). k < 30 * SZ.v i ==> Seq.index voz' k == Seq.index voz k) /\
        (r.rok ==> nroots o' == nroots o + 1) /\
        continues (nonfinal_level (SZ.v i) (mu_of (SZ.v log_n) (SZ.v i)) (level_at (SZ.v log_n) (SZ.v rate) (SZ.v i))
                     (level_at (SZ.v log_n) (SZ.v rate) (SZ.v i + 1)) s rounds next) (Some?.v o) r.rok
                  (nonfinal_after_ood_value (SZ.v i) (mu_of (SZ.v log_n) (SZ.v i)) (level_at (SZ.v log_n) (SZ.v rate) (SZ.v i))
                     s rounds next (Seq.slice vhi' 0 (lfold (SZ.v i)))
                     (Seq.slice voz' (30 * SZ.v i) (30 * SZ.v i + mu_of (SZ.v log_n) (SZ.v i))) r.rval) o')
{
  let s0 : erased pstate = hide (Some?.v (reveal o));
  level_bounds (SZ.v log_n) (SZ.v rate) (SZ.v i);
  level_bounds (SZ.v log_n) (SZ.v rate) (SZ.v i + 1);
  assert_norm (pow2 4 == 16);
  assert_norm (pow2 32 == 4294967296);
  A.pts_to_len hi;
  A.pts_to_len oz;
  let ix : erased nat = hide (SZ.v i);
  let mu = SZ.sub log_n (SZ.add (SZ.mul 4sz i) 6sz);
  let lv : erased level = hide (level_at (SZ.v log_n) (SZ.v rate) (SZ.v i));
  let fd = (if i = 0sz then 6sz else 4sz);
  let hgt = sz_u64 (SZ.add (SZ.sub mu 4sz) (SZ.add rate (SZ.mul 3sz (SZ.add i 1sz))));
  run_bind (read_commitment (U64.v hgt) 32) (nonfinal_after_commit ix (SZ.v mu) lv s rounds next) s0;
  let ok1 = w_commit w hgt 32uL;
  if (not ok1) {
    Mkrv false zero
  } else {
    with o1. assert (world w pd o1);
    run_bind (read_scalars (SZ.v fd)) (nonfinal_after_high ix (SZ.v mu) lv s rounds next) (Some?.v o1);
    let ok2 = w_read w hi 0sz fd;
    if (not ok2) {
      Mkrv false zero
    } else {
      with o2 vhi2. assert (world w pd o2 ** A.pts_to hi vhi2);
      let high : erased (Seq.seq e) = hide (Seq.slice vhi2 0 (SZ.v fd));
      run_bind (grind_pow ood_grinding_bits) (nonfinal_after_ood_grind ix (SZ.v mu) lv s rounds next high) (Some?.v o2);
      let ok3 = w_grind w 15ul;
      if (not ok3) {
        Mkrv false zero
      } else {
        with o3. assert (world w pd o3);
        run_bind (sample_challenges (SZ.v mu)) (nonfinal_after_ood_point ix (SZ.v mu) lv s rounds next high) (Some?.v o3);
        samples_impl w oz (SZ.mul 30sz i) mu;
        with o4 voz4. assert (world w pd o4 ** A.pts_to oz voz4);
        let ood : erased (Seq.seq e) = hide (Seq.slice voz4 (30 * SZ.v i) (30 * SZ.v i + SZ.v mu));
        run_bind read_scalar (nonfinal_after_ood_value ix (SZ.v mu) lv s rounds next high ood) (Some?.v o4);
        let r5 = w_read1 w;
        r5
      }
    }
  }
}
#pop-options

/// The glued state after a non-final level.
let glue_eq (log_n rate i: nat) (s: whir_state) (lamv ov bat: e) (vlam vlam' voz: Seq.seq e)
            (vgq vgq': Seq.seq U64.t)
  : Lemma (requires log_n <= 30 /\ i < 5 /\ Seq.length vlam == 5 /\ Seq.length voz == 150 /\
                    Seq.length vgq == 1536 /\ Seq.length vgq' == 1536 /\
                    Seq.length s.alphas == fs_of i /\ s.glued == glued_of log_n rate vlam voz vgq i /\
                    vlam' == Seq.upd vlam i lamv /\
                    (forall (k: nat). k < 256 * i ==> Seq.index vgq' k == Seq.index vgq k))
          (ensures glue_level s lamv (mu_of log_n i) (ood_of voz log_n i) ov (queries_of vgq' log_n rate i)
                     (ML.powers lamv (lqueries log_n rate i)) bat ==
                   glued_state s (eadd (eadd s.claim (emul lamv ov)) (emul (emul lamv lamv) bat))
                     (glued_of log_n rate vlam' voz vgq' (i + 1)))
  = same_slots_intro log_n rate vlam voz vgq vlam' voz vgq' i;
    glued_frame log_n rate vlam voz vgq vlam' voz vgq' i;
    assert (gidx vlam' i == lamv)

#push-options "--z3rlimit 200 --fuel 1 --ifuel 1"
/// From the out-of-domain value to the next level: the query grind, the queries into `gq[256 i, 256 i + nq)`, `λ`
/// into `lam[i]`, the openings, the batched value; the new claim is returned.
fn nf_tail (w: warr) (log_n rate i: SZ.t) (claim ov: e) (lam: A.array e) (gq: A.array U64.t) (ra rb hi oz: A.array e) (t: kscr)
           (#pd: erased pdata) (#o: erased (option pstate)) (#s: erased whir_state)
           (#rounds: erased (Seq.seq fold_round)) (#next: erased (whir_state -> prog unit))
           (#vlam: erased (Seq.seq e)) (#vgq: erased (Seq.seq U64.t)) (#vra #vrb #vhi #voz: erased (Seq.seq e))
requires world w pd o ** A.pts_to lam vlam ** A.pts_to gq vgq ** A.pts_to ra vra ** A.pts_to rb vrb **
         A.pts_to hi vhi ** A.pts_to oz voz ** kscratch t **
         pure (Some? o /\ admissible (SZ.v log_n) (SZ.v rate) /\ SZ.v i + 1 < n_levels (SZ.v log_n) /\
               Seq.length vlam == 5 /\ Seq.length vgq == 1536 /\ Seq.length vra == 6 /\ Seq.length vrb == 6 /\
               Seq.length vhi == 6 /\ Seq.length voz == 150 /\
               s.claim == claim /\ Seq.length s.alphas == fs_of (SZ.v i) /\
               s.glued == glued_of (SZ.v log_n) (SZ.v rate) vlam voz vgq (SZ.v i) /\
               K.rounds_rep vra vrb (lfold (SZ.v i)) rounds)
returns r: rv
ensures exists* o' vlam' vgq'. world w pd o' ** A.pts_to lam vlam' ** A.pts_to gq vgq' ** A.pts_to ra vra **
        A.pts_to rb vrb ** A.pts_to hi vhi ** A.pts_to oz voz ** kscratch t **
  pure (Some? o /\ Seq.length vlam' == 5 /\ Seq.length vgq' == 1536 /\ lfold (SZ.v i) <= 6 /\
        Seq.length vlam == 5 /\ Seq.length vgq == 1536 /\ Seq.length vhi == 6 /\ SZ.v i < 5 /\
        (forall (k: nat). k < SZ.v i ==> Seq.index vlam' k == Seq.index vlam k) /\
        (forall (k: nat). k < 256 * SZ.v i ==> Seq.index vgq' k == Seq.index vgq k) /\
        (r.rok ==> nroots o' == nroots o) /\
        continues (nonfinal_after_ood_value (SZ.v i) (mu_of (SZ.v log_n) (SZ.v i)) (level_at (SZ.v log_n) (SZ.v rate) (SZ.v i))
                     s rounds next (Seq.slice vhi 0 (lfold (SZ.v i))) (ood_of voz (SZ.v log_n) (SZ.v i)) ov)
                  (Some?.v o) r.rok
                  (reveal next (glued_state s r.rval (glued_of (SZ.v log_n) (SZ.v rate) vlam' voz vgq' (SZ.v i + 1)))) o')
{
  let s0 : erased pstate = hide (Some?.v (reveal o));
  level_bounds (SZ.v log_n) (SZ.v rate) (SZ.v i);
  A.pts_to_len lam;
  A.pts_to_len gq;
  let ix : erased nat = hide (SZ.v i);
  let mu = SZ.sub log_n (SZ.add (SZ.mul 4sz i) 6sz);
  let lv : erased level = hide (level_at (SZ.v log_n) (SZ.v rate) (SZ.v i));
  let fd = (if i = 0sz then 6sz else 4sz);
  let high : erased (Seq.seq e) = hide (Seq.slice vhi 0 (SZ.v fd));
  let ood : erased (Seq.seq e) = hide (ood_of voz (SZ.v log_n) (SZ.v i));
  let nq = qc_impl (SZ.sub rate 1sz) (SZ.sub log_n 16sz) i;
  let d = SZ.add mu (SZ.add rate (SZ.mul 3sz i));
  let qo = SZ.mul 256sz i;
  run_bind (grind_pow query_grinding_bits) (nonfinal_after_query_grind ix (SZ.v mu) lv s rounds next high ood ov) s0;
  let ok1 = w_grind w 17ul;
  if (not ok1) {
    Mkrv false zero
  } else {
    with o1. assert (world w pd o1);
    run_bind (sample_queries (SZ.v d) (SZ.v nq)) (nonfinal_after_queries ix (SZ.v mu) s rounds next high ood ov)
             (Some?.v o1);
    sample_queries_impl w d nq gq qo;
    with o2 vgq2. assert (world w pd o2 ** A.pts_to gq vgq2);
    let qs : erased (Seq.seq nat) = hide (MK.positions_nat (Seq.slice vgq2 (SZ.v qo) (SZ.v qo + SZ.v nq)));
    run_bind sample_challenge (nonfinal_after_lambda ix (SZ.v mu) s rounds next high ood ov qs) (Some?.v o2);
    let lamv = w_sample w;
    with o3. assert (world w pd o3);
    run_bind (query_openings (SZ.v i) qs) (nonfinal_after_words ix (SZ.v mu) s rounds next high ood ov qs lamv)
             (Some?.v o3);
    let q = query_slot w i gq qo nq;
    if (not q.qok) {
      Mkrv false zero
    } else {
      let bat = batched_impl w i mu lamv q.qphase gq qo nq hi fd ra rb fd t #_ #_ #_ #_ #_ #_ #_ #_ #_ #_ #rounds;
      A.(lam.(i) <- lamv);
      with vlam'. assert (A.pts_to lam vlam');
      glue_eq (SZ.v log_n) (SZ.v rate) (SZ.v i) s lamv ov bat vlam vlam' voz vgq vgq2;
      Mkrv true (eadd (eadd claim (emul lamv ov)) (emul (emul lamv lamv) bat))
    }
  }
}
#pop-options
