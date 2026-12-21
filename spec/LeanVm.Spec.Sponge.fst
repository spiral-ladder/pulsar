module LeanVm.Spec.Sponge

/// The Fiat-Shamir duplex sponge, transcribed from the Lean statement (`formal/Statement/Field.lean`, "The duplex
/// sponge"; `crates/verifier/src/transcript.rs`, `Sponge`). The permutation is hacl-pulse's `Spec.SHA3.permute`, the
/// deployed Keccak-f[1600].
///
/// The rate is lanes 0..16 and the capacity lanes 16..25. Up to four absorbed scalars wait, each with a tag (1 for a
/// scalar the prover sent, 4 for a proof-of-work nonce). A permutation writes waiting scalar `i` over lanes
/// `4i..4i+4` (its two limbs, a zero lane, its tag), zeroes the rest of the rate and keeps the capacity. A challenge
/// is the first two lanes of a permutation of its own, except after a grind, whose permutation's challenge is kept
/// (`ground`) until it is squeezed.
///
/// The Lean statement's lists are sequences here.

open LeanVm.Field

module Seq = FStar.Seq
module U64 = FStar.UInt64
module S64 = Hacl.Secret.UInt64
module D = Hacl.Secret.Declassify
module SHA3 = Spec.SHA3

/// `DS_OBSERVE` and `DS_POW_NONCE`.
let ds_observe : U64.t = 1uL
let ds_pow_nonce : U64.t = 4uL

/// `RATE_SCALARS`.
let rate_scalars : nat = 4

type pending_t = p: Seq.seq (e & U64.t) { Seq.length p <= rate_scalars }

noeq type sponge = {
  state: SHA3.state;
  pending: pending_t;
  ground: option e;
}

/// Rate lane `i` of the waiting scalars: lane `4j + k` is scalar `j`'s first limb, second limb, zero, tag.
let pending_lane (p: pending_t) (i: nat { i < 4 * Seq.length p }) : U64.t =
  let (x, tag) = Seq.index p (i / 4) in
  match i % 4 with
  | 0 -> x.c0
  | 1 -> x.c1
  | 2 -> 0uL
  | _ -> tag

/// The input of a permutation: the waiting scalars' lanes, zeros up to lane 16, then the capacity.
let duplex_input (sp: sponge) : SHA3.state =
  Seq.init 25 (fun i ->
    if i < 4 * Seq.length sp.pending then S64.classify (pending_lane sp.pending i)
    else if i < 16 then S64.zero
    else Seq.index sp.state i)

let duplex (sp: sponge) : sponge =
  { state = SHA3.permute (duplex_input sp); pending = Seq.empty; ground = sp.ground }

/// The challenge in a state: its first two lanes.
let challenge_of (st: SHA3.state) : e =
  { c0 = D.u64 (Seq.index st 0); c1 = D.u64 (Seq.index st 1) }

/// Absorb a scalar with a tag; a full queue is permuted first.
let absorb (sp: sponge) (x: e) (tag: U64.t) : sponge =
  let sp = if Seq.length sp.pending = rate_scalars then duplex sp else sp in
  { sp with pending = Seq.snoc sp.pending (x, tag) }

/// Squeeze a challenge: the ground one if a grind drew it, otherwise a permutation's first two lanes.
let squeeze (sp: sponge) : e & sponge =
  match sp.ground with
  | Some c -> (c, { sp with ground = None })
  | None -> let sp = duplex sp in (challenge_of sp.state, sp)

/// Absorb a nonce and permute: the challenge is kept for `squeeze`, the third lane is the proof of work.
let absorb_nonce (sp: sponge) (nonce: e) : U64.t & sponge =
  let sp = absorb sp nonce ds_pow_nonce in
  let sp = duplex sp in
  (D.u64 (Seq.index sp.state 2), { sp with ground = Some (challenge_of sp.state) })

/// The sponge a transcript starts from: one permutation of the IV's four words and the public input's four words.
let seed_input (iv public_input: Seq.lseq U64.t 4) : SHA3.state =
  Seq.init 25 (fun i ->
    if i < 4 then S64.classify (Seq.index iv i)
    else if i < 8 then S64.classify (Seq.index public_input (i - 4))
    else S64.zero)

let initial (iv public_input: Seq.lseq U64.t 4) : sponge =
  { state = SHA3.permute (seed_input iv public_input); pending = Seq.empty; ground = None }
