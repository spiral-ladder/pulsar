module LeanVm.Keccak

/// Keccak-f[1600] and Ethereum's Keccak-256. Ported from leanVM `crates/verifier/src/hash.rs` at c5ee9d239.

module B = LowStar.Buffer
module IB = LowStar.ImmutableBuffer
module HS = FStar.HyperStack
module ST = FStar.HyperStack.ST
module U8 = FStar.UInt8
module U32 = FStar.UInt32
module U64 = FStar.UInt64
module E = LowStar.Endianness

open FStar.HyperStack.ST
open LowStar.BufferOps
open FStar.UInt64
open FStar.Mul

unfold let rate = 136ul
unfold let rate_lanes = 17ul

inline_for_extraction noextract
let rc_list : list U64.t = [
  0x0000000000000001uL; 0x0000000000008082uL; 0x800000000000808AuL; 0x8000000080008000uL;
  0x000000000000808BuL; 0x0000000080000001uL; 0x8000000080008081uL; 0x8000000000008009uL;
  0x000000000000008AuL; 0x0000000000000088uL; 0x0000000080008009uL; 0x000000008000000AuL;
  0x000000008000808BuL; 0x800000000000008BuL; 0x8000000000008089uL; 0x8000000000008003uL;
  0x8000000000008002uL; 0x8000000000000080uL; 0x000000000000800AuL; 0x800000008000000AuL;
  0x8000000080008081uL; 0x8000000000008080uL; 0x0000000080000001uL; 0x8000000080008008uL
]

let keccak_rc : b:IB.libuffer U64.t 24 (Seq.seq_of_list rc_list){B.frameOf b == HS.root /\ B.recallable b} =
  assert_norm (List.Tot.length rc_list = 24);
  IB.igcmalloc_of_list HS.root rc_list

inline_for_extraction noextract
let rotl (x: U64.t) (n: U32.t{0 < U32.v n /\ U32.v n < 64}) : U64.t =
  (x <<^ n) |^ (x >>^ (U32.sub 64ul n))

type state = B.lbuffer U64.t 25

/// Chi on row `y` of the rho-pi output, and iota through `rc`, written to `s`.
#push-options "--z3rlimit 50"
inline_for_extraction noextract
let chi_row (s: state) (y: U32.t{U32.v y < 5}) (b0 b1 b2 b3 b4 rc: U64.t) : Stack unit
  (requires fun h -> B.live h s)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer s) h0 h1)
=
  let o = U32.mul 5ul y in
  let r0 = b0 ^^ (lognot b1 &^ b2) ^^ rc in
  let r1 = b1 ^^ (lognot b2 &^ b3) in
  let r2 = b2 ^^ (lognot b3 &^ b4) in
  let r3 = b3 ^^ (lognot b4 &^ b0) in
  let r4 = b4 ^^ (lognot b0 &^ b1) in
  s.(o) <- r0;
  s.(U32.add o 1ul) <- r1;
  s.(U32.add o 2ul) <- r2;
  s.(U32.add o 3ul) <- r3;
  s.(U32.add o 4ul) <- r4
#pop-options

type lanes = {
  l0: U64.t;
  l1: U64.t;
  l2: U64.t;
  l3: U64.t;
  l4: U64.t;
  l5: U64.t;
  l6: U64.t;
  l7: U64.t;
  l8: U64.t;
  l9: U64.t;
  l10: U64.t;
  l11: U64.t;
  l12: U64.t;
  l13: U64.t;
  l14: U64.t;
  l15: U64.t;
  l16: U64.t;
  l17: U64.t;
  l18: U64.t;
  l19: U64.t;
  l20: U64.t;
  l21: U64.t;
  l22: U64.t;
  l23: U64.t;
  l24: U64.t;
}

/// Theta, rho and pi.
inline_for_extraction noextract
let theta_rho_pi (a: lanes) : lanes =
  let c0 = a.l0 ^^ a.l5 ^^ a.l10 ^^ a.l15 ^^ a.l20 in
  let c1 = a.l1 ^^ a.l6 ^^ a.l11 ^^ a.l16 ^^ a.l21 in
  let c2 = a.l2 ^^ a.l7 ^^ a.l12 ^^ a.l17 ^^ a.l22 in
  let c3 = a.l3 ^^ a.l8 ^^ a.l13 ^^ a.l18 ^^ a.l23 in
  let c4 = a.l4 ^^ a.l9 ^^ a.l14 ^^ a.l19 ^^ a.l24 in
  let d0 = c4 ^^ rotl c1 1ul in
  let d1 = c0 ^^ rotl c2 1ul in
  let d2 = c1 ^^ rotl c3 1ul in
  let d3 = c2 ^^ rotl c4 1ul in
  let d4 = c3 ^^ rotl c0 1ul in
  let b0 = (a.l0 ^^ d0) in
  let b10 = rotl (a.l1 ^^ d1) 1ul in
  let b20 = rotl (a.l2 ^^ d2) 62ul in
  let b5 = rotl (a.l3 ^^ d3) 28ul in
  let b15 = rotl (a.l4 ^^ d4) 27ul in
  let b16 = rotl (a.l5 ^^ d0) 36ul in
  let b1 = rotl (a.l6 ^^ d1) 44ul in
  let b11 = rotl (a.l7 ^^ d2) 6ul in
  let b21 = rotl (a.l8 ^^ d3) 55ul in
  let b6 = rotl (a.l9 ^^ d4) 20ul in
  let b7 = rotl (a.l10 ^^ d0) 3ul in
  let b17 = rotl (a.l11 ^^ d1) 10ul in
  let b2 = rotl (a.l12 ^^ d2) 43ul in
  let b12 = rotl (a.l13 ^^ d3) 25ul in
  let b22 = rotl (a.l14 ^^ d4) 39ul in
  let b23 = rotl (a.l15 ^^ d0) 41ul in
  let b8 = rotl (a.l16 ^^ d1) 45ul in
  let b18 = rotl (a.l17 ^^ d2) 15ul in
  let b3 = rotl (a.l18 ^^ d3) 21ul in
  let b13 = rotl (a.l19 ^^ d4) 8ul in
  let b14 = rotl (a.l20 ^^ d0) 18ul in
  let b24 = rotl (a.l21 ^^ d1) 2ul in
  let b9 = rotl (a.l22 ^^ d2) 61ul in
  let b19 = rotl (a.l23 ^^ d3) 56ul in
  let b4 = rotl (a.l24 ^^ d4) 14ul in
  { l0 = b0; l1 = b1; l2 = b2; l3 = b3; l4 = b4; l5 = b5; l6 = b6; l7 = b7; l8 = b8; l9 = b9; l10 = b10; l11 = b11; l12 = b12; l13 = b13; l14 = b14; l15 = b15; l16 = b16; l17 = b17; l18 = b18; l19 = b19; l20 = b20; l21 = b21; l22 = b22; l23 = b23; l24 = b24 }

inline_for_extraction noextract
let round (s: state) (rc: U64.t) : Stack unit
  (requires fun h -> B.live h s)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer s) h0 h1)
=
  let a = {
    l0 = s.(0ul);
    l1 = s.(1ul);
    l2 = s.(2ul);
    l3 = s.(3ul);
    l4 = s.(4ul);
    l5 = s.(5ul);
    l6 = s.(6ul);
    l7 = s.(7ul);
    l8 = s.(8ul);
    l9 = s.(9ul);
    l10 = s.(10ul);
    l11 = s.(11ul);
    l12 = s.(12ul);
    l13 = s.(13ul);
    l14 = s.(14ul);
    l15 = s.(15ul);
    l16 = s.(16ul);
    l17 = s.(17ul);
    l18 = s.(18ul);
    l19 = s.(19ul);
    l20 = s.(20ul);
    l21 = s.(21ul);
    l22 = s.(22ul);
    l23 = s.(23ul);
    l24 = s.(24ul)
  } in
  let b = theta_rho_pi a in
  chi_row s 0ul b.l0 b.l1 b.l2 b.l3 b.l4 rc;
  chi_row s 1ul b.l5 b.l6 b.l7 b.l8 b.l9 0uL;
  chi_row s 2ul b.l10 b.l11 b.l12 b.l13 b.l14 0uL;
  chi_row s 3ul b.l15 b.l16 b.l17 b.l18 b.l19 0uL;
  chi_row s 4ul b.l20 b.l21 b.l22 b.l23 b.l24 0uL

let keccak_f (s: state) : Stack unit
  (requires fun h -> B.live h s)
  (ensures fun h0 _ h1 -> B.live h1 s /\ B.modifies (B.loc_buffer s) h0 h1)
=
  let h0 = ST.get () in
  let inv (h: HS.mem) (i: nat) = B.live h s /\ B.modifies (B.loc_buffer s) h0 h in
  C.Loops.for 0ul 24ul inv (fun i ->
    IB.recall keccak_rc;
    let rc = keccak_rc.(i) in
    round s rc)

/// XOR one 136-byte block into the first 17 lanes.
let absorb (s: state) (block: B.lbuffer U8.t 136) : Stack unit
  (requires fun h -> B.live h s /\ B.live h block /\ B.disjoint s block)
  (ensures fun h0 _ h1 -> B.live h1 s /\ B.modifies (B.loc_buffer s) h0 h1)
=
  let h0 = ST.get () in
  let inv (h: HS.mem) (i: nat) = B.live h s /\ B.live h block /\ B.modifies (B.loc_buffer s) h0 h in
  C.Loops.for 0ul rate_lanes inv (fun i ->
    let word = E.load64_le_i block (U32.mul i 8ul) in
    s.(i) <- s.(i) ^^ word)

let block_in_bounds (len j: nat) : Lemma
  (requires j < len / 136)
  (ensures j * 136 + 136 <= len)
=
  FStar.Math.Lemmas.lemma_div_mod len 136;
  FStar.Math.Lemmas.lemma_mult_le_right 136 (j + 1) (len / 136)

#push-options "--z3rlimit 30 --split_queries always"
/// Keccak-256 of `data`: 136-byte blocks, the last holding the remaining 0 to 135 bytes and the padding
/// `0x01 || 0^* || 0x80`.
let keccak256 (len: U32.t) (data: B.lbuffer U8.t (U32.v len)) (out: B.lbuffer U8.t 32) : Stack unit
  (requires fun h -> B.live h data /\ B.live h out /\ B.disjoint data out)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer out) h0 h1)
=
  let hi = ST.get () in
  push_frame ();
  let hf = ST.get () in
  let s = B.alloca 0uL 25ul in
  let blocks = U32.div len rate in
  let h_alloc = ST.get () in
  assert (B.modifies (B.loc_union (B.loc_all_regions_from false (HS.get_tip hf)) (B.loc_buffer out)) hf h_alloc /\ HS.get_tip h_alloc == HS.get_tip hf);
  let h0 = ST.get () in
  let inv (h: HS.mem) (i: nat) =
    B.live h s /\ B.live h data /\ B.live h out /\ B.modifies (B.loc_buffer s) h0 h /\
    HS.get_tip h == HS.get_tip h0 in
  C.Loops.for 0ul blocks inv (fun j ->
    block_in_bounds (U32.v len) (U32.v j);
    let block = B.sub data (U32.mul j rate) rate in
    absorb s block;
    keccak_f s);
  let h_loop = ST.get () in
  assert (B.modifies (B.loc_union (B.loc_all_regions_from false (HS.get_tip hf)) (B.loc_buffer out)) hf h_loop /\ HS.get_tip h_loop == HS.get_tip hf);
  FStar.Math.Lemmas.lemma_div_mod (U32.v len) 136;
  let start = U32.mul blocks rate in
  let tail = U32.sub len start in
  let last = B.alloca 0uy rate in
  let h_last = ST.get () in
  assert (B.modifies (B.loc_union (B.loc_all_regions_from false (HS.get_tip hf)) (B.loc_buffer out)) hf h_last /\ HS.get_tip h_last == HS.get_tip hf);
  B.blit data start last 0ul tail;
  let h_blit = ST.get () in
  assert (B.modifies (B.loc_union (B.loc_all_regions_from false (HS.get_tip hf)) (B.loc_buffer out)) hf h_blit /\ HS.get_tip h_blit == HS.get_tip hf);
  last.(tail) <- U8.logxor last.(tail) 0x01uy;
  last.(135ul) <- U8.logxor last.(135ul) 0x80uy;
  absorb s last;
  keccak_f s;
  let h_perm = ST.get () in
  assert (B.modifies (B.loc_union (B.loc_all_regions_from false (HS.get_tip hf)) (B.loc_buffer out)) hf h_perm /\ HS.get_tip h_perm == HS.get_tip hf);
  E.store64_le_i out 0ul s.(0ul);
  E.store64_le_i out 8ul s.(1ul);
  E.store64_le_i out 16ul s.(2ul);
  E.store64_le_i out 24ul s.(3ul);
  let he = ST.get () in
  assert (B.modifies (B.loc_union (B.loc_all_regions_from false (HS.get_tip hf)) (B.loc_buffer out)) hf he /\ HS.get_tip he == HS.get_tip hf);
  pop_frame ();
  let ho = ST.get () in
  B.modifies_fresh_frame_popped hi hf (B.loc_buffer out) he ho
#pop-options
