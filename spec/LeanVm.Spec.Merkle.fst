module LeanVm.Spec.Merkle

/// Merkle openings, transcribed from the Lean statement (`formal/Statement/LeanVmVerifier.lean`, `climb`, `openOne`,
/// `openAll`, `openPhase`; `crates/verifier/src/merkle.rs`).
///
/// A digest is its 32 bytes, the little-endian bytes of the Lean statement's four words. Keccak-256 is hacl-pulse's
/// sponge at rate 136 and suffix 0x01 (`LeanVm.Keccak.keccak256_spec`); the Lean statement defines it separately
/// (`keccak256With`), and the two agree by inspection: the same padding bytes 0x01 and 0x80, the same rate, the first
/// four lanes as the digest.

open LeanVm.Field

module Seq = FStar.Seq
module U8 = FStar.UInt8
module U64 = FStar.UInt64
module S8 = Hacl.Secret.UInt8
module D = Hacl.Secret.Declassify

type digest = Seq.lseq U8.t 32

/// Byte `k` of a word, little-endian. Opaque to SMT: only `LeanVm.Merkle.byte_of` needs its definition.
[@@"opaque_to_smt"]
let word_byte (w: U64.t) (k: nat { k < 8 }) : U8.t = U8.uint_to_t ((U64.v w / pow2 (8 * k)) % 256)

/// The little-endian bytes of words, in order (the Lean statement's `flatMap wordBytes`).
let words_bytes (ws: Seq.seq U64.t) : Seq.seq U8.t =
  Seq.init (8 * Seq.length ws) (fun i -> word_byte (Seq.index ws (i / 8)) (i % 8))

/// Keccak-256 of a byte string, on public bytes.
let hash (data: Seq.seq U8.t) : digest =
  D.u8_seq (LeanVm.Keccak.keccak256_spec (S8.classify_seq data))

/// The root two transcript scalars encode: their four limbs as a digest's words (`Digest::from_halves`).
let digest_of_halves (x0 x1: e) : digest =
  let ws = Seq.seq_of_list [x0.c0; x0.c1; x1.c0; x1.c1] in
  assert_norm (Seq.length ws == 4);
  words_bytes ws

/// One opening: the position it opens, the leaf's words, the siblings from the leaf up.
noeq type opening = {
  leaf_index: nat;
  leaf: Seq.seq U64.t;
  path: Seq.seq digest;
}

/// Climb a path from `node` at position `q`: the low bit says whether `node` is the left child.
let rec climb (node: digest) (q: nat) (path: Seq.seq digest) : Tot digest (decreases Seq.length path) =
  if Seq.length path = 0 then node
  else
    let s = Seq.head path in
    let parent = if q % 2 = 0 then hash (Seq.append node s) else hash (Seq.append s node) in
    climb parent (q / 2) (Seq.tail path)

/// One opening against a root of the given shape, at `position`.
let open_one (root: digest) (height width position: nat) (o: opening) : bool =
  Seq.length o.leaf = width && Seq.length o.path = height &&
  climb (hash (words_bytes o.leaf)) position o.path = root

/// Open every position in order, one opening each; the leaves and the openings left.
let rec open_all (root: digest) (height width: nat) (positions: Seq.seq nat) (os: Seq.seq opening)
  : Tot (option (Seq.seq (Seq.seq U64.t) & Seq.seq opening)) (decreases Seq.length positions)
  = if Seq.length positions = 0 then Some (Seq.empty, os)
    else if Seq.length os = 0 then None
    else if open_one root height width (Seq.head positions) (Seq.head os) then
      match open_all root height width (Seq.tail positions) (Seq.tail os) with
      | None -> None
      | Some (rows, rest) -> Some (Seq.cons (Seq.head os).leaf rows, rest)
    else None

let shaped (height width: nat) (phase: Seq.seq opening) : bool =
  FStar.Seq.Properties.for_all (fun o -> Seq.length o.leaf = width && Seq.length o.path = height) phase

let indices (phase: Seq.seq opening) : Seq.seq nat = Seq.init (Seq.length phase) (fun j -> (Seq.index phase j).leaf_index)

/// Open one phase: every leaf `width` words and every path `height` siblings, the positions the phase's, in order,
/// then every path climbing to the root. The leaves.
let open_phase (root: digest) (height width: nat) (positions: Seq.seq nat) (phase: Seq.seq opening)
  : option (Seq.seq (Seq.seq U64.t))
  = if shaped height width phase && indices phase = positions then
      match open_all root height width positions phase with
      | Some (rows, _) -> Some rows
      | None -> None
    else None

/// {2 Bytes of words, word by word}

let word_bytes8 (w: U64.t) : Seq.lseq U8.t 8 = Seq.init 8 (fun k -> word_byte w k)

let words_bytes_snoc (ws: Seq.seq U64.t) (w: U64.t)
  : Lemma (words_bytes (Seq.snoc ws w) == Seq.append (words_bytes ws) (word_bytes8 w))
  = let n = Seq.length ws in
    let aux (i: nat { i < 8 * n + 8 })
      : Lemma (Seq.index (words_bytes (Seq.snoc ws w)) i == Seq.index (Seq.append (words_bytes ws) (word_bytes8 w)) i) =
      FStar.Math.Lemmas.euclidean_division_definition i 8;
      FStar.Math.Lemmas.lemma_mod_lt i 8;
      if i < 8 * n then assert (i / 8 < n)
      else begin
        assert (i / 8 == n);
        assert (i % 8 == i - 8 * n)
      end
    in
    FStar.Classical.forall_intro aux;
    assert (Seq.equal (words_bytes (Seq.snoc ws w)) (Seq.append (words_bytes ws) (word_bytes8 w)))
