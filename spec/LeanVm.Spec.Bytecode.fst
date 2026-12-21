module LeanVm.Spec.Bytecode

/// The program's Fiat-Shamir IV, encoding check and value, transcribed from the Lean statement
/// (`formal/Statement/LeanVmVerifier.lean`, `versionTag`, `fiatShamirIvWith`, `computedBytecodeValue`; `Bytecode::new`,
/// `crates/verifier/src/bytecode.rs`). The Lean's lists are `Seq.seq` here.

open LeanVm.Spec.Merkle

module Seq = FStar.Seq
module U8 = FStar.UInt8
module U64 = FStar.UInt64

/// Byte `i` of `"leanvm-v1"` in UTF-8.
let tag_byte (i: nat { i < 9 }) : U8.t =
  match i with
  | 0 -> 0x6cuy | 1 -> 0x65uy | 2 -> 0x61uy | 3 -> 0x6euy | 4 -> 0x76uy
  | 5 -> 0x6duy | 6 -> 0x2duy | 7 -> 0x76uy | _ -> 0x31uy

/// `versionTag`: `"leanvm-v1"` as bytes.
let version_tag : Seq.lseq U8.t 9 = Seq.init 9 tag_byte

/// What the IV hashes: the tag, then the bytecode's words little-endian (`versionTag ++ bytecode.flatMap K.toBytes`).
let iv_preimage (bytecode: Seq.seq U64.t) : Seq.seq U8.t = Seq.append version_tag (words_bytes bytecode)

/// `fiatShamirIv`: Keccak-256 of the preimage.
let fiat_shamir_iv (bytecode: Seq.seq U64.t) : digest = hash (iv_preimage bytecode)

/// {2 Well-formedness} (`is_valid_encoding_of_a_leanisa_program`, `crates/verifier/src/bytecode.rs`)

/// The sixteen slots of one instruction, `slot s = bytecode[s n + pc]`.
type slots = (s: nat { s < 16 }) -> U64.t

/// `zero_from(7)` and `zero_from(9)`, the only two the Rust uses, written out.
let zero_from_9 (sl: slots) : bool =
  sl 9 = 0UL && sl 10 = 0UL && sl 11 = 0UL && sl 12 = 0UL && sl 13 = 0UL && sl 14 = 0UL && sl 15 = 0UL

let zero_from_7 (sl: slots) : bool = sl 7 = 0UL && sl 8 = 0UL && zero_from_9 sl

/// One instruction: slots 0 to 2 zero, slot 3 the one-hot opcode `1 << op` for `op <= OP_KECCAK = 5`; `DEREF`
/// (`1 << 3`) carries a store mode `(0, 0)`, `(1, 0)` or `(0, 1)` at slots 7 and 8 and zeros after; `KECCAK`
/// (`1 << 5`) carries two bits at slots 12 and 13 and output flags `(0, 0)`, `(1, 0)` or `(1, 1)` at 14 and 15;
/// every other opcode zeros from slot 7.
let instruction_ok (sl: slots) : bool =
  sl 0 = 0UL && sl 1 = 0UL && sl 2 = 0UL &&
  (let op = sl 3 in
   if op = 8UL then
     ((sl 7 = 0UL && sl 8 = 0UL) || (sl 7 = 1UL && sl 8 = 0UL) || (sl 7 = 0UL && sl 8 = 1UL)) && zero_from_9 sl
   else if op = 32UL then
     U64.v (sl 12) <= 1 && U64.v (sl 13) <= 1 &&
     ((sl 14 = 0UL && sl 15 = 0UL) || (sl 14 = 1UL && sl 15 = 0UL) || (sl 14 = 1UL && sl 15 = 1UL))
   else if op = 1UL || op = 2UL || op = 4UL || op = 16UL then zero_from_7 sl
   else false)

let slots_at (bytecode: Seq.seq U64.t) (n: nat) (pc: nat { pc < n /\ 16 * n == Seq.length bytecode }) : slots =
  fun s -> FStar.Math.Lemmas.lemma_mult_le_right n s 15; Seq.index bytecode (s * n + pc)

/// Every instruction below `k`.
let rec instructions_ok (bytecode: Seq.seq U64.t) (n: nat { 16 * n == Seq.length bytecode }) (k: nat { k <= n })
  : Tot bool (decreases k)
  = if k = 0 then true else instructions_ok bytecode n (k - 1) && instruction_ok (slots_at bytecode n (k - 1))

/// `n.is_power_of_two()`.
let rec is_pow2 (n: nat) : Tot bool (decreases n) = n = 1 || (n > 1 && n % 2 = 0 && is_pow2 (n / 2))

/// `Bytecode::new`'s check: `n = len >> 4` instructions, a power of two at most `2^30`, `len = 16 n`, each
/// instruction well formed.
let valid_encoding (bytecode: Seq.seq U64.t) : bool =
  let n = Seq.length bytecode / 16 in
  is_pow2 n && Seq.length bytecode = 16 * n && n <= pow2 30 && instructions_ok bytecode n n

/// {2 The bytecode's value} (`computedBytecodeValue`, `LeanVmVerifier.lean`)

open LeanVm.Field

module M = LeanVm.Spec.Multilinear

/// `ofK`: a base-field word as an extension element.
let of_k (a: U64.t) : e = { c0 = a; c1 = 0uL }

let word_e (words: Seq.seq U64.t) (i: nat { i < Seq.length words }) : e = of_k (Seq.index words i)

/// `words.map ofK`.
let words_e (words: Seq.seq U64.t) : Seq.seq e = Seq.init (Seq.length words) (word_e words)

/// `computedBytecodeValue words point value`: the check passes when the words' multilinear extension at `point` is
/// `value`.
let computed_bytecode_value (words: Seq.seq U64.t) (point: Seq.seq e) (value: e) : bool =
  M.multilinear_eval (words_e words) point = value

/// Folding the first coordinate, then the rest.
let rec fold_n_tail (mle point: Seq.seq e) (k: nat { 1 <= k /\ k <= Seq.length point })
  : Lemma (ensures M.fold_n mle point k == M.fold_n (M.fold_pairs (Seq.index point 0) mle) (Seq.tail point) (k - 1))
          (decreases k)
  = if k = 1 then () else fold_n_tail mle point (k - 1)

let multilinear_eval_tail (mle point: Seq.seq e)
  : Lemma (requires Seq.length point >= 1)
          (ensures M.multilinear_eval mle point ==
                   M.multilinear_eval (M.fold_pairs (Seq.index point 0) mle) (Seq.tail point))
  = fold_n_tail mle point (Seq.length point)
