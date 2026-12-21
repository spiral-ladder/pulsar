module LeanVm.Spec.Wire

/// The proof's wire encoding, decoded: `Proof.fromBytes` and every definition it calls, transcribed from the Lean
/// statement (`lean_vm/LeanVM/Wire/Encoding.lean`; `crates/verifier/src/wire.rs`, `Proof::from_bytes`,
/// `read_phase`, `Reader`).
///
/// Lists are `Seq.seq`, natural numbers `nat`, `K` words `U64.t`. A digest is its 32 bytes (`LeanVm.Spec.Merkle`), so
/// the Lean's `readDigest` (four little-endian lanes) and `digestBytes` (their bytes) cancel. Keccak-256 is
/// `LeanVm.Spec.Merkle.hash`; the Lean's monad `m` and permutation `π` are the identity and the Keccak permutation, so
/// `mapM` is `map`. The second half of the module states closed forms of the readers and the climb, for the code.

open LeanVm.Field
open LeanVm.Spec.Merkle

module Seq = FStar.Seq
module U8 = FStar.UInt8
module U64 = FStar.UInt64

type bytes = Seq.seq U8.t

/// `wireMaxPhases` (`MAX_PHASES`).
let max_phases : nat = 8

/// `wireMaxQueries` (`MAX_QUERIES`).
let max_queries : nat = 256

/// `wireMaxLeafWords` (`MAX_LEAF_WORDS`).
let max_leaf_words : nat = 64

/// `wireMaxHeight` (`MAX_HEIGHT`).
let max_height : nat = 32

/// {2 Lists}

/// `List.getD`.
let get_d (#a: Type) (s: Seq.seq a) (i: nat) (d: a) : a = if i < Seq.length s then Seq.index s i else d

/// `Option.getD`.
let get_or (#a: Type) (o: option a) (d: a) : a = match o with Some x -> x | None -> d

/// `List.map`.
let map (#a #b: Type) (f: a -> b) (s: Seq.seq a) : Seq.seq b = Seq.init (Seq.length s) (fun i -> f (Seq.index s i))

/// `List.filter`.
let rec filter (#a: Type) (f: a -> bool) (s: Seq.seq a) : Tot (Seq.seq a) (decreases Seq.length s) =
  if Seq.length s = 0 then Seq.empty
  else if f (Seq.head s) then Seq.cons (Seq.head s) (filter f (Seq.tail s))
  else filter f (Seq.tail s)

/// `List.zip`, which stops at the shorter list.
let zip (#a #b: Type) (s: Seq.seq a) (t: Seq.seq b) : Seq.seq (a & b) =
  Seq.init (if Seq.length s <= Seq.length t then Seq.length s else Seq.length t)
           (fun i -> (Seq.index s i, Seq.index t i))

/// `List.elem`: `x ∈ s`, decided.
let rec mem (x: nat) (s: Seq.seq nat) : Tot bool (decreases Seq.length s) =
  Seq.length s > 0 && (Seq.head s = x || mem x (Seq.tail s))

/// `List.lookup`: the value of the first pair with this key.
let rec lookup (#v: Type) (key: nat) (s: Seq.seq (nat & v)) : Tot (option v) (decreases Seq.length s) =
  if Seq.length s = 0 then None
  else if fst (Seq.head s) = key then Some (snd (Seq.head s))
  else lookup key (Seq.tail s)

/// The keys of pairs (`nodes.map (·.1)`).
let key_of (#v: Type) (p: nat & v) : nat = fst p

let keys (#v: Type) (s: Seq.seq (nat & v)) : Seq.seq nat = map key_of s

/// `dedupByKey`: keep the first of each run of consecutive elements with the same key.
let rec dedup_by_key (#a: Type) (#b: eqtype) (key: a -> b) (l: Seq.seq a) : Tot (Seq.seq a) (decreases Seq.length l) =
  if Seq.length l = 0 then Seq.empty
  else
    let x = Seq.head l in
    let kept = dedup_by_key key (Seq.tail l) in
    if Seq.length kept = 0 then Seq.create 1 x
    else if key x = key (Seq.head kept) then Seq.cons x (Seq.tail kept)
    else Seq.cons x kept

/// `List.insert` of insertion sort on `≤`.
let rec insert (x: nat) (s: Seq.seq nat) : Tot (Seq.seq nat) (decreases Seq.length s) =
  if Seq.length s = 0 then Seq.create 1 x
  else if x <= Seq.head s then Seq.cons x s
  else Seq.cons (Seq.head s) (insert x (Seq.tail s))

/// Insertion sort on `≤`, standing in for the Lean's `mergeSort` (and the Rust's `sort_unstable`): on numbers both
/// give the one ascending list with the same elements as the input, as `List.sorted_mergeSort` and
/// `List.mergeSort_perm` state for `mergeSort`.
let rec sort (s: Seq.seq nat) : Tot (Seq.seq nat) (decreases Seq.length s) =
  if Seq.length s = 0 then Seq.empty else insert (Seq.head s) (sort (Seq.tail s))

/// `id` on positions, named so that every use is the same function.
let id_nat (x: nat) : nat = x

/// `distinctPositions`: the distinct positions of a phase's queries, ascending (`sort_unstable`, `dedup`).
let distinct_positions (queries: Seq.seq nat) : Seq.seq nat = dedup_by_key id_nat (sort queries)

/// `position >>> level` on natural numbers.
let shift (p: nat) (level: nat) : nat = p / pow2 level

let shift_by (level: nat) (p: nat) : nat = shift p level

/// `levelNodes`: the positions shifted right by `level`, runs collapsed.
let level_nodes (positions: Seq.seq nat) (level: nat) : Seq.seq nat =
  dedup_by_key id_nat (map (shift_by level) positions)

/// `node ^^^ 1` on natural numbers: the other child of the same parent.
let xor1 (n: nat) : nat = if n % 2 = 0 then n + 1 else n - 1

/// `node ^^^ 1 ∉ nodes`.
let unpaired (nodes: Seq.seq nat) (node: nat) : bool = not (mem (xor1 node) nodes)

/// `carriedSiblings`: the nodes of a level whose sibling a phase carries.
let carried_siblings (nodes: Seq.seq nat) : Seq.seq nat = filter (unpaired nodes) nodes

/// `paddedLeaf`: `leafWords` words, the row after leading zeros (truncated subtraction, as Lean's).
let padded_leaf (row: Seq.seq U64.t) (leaf_words: nat) : Seq.seq U64.t =
  Seq.append (Seq.create (if Seq.length row <= leaf_words then leaf_words - Seq.length row else 0) 0uL) row

let pad_to (leaf_words: nat) (row: Seq.seq U64.t) : Seq.seq U64.t = padded_leaf row leaf_words

/// {2 Reading}
///
/// Each read gives the bytes left, or `None` past the end (`Reader`).

/// `readBytes` (`Reader::bytes`).
let read_bytes (length: nat) (input: bytes)
  : option (p: (bytes & bytes) { Seq.length (fst p) == length })
  = if length <= Seq.length input then Some (Seq.slice input 0 length, Seq.slice input length (Seq.length input))
    else None

/// The little-endian number of bytes: `littleEndianLane` of four or eight bytes, `toNat` (`from_le_bytes`).
let rec le_nat (s: bytes) : Tot nat (decreases Seq.length s) =
  if Seq.length s = 0 then 0 else U8.v (Seq.head s) + 256 * le_nat (Seq.tail s)

let rec le_nat_lt (s: bytes) : Lemma (ensures le_nat s < pow2 (8 * Seq.length s)) (decreases Seq.length s) =
  if Seq.length s = 0 then ()
  else begin
    le_nat_lt (Seq.tail s);
    FStar.Math.Lemmas.pow2_plus 8 (8 * (Seq.length s - 1))
  end

/// `K.ofLane (littleEndianLane bytes 0)` of eight bytes.
let le_word (s: bytes { Seq.length s == 8 }) : U64.t =
  le_nat_lt s;
  U64.uint_to_t (le_nat s)

/// `readU32` (`Reader::u32`).
let read_u32 (input: bytes) : option (nat & bytes) =
  match read_bytes 4 input with
  | None -> None
  | Some (head, rest) -> Some (le_nat head, rest)

/// `readU32s`.
let rec read_u32s (count: nat) (input: bytes) : Tot (option (Seq.seq nat & bytes)) (decreases count) =
  if count = 0 then Some (Seq.empty, input)
  else match read_u32 input with
    | None -> None
    | Some (value, input) ->
      match read_u32s (count - 1) input with
      | None -> None
      | Some (values, input) -> Some (Seq.cons value values, input)

/// The words of `readWords`: word `i` is bytes `8 i` to `8 i + 8`.
let words_of (head: bytes) (count: nat { 8 * count <= Seq.length head }) : Seq.seq U64.t =
  Seq.init count (fun i -> le_word (Seq.slice head (8 * i) (8 * i + 8)))

/// `readWords` (`Reader::words`).
let read_words (count: nat) (input: bytes) : option (Seq.seq U64.t & bytes) =
  match read_bytes (8 * count) input with
  | None -> None
  | Some (head, rest) -> Some (words_of head count, rest)

/// `readDigest` (`Reader::hash`).
let read_digest (input: bytes) : option (digest & bytes) =
  match read_bytes 32 input with
  | None -> None
  | Some (head, rest) -> Some ((head <: digest), rest)

/// `readDigests`.
let rec read_digests (count: nat) (input: bytes) : Tot (option (Seq.seq digest & bytes)) (decreases count) =
  if count = 0 then Some (Seq.empty, input)
  else match read_digest input with
    | None -> None
    | Some (d, input) ->
      match read_digests (count - 1) input with
      | None -> None
      | Some (ds, input) -> Some (Seq.cons d ds, input)

/// `readRows`.
let rec read_rows (row_words: nat) (count: nat) (input: bytes)
  : Tot (option (Seq.seq (Seq.seq U64.t) & bytes)) (decreases count)
  = if count = 0 then Some (Seq.empty, input)
    else match read_words row_words input with
      | None -> None
      | Some (row, input) ->
        match read_rows row_words (count - 1) input with
        | None -> None
        | Some (rows, input) -> Some (Seq.cons row rows, input)

/// `readCarriedSiblings`: from level `level` up for `remaining` levels, the sibling of each node of
/// `carriedSiblings`, keyed by its node.
let rec read_carried_siblings (positions: Seq.seq nat) (level remaining: nat) (input: bytes)
  : Tot (option (Seq.seq (Seq.seq (nat & digest)) & bytes)) (decreases remaining)
  = if remaining = 0 then Some (Seq.empty, input)
    else
      let carried = carried_siblings (level_nodes positions level) in
      match read_digests (Seq.length carried) input with
      | None -> None
      | Some (digests, input) ->
        match read_carried_siblings positions (level + 1) (remaining - 1) input with
        | None -> None
        | Some (above, input) -> Some (Seq.cons (zip carried digests) above, input)

/// `PrunedPhase`: a phase as its encoding gives it, before the shared nodes are hashed.
noeq type pruned_phase = {
  queries: Seq.seq nat;
  height: nat;
  leaf_words: nat;
  positions: Seq.seq nat;
  leaves: Seq.seq (Seq.seq U64.t);
  carried: Seq.seq (Seq.seq (nat & digest));
}

/// `∃ last ∈ positions.getLast?, last >>> height = 0`.
let last_fits (positions: Seq.seq nat) (height: nat) : bool =
  Seq.length positions > 0 && shift (Seq.index positions (Seq.length positions - 1)) height = 0

/// `∀ leaf ∈ leaves, leaf.getD i 0 = 0`.
let rec all_zero_at (i: nat) (leaves: Seq.seq (Seq.seq U64.t)) : Tot bool (decreases Seq.length leaves) =
  Seq.length leaves = 0 || (get_d (Seq.head leaves) i 0uL = 0uL && all_zero_at i (Seq.tail leaves))

/// `readPhase` (`read_phase` up to the hashing).
let read_phase (input: bytes) : option (pruned_phase & bytes) =
  match read_u32 input with
  | None -> None
  | Some (count, input) ->
    if not (count <= max_queries) then None
    else match read_u32s count input with
    | None -> None
    | Some (queries, input) ->
      match read_u32 input with
      | None -> None
      | Some (height, input) ->
        match read_u32 input with
        | None -> None
        | Some (leaf_words, input) ->
          match read_u32 input with
          | None -> None
          | Some (row_words, input) ->
            let positions = distinct_positions queries in
            if not (height <= max_height && leaf_words <= max_leaf_words && row_words <= leaf_words &&
                    last_fits positions height) then None
            else match read_rows row_words (Seq.length positions) input with
            | None -> None
            | Some (rows, input) ->
              let leaves = map (pad_to leaf_words) rows in
              if 0 < row_words && all_zero_at (leaf_words - row_words) leaves then None
              else match read_carried_siblings positions 0 height input with
              | None -> None
              | Some (carried, input) ->
                Some ({ queries = queries; height = height; leaf_words = leaf_words; positions = positions;
                        leaves = leaves; carried = carried }, input)

/// `readPhases`.
let rec read_phases (count: nat) (input: bytes) : Tot (option (Seq.seq pruned_phase & bytes)) (decreases count) =
  if count = 0 then Some (Seq.empty, input)
  else
    let rest : nat = count - 1 in
    match read_phase input with
    | None -> None
    | Some (phase, input) ->
      match read_phases rest input with
      | None -> None
      | Some (phases, input) -> Some (Seq.cons phase phases, input)

/// The stream from its words: element `i` is `E.ofLimbs (words.getD (2 i) 0) (words.getD (2 i + 1) 0)`.
let stream_of (words: Seq.seq U64.t) (length: nat) : Seq.seq e =
  Seq.init length (fun i -> { c0 = get_d words (2 * i) 0uL; c1 = get_d words (2 * i + 1) 0uL })

/// `readProof` (`Proof::from_bytes` up to the hashing).
let read_proof (b: bytes) : option (Seq.seq e & Seq.seq pruned_phase) =
  match read_u32 b with
  | None -> None
  | Some (length, input) ->
    match read_words (2 * length) input with
    | None -> None
    | Some (words, input) ->
      let stream = stream_of words length in
      match read_u32 input with
      | None -> None
      | Some (phase_count, input) ->
        if not (phase_count <= max_phases) then None
        else match read_phases phase_count input with
        | None -> None
        | Some (phases, input) -> if Seq.length input = 0 then Some (stream, phases) else None

/// {2 Unpruning}

/// `default : Digest`.
let zero_digest : digest = Seq.create 32 0uy

/// `siblingOf` in `climbLevel`: the level's node at `node ^^^ 1`, else the carried one, else the default.
let sibling_of (nodes carried: Seq.seq (nat & digest)) (node: nat) : digest =
  match lookup (xor1 node) nodes with
  | Some d -> d
  | None -> get_or (lookup node carried) zero_digest

/// `node % 2 = 0 ∨ (node ^^^ 1) ∉ nodes.map (·.1)`: the first of its pair among the level's nodes.
let first_child (nodes: Seq.seq (nat & digest)) (nd: nat & digest) : bool =
  fst nd % 2 = 0 || not (mem (xor1 (fst nd)) (keys nodes))

/// The parent of a first child (`hash_pair`), the left child's digest first.
let parent_of (nodes carried: Seq.seq (nat & digest)) (nd: nat & digest) : nat & digest =
  let s = sibling_of nodes carried (fst nd) in
  (fst nd / 2, (if fst nd % 2 = 0 then hash (Seq.append (snd nd) s) else hash (Seq.append s (snd nd))))

/// `(node, siblingOf node)`.
let sibling_entry (nodes carried: Seq.seq (nat & digest)) (nd: nat & digest) : nat & digest =
  (fst nd, sibling_of nodes carried (fst nd))

/// `climbLevel`: each node's sibling, and the parents, each hashed once at its first child.
let climb_level (nodes carried: Seq.seq (nat & digest)) : Seq.seq (nat & digest) & Seq.seq (nat & digest) =
  (map (sibling_entry nodes carried) nodes, map (parent_of nodes carried) (filter (first_child nodes) nodes))

/// `climbLevels`: each level's siblings keyed by their node.
let rec climb_levels (carried: Seq.seq (Seq.seq (nat & digest))) (nodes: Seq.seq (nat & digest))
  : Tot (Seq.seq (Seq.seq (nat & digest))) (decreases Seq.length carried)
  = if Seq.length carried = 0 then Seq.empty
    else
      let (siblings, parents) = climb_level nodes (Seq.head carried) in
      Seq.cons siblings (climb_levels (Seq.tail carried) parents)

/// `hash_leaf`.
let leaf_digest (leaf: Seq.seq U64.t) : digest = hash (words_bytes leaf)

/// A query's sibling at `level`.
let path_at (siblings: Seq.seq (Seq.seq (nat & digest))) (query: nat) (level: nat) : digest =
  get_or (lookup (shift query level) (get_d siblings level Seq.empty)) zero_digest

/// The opening a query gets: the leaf at its position, and at each level the sibling of the node above it.
let opening_for (phase: pruned_phase) (siblings: Seq.seq (Seq.seq (nat & digest))) (query: nat) : opening =
  { leaf_index = query;
    leaf = get_or (lookup query (zip phase.positions phase.leaves)) Seq.empty;
    path = Seq.init phase.height (path_at siblings query) }

/// `unprunePhase`.
let unprune_phase (phase: pruned_phase) : Seq.seq opening =
  let siblings = climb_levels phase.carried (zip phase.positions (map leaf_digest phase.leaves)) in
  map (opening_for phase siblings) phase.queries

/// `Proof` (`Statement/LeanVmVerifier.lean`).
noeq type proof = {
  stream: Seq.seq e;
  openings: Seq.seq (Seq.seq opening);
}

/// `Proof.fromBytes`: the proof the bytes encode, or `None` unless they are exactly one proof's encoding within the
/// bounds. Nothing is verified.
let from_bytes (b: bytes) : option proof =
  match read_proof b with
  | None -> None
  | Some (stream, phases) -> Some { stream = stream; openings = map unprune_phase phases }

/// {2 Closed forms, for the code}
///
/// The readers on the bytes from offset `off`, as functions of the whole input; the list functions one element at
/// a time from the end, as loops compute them.

#set-options "--fuel 1 --ifuel 1"

let rest_at (b: bytes) (off: nat { off <= Seq.length b }) : bytes = Seq.slice b off (Seq.length b)

let read_bytes_at (b: bytes) (off: nat { off <= Seq.length b }) (n: nat)
  : Lemma (read_bytes n (rest_at b off) ==
           (if off + n <= Seq.length b then Some (Seq.slice b off (off + n), rest_at b (off + n)) else None))
  = if off + n <= Seq.length b then begin
      assert (Seq.equal (Seq.slice (rest_at b off) 0 n) (Seq.slice b off (off + n)));
      assert (Seq.equal (Seq.slice (rest_at b off) n (Seq.length b - off)) (rest_at b (off + n)))
    end

let u32_at (b: bytes) (off: nat { off + 4 <= Seq.length b }) : nat = le_nat (Seq.slice b off (off + 4))

let read_u32_at (b: bytes) (off: nat { off <= Seq.length b })
  : Lemma (read_u32 (rest_at b off) ==
           (if off + 4 <= Seq.length b then Some (u32_at b off, rest_at b (off + 4)) else None))
  = read_bytes_at b off 4

let u32s_at (b: bytes) (off: nat) (count: nat { off + 4 * count <= Seq.length b }) : Seq.seq nat =
  Seq.init count (fun j -> u32_at b (off + 4 * j))

let u32s_cons (b: bytes) (off: nat) (count: pos { off + 4 * count <= Seq.length b })
  : Lemma (Seq.cons (u32_at b off) (u32s_at b (off + 4) (count - 1)) == u32s_at b off count)
  = let l = Seq.cons (u32_at b off) (u32s_at b (off + 4) (count - 1)) in
    let aux (j: nat { j < count }) : Lemma (Seq.index l j == Seq.index (u32s_at b off count) j) =
      if j = 0 then Seq.index_cons_l (u32_at b off) (u32s_at b (off + 4) (count - 1))
      else Seq.index_cons_r (u32_at b off) (u32s_at b (off + 4) (count - 1)) j
    in
    FStar.Classical.forall_intro aux;
    assert (Seq.equal l (u32s_at b off count))

let rec read_u32s_at (b: bytes) (off: nat { off <= Seq.length b }) (count: nat)
  : Lemma (ensures read_u32s count (rest_at b off) ==
                   (if off + 4 * count <= Seq.length b then Some (u32s_at b off count, rest_at b (off + 4 * count))
                    else None))
          (decreases count)
  = if count = 0 then assert (Seq.equal (u32s_at b off 0) Seq.empty)
    else begin
      read_u32_at b off;
      if off + 4 <= Seq.length b then begin
        read_u32s_at b (off + 4) (count - 1);
        if off + 4 * count <= Seq.length b then u32s_cons b off count
      end
    end

let word_at (b: bytes) (off: nat { off + 8 <= Seq.length b }) : U64.t = le_word (Seq.slice b off (off + 8))

let words_at (b: bytes) (off: nat) (count: nat { off + 8 * count <= Seq.length b }) : Seq.seq U64.t =
  Seq.init count (fun i -> word_at b (off + 8 * i))

let words_at_index (b: bytes) (off: nat) (count: nat { off + 8 * count <= Seq.length b }) (i: nat { i < count })
  : Lemma (Seq.index (words_at b off count) i == word_at b (off + 8 * i))
  = ()

let read_words_at (b: bytes) (off: nat { off <= Seq.length b }) (count: nat)
  : Lemma (read_words count (rest_at b off) ==
           (if off + 8 * count <= Seq.length b then Some (words_at b off count, rest_at b (off + 8 * count)) else None))
  = read_bytes_at b off (8 * count);
    if off + 8 * count <= Seq.length b then begin
      let h = Seq.slice b off (off + 8 * count) in
      let aux (i: nat { i < count }) : Lemma (Seq.index (words_of h count) i == Seq.index (words_at b off count) i) =
        assert (Seq.equal (Seq.slice h (8 * i) (8 * i + 8)) (Seq.slice b (off + 8 * i) (off + 8 * i + 8)))
      in
      FStar.Classical.forall_intro aux;
      assert (Seq.equal (words_of h count) (words_at b off count))
    end

let digest_at (b: bytes) (off: nat { off + 32 <= Seq.length b }) : digest = Seq.slice b off (off + 32)

let digests_at (b: bytes) (off: nat) (count: nat { off + 32 * count <= Seq.length b }) : Seq.seq digest =
  Seq.init count (fun k -> digest_at b (off + 32 * k))

let digests_at_index (b: bytes) (off: nat) (count: nat { off + 32 * count <= Seq.length b }) (k: nat { k < count })
  : Lemma (Seq.index (digests_at b off count) k == Seq.slice b (off + 32 * k) (off + 32 * k + 32))
  = ()

let digests_cons (b: bytes) (off: nat) (count: pos { off + 32 * count <= Seq.length b })
  : Lemma (Seq.cons (digest_at b off) (digests_at b (off + 32) (count - 1)) == digests_at b off count)
  = let l = Seq.cons (digest_at b off) (digests_at b (off + 32) (count - 1)) in
    let aux (j: nat { j < count }) : Lemma (Seq.index l j == Seq.index (digests_at b off count) j) =
      if j = 0 then Seq.index_cons_l (digest_at b off) (digests_at b (off + 32) (count - 1))
      else Seq.index_cons_r (digest_at b off) (digests_at b (off + 32) (count - 1)) j
    in
    FStar.Classical.forall_intro aux;
    assert (Seq.equal l (digests_at b off count))

let rec read_digests_at (b: bytes) (off: nat { off <= Seq.length b }) (count: nat)
  : Lemma (ensures read_digests count (rest_at b off) ==
                   (if off + 32 * count <= Seq.length b
                    then Some (digests_at b off count, rest_at b (off + 32 * count)) else None))
          (decreases count)
  = if count = 0 then assert (Seq.equal (digests_at b off 0) Seq.empty)
    else begin
      read_bytes_at b off 32;
      if off + 32 <= Seq.length b then begin
        read_digests_at b (off + 32) (count - 1);
        if off + 32 * count <= Seq.length b then digests_cons b off count
      end
    end

let row_bound (rb d count: nat) : Lemma (requires d < count) (ensures rb * d + rb <= rb * count) =
  FStar.Math.Lemmas.lemma_mult_le_left rb (d + 1) count;
  FStar.Math.Lemmas.distributivity_add_right rb d 1

/// Row `d` of `rows_at`: `rw` words from `off + 8 rw d`.
let row_at (b: bytes) (off rw: nat) (d: nat { off + (8 * rw) * d + 8 * rw <= Seq.length b }) : Seq.seq U64.t =
  words_at b (off + (8 * rw) * d) rw

let rows_at (b: bytes) (off rw: nat) (count: nat { off + (8 * rw) * count <= Seq.length b })
  : Seq.seq (Seq.seq U64.t)
  = Seq.init count (fun d -> row_bound (8 * rw) d count; row_at b off rw d)

let rec read_rows_at (b: bytes) (off: nat { off <= Seq.length b }) (rw count: nat)
  : Lemma (ensures read_rows rw count (rest_at b off) ==
                   (if off + (8 * rw) * count <= Seq.length b
                    then Some (rows_at b off rw count, rest_at b (off + (8 * rw) * count)) else None))
          (decreases count)
  = if count = 0 then assert (Seq.equal (rows_at b off rw 0) Seq.empty)
    else begin
      read_words_at b off rw;
      FStar.Math.Lemmas.distributivity_add_right (8 * rw) 1 (count - 1);
      if off + 8 * rw <= Seq.length b then begin
        read_rows_at b (off + 8 * rw) rw (count - 1);
        if off + (8 * rw) * count <= Seq.length b then begin
          let aux (d: nat { d < count })
            : Lemma (Seq.index (Seq.cons (words_at b off rw) (rows_at b (off + 8 * rw) rw (count - 1))) d ==
                     Seq.index (rows_at b off rw count) d) =
            if d > 0 then FStar.Math.Lemmas.distributivity_add_right (8 * rw) 1 (d - 1)
          in
          FStar.Classical.forall_intro aux;
          assert (Seq.equal (Seq.cons (words_at b off rw) (rows_at b (off + 8 * rw) rw (count - 1)))
                            (rows_at b off rw count))
        end
      end
    end

/// {2 Lengths}

let rec filter_length (#a: Type) (f: a -> bool) (s: Seq.seq a)
  : Lemma (ensures Seq.length (filter f s) <= Seq.length s) (decreases Seq.length s)
  = if Seq.length s = 0 then () else filter_length f (Seq.tail s)

let rec dedup_length (#a: Type) (#b: eqtype) (key: a -> b) (s: Seq.seq a)
  : Lemma (ensures Seq.length (dedup_by_key key s) <= Seq.length s /\
                   (Seq.length (dedup_by_key key s) = 0 <==> Seq.length s = 0))
          (decreases Seq.length s)
  = if Seq.length s = 0 then () else dedup_length key (Seq.tail s)

/// The keys whose siblings a level carries.
let carried_keys (positions: Seq.seq nat) (level: nat) : Seq.seq nat = carried_siblings (level_nodes positions level)

let carried_keys_length (positions: Seq.seq nat) (level: nat)
  : Lemma (Seq.length (carried_keys positions level) <= Seq.length positions)
  = filter_length (unpaired (level_nodes positions level)) (level_nodes positions level);
    dedup_length id_nat (map (shift_by level) positions)

/// {2 The carried siblings}

/// The bytes of the carried siblings of `remaining` levels from `level`.
let rec level_total (positions: Seq.seq nat) (level remaining: nat) : Tot nat (decreases remaining) =
  if remaining = 0 then 0
  else 32 * Seq.length (carried_keys positions level) + level_total positions (level + 1) (remaining - 1)

#push-options "--fuel 2"
let rec level_total_step (positions: Seq.seq nat) (level i: nat)
  : Lemma (ensures level_total positions level (i + 1) ==
                   level_total positions level i + 32 * Seq.length (carried_keys positions (level + i)))
          (decreases i)
  = if i = 0 then ()
    else begin
      level_total_step positions (level + 1) (i - 1);
      assert (level + 1 + (i - 1) == level + i)
    end
#pop-options

let rec level_total_mono (positions: Seq.seq nat) (level i r: nat)
  : Lemma (requires i <= r) (ensures level_total positions level i <= level_total positions level r) (decreases r)
  = if i = r then ()
    else begin
      level_total_step positions level (r - 1);
      level_total_mono positions level i (r - 1)
    end

let rec level_total_bound (positions: Seq.seq nat) (level r: nat)
  : Lemma (ensures level_total positions level r <= r * (32 * Seq.length positions)) (decreases r)
  = if r = 0 then ()
    else begin
      carried_keys_length positions level;
      level_total_bound positions (level + 1) (r - 1)
    end

let rec carried_at (b: bytes) (off: nat) (positions: Seq.seq nat) (level remaining: nat)
  : Pure (Seq.seq (Seq.seq (nat & digest)))
         (requires off + level_total positions level remaining <= Seq.length b) (ensures fun _ -> True)
         (decreases remaining)
  = if remaining = 0 then Seq.empty
    else
      let ck = carried_keys positions level in
      Seq.cons (zip ck (digests_at b off (Seq.length ck)))
               (carried_at b (off + 32 * Seq.length ck) positions (level + 1) (remaining - 1))

let rec read_carried_at (b: bytes) (off: nat { off <= Seq.length b }) (positions: Seq.seq nat) (level remaining: nat)
  : Lemma (ensures read_carried_siblings positions level remaining (rest_at b off) ==
                   (if off + level_total positions level remaining <= Seq.length b
                    then Some (carried_at b off positions level remaining,
                               rest_at b (off + level_total positions level remaining))
                    else None))
          (decreases remaining)
  = if remaining = 0 then ()
    else begin
      let ck = carried_keys positions level in
      read_digests_at b off (Seq.length ck);
      if off + 32 * Seq.length ck <= Seq.length b then
        read_carried_at b (off + 32 * Seq.length ck) positions (level + 1) (remaining - 1)
    end

let rec carried_at_length (b: bytes) (off: nat) (positions: Seq.seq nat) (level remaining: nat)
  : Lemma (requires off + level_total positions level remaining <= Seq.length b)
          (ensures Seq.length (carried_at b off positions level remaining) == remaining)
          (decreases remaining)
  = if remaining = 0 then ()
    else carried_at_length b (off + 32 * Seq.length (carried_keys positions level)) positions (level + 1) (remaining - 1)

let rec carried_at_index_ (b: bytes) (off: nat) (positions: Seq.seq nat) (level remaining: nat) (i: nat)
  : Lemma (requires off + level_total positions level remaining <= Seq.length b /\ i < remaining /\
                    Seq.length (carried_at b off positions level remaining) == remaining /\
                    off + level_total positions level i + 32 * Seq.length (carried_keys positions (level + i))
                      <= Seq.length b)
          (ensures Seq.index (carried_at b off positions level remaining) i ==
                   zip (carried_keys positions (level + i))
                       (digests_at b (off + level_total positions level i)
                                   (Seq.length (carried_keys positions (level + i)))))
          (decreases i)
  = let ck = carried_keys positions level in
    let off' = off + 32 * Seq.length ck in
    let tl = carried_at b off' positions (level + 1) (remaining - 1) in
    Seq.index_cons_l (zip ck (digests_at b off (Seq.length ck))) tl;
    if i = 0 then ()
    else begin
      carried_at_length b off' positions (level + 1) (remaining - 1);
      Seq.index_cons_r (zip ck (digests_at b off (Seq.length ck))) tl i;
      carried_at_index_ b off' positions (level + 1) (remaining - 1) (i - 1)
    end

let carried_at_index (b: bytes) (off: nat) (positions: Seq.seq nat) (level remaining: nat) (i: nat)
  : Lemma (requires off + level_total positions level remaining <= Seq.length b /\ i < remaining)
          (ensures off + level_total positions level i + 32 * Seq.length (carried_keys positions (level + i))
                     <= Seq.length b /\
                   Seq.length (carried_at b off positions level remaining) == remaining /\
                   Seq.index (carried_at b off positions level remaining) i ==
                   zip (carried_keys positions (level + i))
                       (digests_at b (off + level_total positions level i)
                                   (Seq.length (carried_keys positions (level + i)))))
  = level_total_step positions level i;
    level_total_mono positions level (i + 1) remaining;
    carried_at_length b off positions level remaining;
    carried_at_index_ b off positions level remaining i

/// {2 Bytes to numbers, one byte at a time}

let le_nat_step (s: bytes) (i j: nat)
  : Lemma (requires i < j /\ j <= Seq.length s)
          (ensures le_nat (Seq.slice s i j) == U8.v (Seq.index s i) + 256 * le_nat (Seq.slice s (i + 1) j))
  = assert (Seq.equal (Seq.tail (Seq.slice s i j)) (Seq.slice s (i + 1) j))

let le_nat_empty (s: bytes) (j: nat { j <= Seq.length s }) : Lemma (le_nat (Seq.slice s j j) == 0) = ()

/// {2 Lists one element at a time}

let snoc_head_tail (#a: Type) (s: Seq.seq a) (x: a)
  : Lemma (requires Seq.length s > 0)
          (ensures Seq.head (Seq.snoc s x) == Seq.head s /\ Seq.tail (Seq.snoc s x) == Seq.snoc (Seq.tail s) x)
  = assert (Seq.equal (Seq.tail (Seq.snoc s x)) (Seq.snoc (Seq.tail s) x))

let cons_snoc (#a: Type) (y: a) (s: Seq.seq a) (x: a)
  : Lemma (Seq.cons y (Seq.snoc s x) == Seq.snoc (Seq.cons y s) x)
  = assert (Seq.equal (Seq.cons y (Seq.snoc s x)) (Seq.snoc (Seq.cons y s) x))

let rec filter_snoc (#a: Type) (f: a -> bool) (s: Seq.seq a) (x: a)
  : Lemma (ensures filter f (Seq.snoc s x) == (if f x then Seq.snoc (filter f s) x else filter f s))
          (decreases Seq.length s)
  = if Seq.length s = 0 then begin
      let e = Seq.tail (Seq.snoc s x) in
      assert (Seq.equal e Seq.empty);
      assert (Seq.length (filter f e) == 0);
      assert (Seq.equal (filter f e) Seq.empty);
      assert (Seq.head (Seq.snoc s x) == x);
      assert (Seq.equal (Seq.cons x (filter f e)) (Seq.snoc s x));
      assert (Seq.equal (Seq.snoc (filter f s) x) (Seq.snoc s x))
    end
    else begin
      snoc_head_tail s x;
      filter_snoc f (Seq.tail s) x;
      cons_snoc (Seq.head s) (filter f (Seq.tail s)) x
    end

let map_snoc (#a #b: Type) (f: a -> b) (s: Seq.seq a) (x: a)
  : Lemma (map f (Seq.snoc s x) == Seq.snoc (map f s) (f x))
  = assert (Seq.equal (map f (Seq.snoc s x)) (Seq.snoc (map f s) (f x)))

/// `dedupByKey` grown at the end: the new element is dropped when its key is the last kept one's.
let dstep (#a: Type) (#b: eqtype) (key: a -> b) (r: Seq.seq a) (x: a) : Seq.seq a =
  if Seq.length r > 0 && key (Seq.index r (Seq.length r - 1)) = key x then r else Seq.snoc r x

#push-options "--z3rlimit 40"
let rec dedup_snoc (#a: Type) (#b: eqtype) (key: a -> b) (s: Seq.seq a) (x: a)
  : Lemma (ensures dedup_by_key key (Seq.snoc s x) == dstep key (dedup_by_key key s) x) (decreases Seq.length s)
  = if Seq.length s = 0 then begin
      let e = Seq.tail (Seq.snoc s x) in
      assert (Seq.equal e Seq.empty);
      assert (Seq.length (dedup_by_key key e) == 0);
      assert (Seq.head (Seq.snoc s x) == x);
      assert (Seq.length (dedup_by_key key s) == 0);
      assert (Seq.equal (Seq.snoc (dedup_by_key key s) x) (Seq.create 1 x))
    end
    else begin
      let a0 = Seq.head s in
      let t = Seq.tail s in
      snoc_head_tail s x;
      dedup_snoc key t x;
      dedup_length key t;
      let d = dedup_by_key key t in
      let k = dedup_by_key key (Seq.snoc t x) in
      if Seq.length d = 0 then begin
        assert (Seq.equal t Seq.empty);
        assert (Seq.equal k (Seq.snoc Seq.empty x));
        assert (Seq.head k == x);
        assert (Seq.equal (Seq.tail k) Seq.empty);
        assert (Seq.equal (Seq.cons a0 (Seq.tail k)) (Seq.create 1 a0));
        assert (Seq.equal (Seq.cons a0 k) (Seq.snoc (Seq.create 1 a0) x))
      end
      else begin
        let ld = Seq.index d (Seq.length d - 1) in
        assert (Seq.head k == Seq.head d);
        if key a0 = key (Seq.head d) then begin
          let r = Seq.cons a0 (Seq.tail d) in
          assert (key (Seq.index r (Seq.length r - 1)) == key ld);
          if key ld = key x then assert (k == d)
          else begin
            assert (Seq.equal (Seq.tail k) (Seq.snoc (Seq.tail d) x));
            cons_snoc a0 (Seq.tail d) x
          end
        end
        else begin
          let r = Seq.cons a0 d in
          assert (Seq.index r (Seq.length r - 1) == ld);
          if key ld = key x then ()
          else cons_snoc a0 d x
        end
      end
    end
#pop-options

/// {2 Membership and lookup, by the first match}

let rec mem_first (x: nat) (s: Seq.seq nat) (j: nat)
  : Lemma (requires j <= Seq.length s /\ (forall (i: nat). i < j ==> Seq.index s i <> x) /\
                    (j < Seq.length s ==> Seq.index s j == x))
          (ensures mem x s == (j < Seq.length s))
          (decreases Seq.length s)
  = if Seq.length s = 0 then ()
    else if j = 0 then ()
    else mem_first x (Seq.tail s) (j - 1)

let mem_at (x: nat) (s: Seq.seq nat) (j: nat)
  : Lemma (requires j < Seq.length s /\ Seq.index s j == x) (ensures mem x s)
  = let rec first (i: nat) : Pure nat (requires i <= j /\ (forall (i': nat). i' < i ==> Seq.index s i' <> x))
                                     (ensures fun r -> r <= j /\ Seq.index s r == x /\
                                                       (forall (i': nat). i' < r ==> Seq.index s i' <> x))
                                     (decreases j - i)
      = if Seq.index s i = x then i else first (i + 1)
    in
    mem_first x s (first 0)

let rec lookup_first (#v: Type) (key: nat) (s: Seq.seq (nat & v)) (j: nat)
  : Lemma (requires j <= Seq.length s /\ (forall (i: nat). i < j ==> fst (Seq.index s i) <> key) /\
                    (j < Seq.length s ==> fst (Seq.index s j) == key))
          (ensures lookup key s == (if j < Seq.length s then Some (snd (Seq.index s j)) else None))
          (decreases Seq.length s)
  = if Seq.length s = 0 then ()
    else if j = 0 then ()
    else lookup_first key (Seq.tail s) (j - 1)

let rec lookup_mem (#v: Type) (key: nat) (s: Seq.seq (nat & v))
  : Lemma (ensures Some? (lookup key s) == mem key (keys s)) (decreases Seq.length s)
  = if Seq.length s = 0 then ()
    else begin
      assert (Seq.head (keys s) == fst (Seq.head s));
      assert (Seq.equal (Seq.tail (keys s)) (keys (Seq.tail s)));
      lookup_mem key (Seq.tail s)
    end

/// {2 Sorting}

let rec insert_index (x: nat) (s: Seq.seq nat) (k: nat)
  : Lemma (requires k <= Seq.length s /\ (forall (j: nat). j < k ==> Seq.index s j < x) /\
                    (k < Seq.length s ==> x <= Seq.index s k))
          (ensures Seq.length (insert x s) == Seq.length s + 1 /\
                   (forall (j: nat). {:pattern Seq.index (insert x s) j} j < Seq.length s + 1 ==>
                      Seq.index (insert x s) j ==
                      (if j < k then Seq.index s j else if j = k then x else Seq.index s (j - 1))))
          (decreases Seq.length s)
  = if Seq.length s = 0 then ()
    else if x <= Seq.head s then ()
    else insert_index x (Seq.tail s) (k - 1)

let sort_slice (q: Seq.seq nat) (i n: nat)
  : Lemma (requires i < n /\ n <= Seq.length q)
          (ensures sort (Seq.slice q i n) == insert (Seq.index q i) (sort (Seq.slice q (i + 1) n)))
  = assert (Seq.equal (Seq.tail (Seq.slice q i n)) (Seq.slice q (i + 1) n))

let rec insert_length (x: nat) (s: Seq.seq nat)
  : Lemma (ensures Seq.length (insert x s) == Seq.length s + 1) (decreases Seq.length s)
  = if Seq.length s = 0 then () else if x <= Seq.head s then () else insert_length x (Seq.tail s)

let rec sort_length (s: Seq.seq nat) : Lemma (ensures Seq.length (sort s) == Seq.length s) (decreases Seq.length s) =
  if Seq.length s = 0 then ()
  else begin
    sort_length (Seq.tail s);
    insert_length (Seq.head s) (sort (Seq.tail s))
  end

let mem_cons (y a: nat) (s: Seq.seq nat) : Lemma (mem y (Seq.cons a s) == (a = y || mem y s)) =
  assert (Seq.equal (Seq.tail (Seq.cons a s)) s)

let rec mem_insert (y x: nat) (s: Seq.seq nat)
  : Lemma (ensures mem y (insert x s) == (x = y || mem y s)) (decreases Seq.length s)
  = if Seq.length s = 0 then mem_cons y x Seq.empty
    else if x <= Seq.head s then mem_cons y x s
    else begin
      mem_insert y x (Seq.tail s);
      mem_cons y (Seq.head s) (insert x (Seq.tail s))
    end

let rec mem_sort (y: nat) (s: Seq.seq nat) : Lemma (ensures mem y (sort s) == mem y s) (decreases Seq.length s) =
  if Seq.length s = 0 then ()
  else begin
    mem_sort y (Seq.tail s);
    mem_insert y (Seq.head s) (sort (Seq.tail s))
  end

let rec mem_dedup (y: nat) (s: Seq.seq nat)
  : Lemma (ensures mem y (dedup_by_key id_nat s) == mem y s) (decreases Seq.length s)
  = if Seq.length s = 0 then ()
    else begin
      let t = Seq.tail s in
      mem_dedup y t;
      dedup_length id_nat t;
      let k = dedup_by_key id_nat t in
      if Seq.length k = 0 then begin
        assert (Seq.equal t Seq.empty);
        mem_cons y (Seq.head s) Seq.empty
      end
      else if Seq.head s = Seq.head k then begin
        mem_cons y (Seq.head s) (Seq.tail k);
        mem_cons y (Seq.head k) (Seq.tail k);
        assert (Seq.equal (Seq.cons (Seq.head k) (Seq.tail k)) k)
      end
      else mem_cons y (Seq.head s) k
    end

let mem_distinct (y: nat) (queries: Seq.seq nat)
  : Lemma (mem y (distinct_positions queries) == mem y queries)
  = mem_dedup y (sort queries);
    mem_sort y queries

/// {2 The climb, level by level}

/// The nodes of level `l`: the climb's parents after `l` levels.
let rec nodes_after (carried: Seq.seq (Seq.seq (nat & digest))) (nodes: Seq.seq (nat & digest)) (l: nat)
  : Tot (Seq.seq (nat & digest)) (decreases l)
  = if l = 0 || Seq.length carried = 0 then nodes
    else nodes_after (Seq.tail carried) (snd (climb_level nodes (Seq.head carried))) (l - 1)

let rec climb_levels_length (carried: Seq.seq (Seq.seq (nat & digest))) (nodes: Seq.seq (nat & digest))
  : Lemma (ensures Seq.length (climb_levels carried nodes) == Seq.length carried) (decreases Seq.length carried)
  = if Seq.length carried = 0 then ()
    else climb_levels_length (Seq.tail carried) (snd (climb_level nodes (Seq.head carried)))

let rec climb_levels_index (carried: Seq.seq (Seq.seq (nat & digest))) (nodes: Seq.seq (nat & digest)) (l: nat)
  : Lemma (requires l < Seq.length carried)
          (ensures Seq.length (climb_levels carried nodes) == Seq.length carried /\
                   Seq.index (climb_levels carried nodes) l ==
                   fst (climb_level (nodes_after carried nodes l) (Seq.index carried l)))
          (decreases l)
  = climb_levels_length carried nodes;
    let rest = climb_levels (Seq.tail carried) (snd (climb_level nodes (Seq.head carried))) in
    let here = fst (climb_level nodes (Seq.head carried)) in
    Seq.index_cons_l here rest;
    if l = 0 then ()
    else begin
      climb_levels_length (Seq.tail carried) (snd (climb_level nodes (Seq.head carried)));
      Seq.index_cons_r here rest l;
      climb_levels_index (Seq.tail carried) (snd (climb_level nodes (Seq.head carried))) (l - 1)
    end

#push-options "--fuel 2"
let rec nodes_after_step (carried: Seq.seq (Seq.seq (nat & digest))) (nodes: Seq.seq (nat & digest)) (l: nat)
  : Lemma (requires l < Seq.length carried)
          (ensures nodes_after carried nodes (l + 1) ==
                   snd (climb_level (nodes_after carried nodes l) (Seq.index carried l)))
          (decreases l)
  = if l = 0 then ()
    else nodes_after_step (Seq.tail carried) (snd (climb_level nodes (Seq.head carried))) (l - 1)
#pop-options

let rec all_zero_at_iff (i: nat) (ls: Seq.seq (Seq.seq U64.t))
  : Lemma (ensures all_zero_at i ls <==> (forall (d: nat). d < Seq.length ls ==> get_d (Seq.index ls d) i 0uL == 0uL))
          (decreases Seq.length ls)
  = if Seq.length ls = 0 then ()
    else begin
      all_zero_at_iff i (Seq.tail ls);
      let z (d: nat) : prop = d < Seq.length ls ==> get_d (Seq.index ls d) i 0uL == 0uL in
      let back () : Lemma (requires all_zero_at i ls) (ensures forall (d: nat). z d) =
        let aux (d: nat) : Lemma (z d) =
          if d = 0 || d >= Seq.length ls then () else assert (Seq.index (Seq.tail ls) (d - 1) == Seq.index ls d)
        in
        FStar.Classical.forall_intro aux
      in
      let fwd () : Lemma (requires forall (d: nat). z d) (ensures all_zero_at i ls) =
        assert (z 0);
        let aux (d: nat) : Lemma (d < Seq.length ls - 1 ==> get_d (Seq.index (Seq.tail ls) d) i 0uL == 0uL) =
          assert (z (d + 1))
        in
        FStar.Classical.forall_intro aux
      in
      FStar.Classical.move_requires back ();
      FStar.Classical.move_requires fwd ()
    end

let padded_leaf_index (row: Seq.seq U64.t) (lw: nat) (i: nat)
  : Lemma (requires Seq.length row <= lw /\ i < lw)
          (ensures Seq.length (pad_to lw row) == lw /\
                   Seq.index (pad_to lw row) i ==
                   (if i < lw - Seq.length row then 0uL else Seq.index row (i - (lw - Seq.length row))))
  = ()

/// A parent from its child's key, digest and sibling (`parent_of`, unfolded).
let parent_of_digests (node: nat) (d s: digest) : nat & digest =
  (node / 2, (if node % 2 = 0 then hash (Seq.append d s) else hash (Seq.append s d)))

let parent_of_eq (nodes carried: Seq.seq (nat & digest)) (nd: nat & digest)
  : Lemma (parent_of nodes carried nd == parent_of_digests (fst nd) (snd nd) (sibling_of nodes carried (fst nd)))
  = ()


/// {2 A phase, the phases and the proof, from an offset}

/// The phase the bytes from `off` hold and the offset after it, or `None` where `read_phase` refuses.
let phase_c (b: bytes) (off: nat) : option (pruned_phase & nat) =
  let len = Seq.length b in
  if off + 4 > len then None
  else
    let count = u32_at b off in
    if count > max_queries || off + 4 + 4 * count + 12 > len then None
    else
      let queries = u32s_at b (off + 4) count in
      let ho = off + 4 + 4 * count in
      let height = u32_at b ho in
      let lw = u32_at b (ho + 4) in
      let rw = u32_at b (ho + 8) in
      let positions = distinct_positions queries in
      let n = Seq.length positions in
      let ro = ho + 12 in
      if not (height <= max_height && lw <= max_leaf_words && rw <= lw && last_fits positions height) then None
      else if ro + (8 * rw) * n > len then None
      else
        let leaves = map (pad_to lw) (rows_at b ro rw n) in
        if 0 < rw && all_zero_at (lw - rw) leaves then None
        else
          let co = ro + (8 * rw) * n in
          let tot = level_total positions 0 height in
          if co + tot > len then None
          else Some ({ queries = queries; height = height; leaf_words = lw; positions = positions; leaves = leaves;
                       carried = carried_at b co positions 0 height }, co + tot)

/// An offset result as the bytes left.
let lift_rest (#a: Type) (b: bytes) (r: option (a & nat)) : option (a & bytes) =
  match r with
  | Some (x, n) -> if n <= Seq.length b then Some (x, rest_at b n) else None
  | None -> None

#push-options "--z3rlimit 80"
let read_phase_c (b: bytes) (off: nat { off <= Seq.length b })
  : Lemma (read_phase (rest_at b off) == lift_rest b (phase_c b off) /\
           (Some? (phase_c b off) ==> snd (Some?.v (phase_c b off)) <= Seq.length b))
  = let len = Seq.length b in
    read_u32_at b off;
    if off + 4 <= len then begin
      let count = u32_at b off in
      if count <= max_queries then begin
        read_u32s_at b (off + 4) count;
        if off + 4 + 4 * count <= len then begin
          let ho = off + 4 + 4 * count in
          read_u32_at b ho;
          if ho + 4 <= len then begin
            read_u32_at b (ho + 4);
            if ho + 8 <= len then begin
              read_u32_at b (ho + 8);
              if ho + 12 <= len then begin
                let queries = u32s_at b (off + 4) count in
                let positions = distinct_positions queries in
                let rw = u32_at b (ho + 8) in
                read_rows_at b (ho + 12) rw (Seq.length positions);
                let co = ho + 12 + (8 * rw) * Seq.length positions in
                if co <= len then read_carried_at b co positions 0 (u32_at b ho)
              end
            end
          end
        end
      end
    end
#pop-options

/// `read_phases` with the phases read so far in front.
let prepend (acc: Seq.seq pruned_phase) (o: option (Seq.seq pruned_phase & bytes)) : option (Seq.seq pruned_phase & bytes) =
  match o with
  | None -> None
  | Some (ps, i) -> Some (Seq.append acc ps, i)

let prepend_empty (o: option (Seq.seq pruned_phase & bytes)) : Lemma (prepend Seq.empty o == o) =
  match o with
  | None -> ()
  | Some (ps, i) -> assert (Seq.equal (Seq.append Seq.empty ps) ps)

/// One more phase read: `read_phases` from `input` is the phase there, then `read_phases` after it.
let read_phases_step (acc: Seq.seq pruned_phase) (k: pos) (input: bytes)
  : Lemma (prepend acc (read_phases k input) ==
           (match read_phase input with
            | None -> None
            | Some (ph, i) -> prepend (Seq.snoc acc ph) (read_phases (k - 1) i)))
  = match read_phase input with
    | None -> ()
    | Some (ph, i) ->
      match read_phases (k - 1) i with
      | None -> ()
      | Some (ps, i') ->
        Seq.append_assoc acc (Seq.create 1 ph) ps;
        assert (Seq.equal (Seq.cons ph ps) (Seq.append (Seq.create 1 ph) ps))

/// `readProof` from its parts: the stream's length, the stream, the phase count, the phases from `po`.
let read_proof_c (b: bytes)
  : Lemma (read_proof b ==
           (if 4 > Seq.length b then None
            else
              let l = u32_at b 0 in
              if 4 + 8 * (2 * l) + 4 > Seq.length b then None
              else
                let pc = u32_at b (4 + 8 * (2 * l)) in
                if pc > max_phases then None
                else match read_phases pc (rest_at b (4 + 8 * (2 * l) + 4)) with
                  | None -> None
                  | Some (phases, input) ->
                    if Seq.length input = 0 then Some (stream_of (words_at b 4 (2 * l)) l, phases) else None))
  = assert (Seq.equal (rest_at b 0) b);
    read_u32_at b 0;
    if 4 <= Seq.length b then begin
      let l = u32_at b 0 in
      read_words_at b 4 (2 * l);
      if 4 + 8 * (2 * l) <= Seq.length b then read_u32_at b (4 + 8 * (2 * l))
    end
