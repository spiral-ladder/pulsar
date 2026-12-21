module LeanVm.Spec.Layout

/// The stack layout's placements, transcribed from the Lean statement's `Placement.stackPoint`,
/// `Placement.eqAbove` and `stackOffsets` (`formal/Statement/LeanVmVerifier.lean`). Lists are `Seq.seq`.
/// `selectorPoint`, `eqEval` and `log2Ceil` are `LeanVm.Spec.Multilinear`'s.

open LeanVm.Field
open LeanVm.Spec.Multilinear

module Seq = FStar.Seq

/// Lean's truncated subtraction on naturals.
let sub (a b: nat) : nat = if a >= b then a - b else 0

/// Bit `k` of `sel` as `0` or `1` in E: `eOfNat ((selector >>> bit) % 2)`.
let bit_of (sel: nat) (k: nat) : e = e_of_bit (nbit sel k)

/// `Placement`: the claim's point fills the low `variable_count` coordinates, the bits of `index` fix the rest.
type placement = { variable_count: nat; index: nat }

/// `Placement.stackPoint`.
let stack_point (p: placement) (point: Seq.seq e) (stack_log: nat) : Seq.seq e =
  Seq.append point (selector_point (p.index / pow2 p.variable_count) (sub stack_log p.variable_count))

/// `Placement.eqAbove`.
let eq_above (p: placement) (point: Seq.seq e) : e =
  let n = Seq.length point in
  let vc = p.variable_count in
  eq_eval (selector_point (p.index / pow2 vc) (sub n vc)) (if vc <= n then Seq.slice point vc n else Seq.empty)

/// The loop form of `eq_above`: the first `k` coordinates above the window.
let rec eq_above_upto (sel vc: nat) (point: Seq.seq e) (k: nat { vc + k <= Seq.length point })
  : Tot e (decreases k) =
  if k = 0 then one
  else emul (eq_above_upto sel vc point (k - 1)) (eadd (eadd one (bit_of sel (k - 1))) (Seq.index point (vc + k - 1)))

let rec eq_above_upto_prefix (sel vc: nat) (point: Seq.seq e) (k: nat { vc + k <= Seq.length point })
  : Lemma (ensures (let n = Seq.length point in
                    eq_above_upto sel vc point k ==
                    eq_eval_n (selector_point sel (n - vc)) (Seq.slice point vc n) k))
          (decreases k)
  = if k = 0 then () else eq_above_upto_prefix sel vc point (k - 1)

let eq_above_loop (p: placement) (point: Seq.seq e)
  : Lemma (requires p.variable_count <= Seq.length point)
          (ensures eq_above p point ==
                   eq_above_upto (p.index / pow2 p.variable_count) p.variable_count point
                     (Seq.length point - p.variable_count))
  = eq_above_upto_prefix (p.index / pow2 p.variable_count) p.variable_count point
      (Seq.length point - p.variable_count)

/// An index past the window is all zero bits when it fits in 64 bits.
let div_pow2_big (i: nat { i < pow2 64 }) (k: nat { k >= 64 }) : Lemma (i / pow2 k == 0)
  = FStar.Math.Lemmas.pow2_le_compat k 64; FStar.Math.Lemmas.small_div i (pow2 k)

let stack_point_index (p: placement) (point: Seq.seq e) (sl: nat) (i: nat { i < sl })
  : Lemma (requires Seq.length point == p.variable_count /\ p.variable_count <= sl)
          (ensures Seq.length (stack_point p point sl) == sl /\
                   Seq.index (stack_point p point sl) i ==
                   (if i < p.variable_count then Seq.index point i
                    else bit_of (p.index / pow2 p.variable_count) (i - p.variable_count)))
  = ()

/// `sizes.getD i 0`.
let size_of (sizes: Seq.seq nat) (i: nat) : nat = if i < Seq.length sizes then Seq.index sizes i else 0

/// The comparator of `stack_offsets`' sort: larger blocks first, ties by index.
let before (sizes: Seq.seq nat) (i j: nat) : bool =
  size_of sizes j < size_of sizes i || (size_of sizes i = size_of sizes j && i <= j)

let rec insert (sizes: Seq.seq nat) (x: nat) (l: list nat) : list nat =
  match l with
  | [] -> [x]
  | h :: t -> if before sizes x h then x :: l else h :: insert sizes x t

/// The block order. The Lean sorts with `mergeSort`; the comparator is a total order on distinct indices, so
/// the sorted order is unique and insertion sort gives the same list (`sort_order_unique` below).
let rec sort_order (sizes: Seq.seq nat) (l: list nat) : list nat =
  match l with
  | [] -> []
  | h :: t -> insert sizes h (sort_order sizes t)

/// `List.range n`.
let rec range_from (i n: nat) : Tot (list nat) (decreases (n - i)) = if i >= n then [] else i :: range_from (i + 1) n

/// One step of the placing fold: block `i` at the running total.
let place (sizes: Seq.seq nat) (acc: Seq.seq nat & nat) (i: nat) : Seq.seq nat & nat =
  let (offsets, run) = acc in
  ((if i < Seq.length offsets then Seq.upd offsets i run else offsets), run + pow2 (size_of sizes i))

/// `stackOffsets(sizes)`: the blocks' offsets, and the log-size of their total.
let stack_offsets (sizes: Seq.seq nat) : Seq.seq nat & nat =
  let order = sort_order sizes (range_from 0 (Seq.length sizes)) in
  let (offsets, run) = FStar.List.Tot.fold_left (place sizes) (Seq.create (Seq.length sizes) 0, 0) order in
  (offsets, log2_ceil run)


/// {2 The sort order is the unique sorted permutation}
///
/// Any list sorted by `before` with the same element counts as `sort_order`'s input equals `sort_order`'s output.
/// Lean's `mergeSort` returns a sorted permutation (`List.sorted_mergeSort`, `List.mergeSort_perm`, for a total
/// transitive comparator, which `before` is), so it gives the same order.

let rec sorted (sizes: Seq.seq nat) (l: list nat) : bool =
  match l with
  | [] -> true
  | [_] -> true
  | a :: b :: t -> before sizes a b && sorted sizes (b :: t)

let rec count (y: nat) (l: list nat) : nat =
  match l with
  | [] -> 0
  | h :: t -> (if h = y then 1 else 0) + count y t

let rec insert_count (sizes: Seq.seq nat) (x y: nat) (l: list nat)
  : Lemma (count y (insert sizes x l) == count y (x :: l))
  = match l with [] -> () | _ :: t -> insert_count sizes x y t

let rec insert_sorted (sizes: Seq.seq nat) (x: nat) (l: list nat)
  : Lemma (requires sorted sizes l) (ensures sorted sizes (insert sizes x l))
  = match l with
    | [] -> ()
    | [_] -> ()
    | h :: t -> insert_sorted sizes x t

let rec sort_order_sorted (sizes: Seq.seq nat) (l: list nat)
  : Lemma (sorted sizes (sort_order sizes l) /\ (forall y. count y (sort_order sizes l) == count y l))
  = match l with
    | [] -> ()
    | h :: t ->
      sort_order_sorted sizes t;
      insert_sorted sizes h (sort_order sizes t);
      FStar.Classical.forall_intro (fun y -> insert_count sizes h y (sort_order sizes t))

let rec sorted_head (sizes: Seq.seq nat) (a: nat) (t: list nat) (y: nat)
  : Lemma (requires sorted sizes (a :: t) /\ count y t > 0) (ensures before sizes a y) (decreases t)
  = match t with
    | b :: t' -> if b = y then () else sorted_head sizes b t' y

let rec sorted_unique (sizes: Seq.seq nat) (l1 l2: list nat)
  : Lemma (requires sorted sizes l1 /\ sorted sizes l2 /\ (forall y. count y l1 == count y l2))
          (ensures l1 == l2)
  = match l1, l2 with
    | [], [] -> ()
    | [], b :: _ -> assert (count b l1 == count b l2)
    | a :: _, [] -> assert (count a l1 == count a l2)
    | a :: t1, b :: t2 ->
      assert (count a l1 == count a l2);
      assert (count b l1 == count b l2);
      if a <> b then begin
        sorted_head sizes b t2 a;
        sorted_head sizes a t1 b
      end;
      assert (forall y. count y t1 == count y t2);
      sorted_unique sizes t1 t2

/// `sort_order` equals every sorted permutation of its input, so it is the order Lean's `mergeSort` returns.
let sort_order_unique (sizes: Seq.seq nat) (l l': list nat)
  : Lemma (requires sorted sizes l' /\ (forall y. count y l' == count y l)) (ensures sort_order sizes l == l')
  = sort_order_sorted sizes l; sorted_unique sizes (sort_order sizes l) l'


/// {2 The enumeration the code runs}
///
/// The code places blocks size by size, from the largest down, each size's blocks in index order. That list is sorted
/// by `before` and holds every index once, so it is `sort_order`'s (`enum_is_order`).

/// The indices in `[i, n)` whose size is `s`, in index order.
let rec blocks_of (sizes: Seq.seq nat) (s i n: nat) : Tot (list nat) (decreases (if i >= n then 0 else n - i)) =
  if i >= n then []
  else if size_of sizes i = s then i :: blocks_of sizes s (i + 1) n
  else blocks_of sizes s (i + 1) n

/// The blocks of sizes `k - 1` down to `0`.
let rec enum_below (sizes: Seq.seq nat) (n k: nat) : Tot (list nat) (decreases k) =
  if k = 0 then [] else FStar.List.Tot.append (blocks_of sizes (k - 1) 0 n) (enum_below sizes n (k - 1))

let rec count_append (y: nat) (l1 l2: list nat)
  : Lemma (count y (FStar.List.Tot.append l1 l2) == count y l1 + count y l2)
  = match l1 with [] -> () | _ :: t -> count_append y t l2

let rec count_blocks (sizes: Seq.seq nat) (s i n y: nat)
  : Lemma (ensures count y (blocks_of sizes s i n) == (if i <= y && y < n && size_of sizes y = s then 1 else 0))
          (decreases (if i >= n then 0 else n - i))
  = if i >= n then () else count_blocks sizes s (i + 1) n y

let rec count_enum (sizes: Seq.seq nat) (n k y: nat)
  : Lemma (ensures count y (enum_below sizes n k) == (if y < n && size_of sizes y < k then 1 else 0)) (decreases k)
  = if k = 0 then ()
    else begin
      count_append y (blocks_of sizes (k - 1) 0 n) (enum_below sizes n (k - 1));
      count_blocks sizes (k - 1) 0 n y;
      count_enum sizes n (k - 1) y
    end

let rec count_range (i n y: nat)
  : Lemma (ensures count y (range_from i n) == (if i <= y && y < n then 1 else 0)) (decreases (if i >= n then 0 else n - i))
  = if i >= n then () else count_range (i + 1) n y

let sorted_cons (sizes: Seq.seq nat) (a: nat) (l: list nat)
  : Lemma (requires sorted sizes l /\ (forall (x: nat). count x l > 0 ==> before sizes a x)) (ensures sorted sizes (a :: l))
  = match l with [] -> () | b :: _ -> assert (count b l > 0)

let rec sorted_append (sizes: Seq.seq nat) (l1 l2: list nat)
  : Lemma (requires sorted sizes l1 /\ sorted sizes l2 /\
                    (forall (x y: nat). count x l1 > 0 /\ count y l2 > 0 ==> before sizes x y))
          (ensures sorted sizes (FStar.List.Tot.append l1 l2))
  = match l1 with
    | [] -> ()
    | a :: t ->
      sorted_append sizes t l2;
      let aux (x: nat) : Lemma (count x (FStar.List.Tot.append t l2) > 0 ==> before sizes a x) =
        count_append x t l2;
        if count x t > 0 then (match t with b :: _ -> sorted_head sizes a t x)
      in
      FStar.Classical.forall_intro aux;
      sorted_cons sizes a (FStar.List.Tot.append t l2)

let rec sorted_blocks (sizes: Seq.seq nat) (s i n: nat)
  : Lemma (ensures sorted sizes (blocks_of sizes s i n)) (decreases (if i >= n then 0 else n - i))
  = if i >= n then ()
    else begin
      sorted_blocks sizes s (i + 1) n;
      if size_of sizes i = s then begin
        FStar.Classical.forall_intro (count_blocks sizes s (i + 1) n);
        sorted_cons sizes i (blocks_of sizes s (i + 1) n)
      end
    end

let rec sorted_enum (sizes: Seq.seq nat) (n k: nat)
  : Lemma (ensures sorted sizes (enum_below sizes n k)) (decreases k)
  = if k = 0 then ()
    else begin
      sorted_blocks sizes (k - 1) 0 n;
      sorted_enum sizes n (k - 1);
      let aux (x y: nat)
        : Lemma (count x (blocks_of sizes (k - 1) 0 n) > 0 /\ count y (enum_below sizes n (k - 1)) > 0 ==>
                 before sizes x y) =
        count_blocks sizes (k - 1) 0 n x;
        count_enum sizes n (k - 1) y
      in
      FStar.Classical.forall_intro_2 aux;
      sorted_append sizes (blocks_of sizes (k - 1) 0 n) (enum_below sizes n (k - 1))
    end

/// With every size at most `top`, the enumeration is the sort order.
let enum_is_order (sizes: Seq.seq nat) (top: nat)
  : Lemma (requires forall (i: nat). i < Seq.length sizes ==> Seq.index sizes i <= top)
          (ensures sort_order sizes (range_from 0 (Seq.length sizes)) == enum_below sizes (Seq.length sizes) (top + 1))
  = let n = Seq.length sizes in
    sorted_enum sizes n (top + 1);
    FStar.Classical.forall_intro (count_enum sizes n (top + 1));
    FStar.Classical.forall_intro (count_range 0 n);
    sort_order_unique sizes (range_from 0 n) (enum_below sizes n (top + 1))

/// {2 The running total}

/// The blocks' total size.
let rec weight (sizes: Seq.seq nat) (l: list nat) : nat =
  match l with [] -> 0 | h :: t -> pow2 (size_of sizes h) + weight sizes t

let rec weight_append (sizes: Seq.seq nat) (l1 l2: list nat)
  : Lemma (weight sizes (FStar.List.Tot.append l1 l2) == weight sizes l1 + weight sizes l2)
  = match l1 with [] -> () | _ :: t -> weight_append sizes t l2

let rec weight_blocks (sizes: Seq.seq nat) (s i n: nat)
  : Lemma (ensures weight sizes (blocks_of sizes s i n) <= (if i >= n then 0 else n - i) * pow2 s)
          (decreases (if i >= n then 0 else n - i))
  = if i >= n then () else weight_blocks sizes s (i + 1) n

/// The enumeration's total is below `n 2^k`, with room for `n`.
let rec weight_enum (sizes: Seq.seq nat) (n k: nat)
  : Lemma (ensures weight sizes (enum_below sizes n k) + n <= n * pow2 k) (decreases k)
  = if k = 0 then ()
    else begin
      weight_append sizes (blocks_of sizes (k - 1) 0 n) (enum_below sizes n (k - 1));
      weight_blocks sizes (k - 1) 0 n;
      weight_enum sizes n (k - 1);
      FStar.Math.Lemmas.pow2_double_mult (k - 1)
    end

let rec fold_place (sizes: Seq.seq nat) (o: Seq.seq nat) (r: nat) (l: list nat)
  : Lemma (ensures (let (o', r') = FStar.List.Tot.fold_left (place sizes) (o, r) l in
                    Seq.length o' == Seq.length o /\ r' == r + weight sizes l))
          (decreases l)
  = match l with
    | [] -> ()
    | h :: t -> let (o1, r1) = place sizes (o, r) h in fold_place sizes o1 r1 t

/// {2 Placements} (`placementsOf`, `columnKappas`, `keccakSlot`, `keccakOutputColumns`)
///
/// The Lean finds the `KECCAK` columns by name in `keccakColumns`: fifteen head names (`pc` to `free`), then
/// `in_0..in_24`, `out_0..out_24`, `cnt_0..cnt_25` and `cnt_bc`. Their indices are written here as numbers.

/// `keccakSegments`: `24 / keccakDepth`, `keccakDepth = 12`.
let keccak_segments : nat = 24 / 12

/// `qkeccakSlots`.
let qkeccak_slots : nat = 25 * keccak_segments

/// `qkeccakSlotBits`.
let qkeccak_slot_bits : nat = log2_ceil (25 * keccak_segments)

/// `qkeccakSpare`.
let qkeccak_spare : nat = pow2 qkeccak_slot_bits - qkeccak_slots

/// `keccakIn`, `keccakOut`, `keccakCnt`: the local columns of `in_0`, `out_0`, `cnt_0`.
let keccak_in : nat = 15
let keccak_out : nat = 40
let keccak_cnt : nat = 65

/// `keccakColumns.length`: 15 + 25 + 25 + 26 + 1.
let keccak_width : nat = 92

/// `globalColumnCount`.
let global_column_count : nat = 5

/// `opKeccak`.
let op_keccak : nat = 5

/// `tableWidths`: `arithColumns` (13) for `XOR` and `MUL`, `setColumns` (7), `derefColumns` (14), `jumpColumns` (14),
/// `keccakColumns`.
let table_widths : list nat = [13; 13; 7; 14; 14; keccak_width]

let rec list_sum (l: list nat) : nat = match l with [] -> 0 | h :: t -> h + list_sum t

/// `List.take`.
let rec take (n: nat) (l: list nat) : list nat =
  match l with [] -> [] | h :: t -> if n = 0 then [] else h :: take (n - 1) t

/// `List.getD`.
let rec get_d (l: list nat) (i: nat) (d: nat) : nat =
  match l with [] -> d | h :: t -> if i = 0 then h else get_d t (i - 1) d

/// `List.idxOf`: the first index of `x`, the length if absent.
let rec idx_of (x: nat) (l: list nat) : nat =
  match l with [] -> 0 | h :: t -> if h = x then 0 else 1 + idx_of x t

/// `List.idxOf?`.
let rec idx_of_opt (x: nat) (l: list nat) : option nat =
  match l with [] -> None | h :: t -> if h = x then Some 0 else (match idx_of_opt x t with Some i -> Some (i + 1) | None -> None)

let column_base (t: nat) : nat = global_column_count + list_sum (take t table_widths)

/// `globalColumnBases`.
let global_column_bases : list nat = FStar.List.Tot.map column_base (range_from 0 (FStar.List.Tot.length table_widths))

let not_lane (l: nat) : bool = not (keccak_in <= l && l < keccak_cnt)

/// `keccakCommitted`.
let keccak_committed : list nat = FStar.List.Tot.filter not_lane (range_from 0 keccak_width)

/// `keccakSlotOf`.
let keccak_slot_of (l: nat) : option nat =
  if keccak_in <= l && l < keccak_in + 25 then Some (l - keccak_in)
  else match idx_of_opt l (take qkeccak_spare keccak_committed) with Some i -> Some (qkeccak_slots + i) | None -> None

let keccak_base : nat = get_d global_column_bases op_keccak 0

/// `keccakSlot`.
let keccak_slot (column: nat) : option nat =
  if keccak_base <= column then keccak_slot_of (column - keccak_base) else None

let output_column (l: nat) : nat = keccak_base + keccak_out + l

/// `keccakOutputColumns`.
let keccak_output_columns : list nat = FStar.List.Tot.map output_column (range_from 0 25)

/// The columns with a block of their own: no `q_keccak` slot, not an output lane.
let is_block (column: nat) : bool = None? (keccak_slot column) && not (FStar.List.Tot.mem column keccak_output_columns)

/// The stack of columns of log sizes `kappas`: `blockCols`, then their sizes.
let block_cols (kappas: Seq.seq nat) : list nat = FStar.List.Tot.filter is_block (range_from 0 (Seq.length kappas))

let block_sizes (kappas: Seq.seq nat) : Seq.seq nat =
  Seq.seq_of_list (FStar.List.Tot.map (size_of kappas) (block_cols kappas))

/// `offsetOf`.
let offset_of (kappas: Seq.seq nat) (c: nat) : nat =
  let offs = fst (stack_offsets (block_sizes kappas)) in
  let i = idx_of c (block_cols kappas) in
  if i < Seq.length offs then Seq.index offs i else 0

/// `qkeccak`: global column 4.
let qkeccak : nat = 4

let column_placement (kappas: Seq.seq nat) (column: nat { column < Seq.length kappas }) : option placement =
  let kappa = Seq.index kappas column in
  match keccak_slot column with
  | Some slot -> Some { variable_count = kappa; index = offset_of kappas qkeccak + slot * pow2 kappa }
  | None ->
    if FStar.List.Tot.mem column keccak_output_columns then None
    else Some { variable_count = kappa; index = offset_of kappas column }

/// `Whir.minLogStack`.
let min_log_stack : nat = 16

/// `placementsOf kappas`: every column's placement, and the stack's log size.
let placements_of (kappas: Seq.seq nat) : Seq.seq (option placement) & nat =
  (Seq.init (Seq.length kappas) (column_placement kappas),
   (let t = snd (stack_offsets (block_sizes kappas)) in if min_log_stack <= t then t else min_log_stack))

/// `columnKappas logMemory logBytecode tableLogHeights`, the tables' blocks written out by width.
let rec replicate (n x: nat) : list nat = if n = 0 then [] else x :: replicate (n - 1) x

let rec table_kappas (heights: list nat) (t: nat) (widths: list nat) : Tot (list nat) (decreases widths) =
  match widths with
  | [] -> []
  | w :: ws -> FStar.List.Tot.append (replicate w (get_d heights t 0)) (table_kappas heights (t + 1) ws)

let column_kappas (log_memory log_bytecode: nat) (heights: list nat) : list nat =
  let qkeccak_kappa = get_d heights op_keccak 0 + qkeccak_slot_bits in
  FStar.List.Tot.append [log_memory; log_memory; log_memory; log_bytecode; qkeccak_kappa]
    (table_kappas heights 0 table_widths)

/// {2 The constants, evaluated}

let keccak_constants ()
  : Lemma (keccak_base == 66 /\ qkeccak_slots == 50 /\ qkeccak_spare == 14 /\ qkeccak_slot_bits == 6 /\
           take qkeccak_spare keccak_committed == range_from 0 14)
  = assert_norm (keccak_base == 66);
    assert_norm (qkeccak_slot_bits == 6);
    assert_norm (qkeccak_spare == 14);
    assert_norm (take qkeccak_spare keccak_committed == range_from 0 14)

let rec idx_of_opt_range (i n l: nat)
  : Lemma (ensures idx_of_opt l (range_from i n) == (if i <= l && l < n then Some (l - i) else None))
          (decreases (if i >= n then 0 else n - i))
  = if i >= n then () else idx_of_opt_range (i + 1) n l

let rec mem_map_output (c: nat) (i n: nat)
  : Lemma (ensures FStar.List.Tot.mem c (FStar.List.Tot.map output_column (range_from i n)) ==
                   (output_column i <= c && c < output_column n))
          (decreases (if i >= n then 0 else n - i))
  = if i >= n then () else mem_map_output c (i + 1) n

/// `keccakSlot` and `keccakOutputColumns` in closed form.
let keccak_slot_closed (c: nat)
  : Lemma (keccak_slot c ==
             (if c < 66 then None
              else if 81 <= c && c < 106 then Some (c - 81)
              else if c < 80 then Some (50 + (c - 66))
              else None) /\
           FStar.List.Tot.mem c keccak_output_columns == (106 <= c && c < 131))
  = keccak_constants ();
    if c >= 66 then idx_of_opt_range 0 14 (c - 66);
    mem_map_output c 0 25

/// {2 Facts for the code: the block columns as a scan, a column's rank, offsets below the total}

module L = FStar.List.Tot

/// The block columns below `c`.
let blocks_below (c: nat) : list nat = L.filter is_block (range_from 0 c)

let rec range_snoc (i n: nat)
  : Lemma (requires i <= n) (ensures range_from i (n + 1) == L.append (range_from i n) [n]) (decreases (n - i))
  = if i = n then () else range_snoc (i + 1) n

let rec filter_append (l1 l2: list nat)
  : Lemma (L.filter is_block (L.append l1 l2) == L.append (L.filter is_block l1) (L.filter is_block l2))
  = match l1 with [] -> () | _ :: t -> filter_append t l2

let blocks_below_snoc (c: nat)
  : Lemma (blocks_below (c + 1) == L.append (blocks_below c) (if is_block c then [c] else []))
  = range_snoc 0 c; filter_append (range_from 0 c) [c]

let rec index_append (l1 l2: list nat) (j: nat { j < L.length l1 + L.length l2 })
  : Lemma (L.append_length l1 l2;
           L.index (L.append l1 l2) j == (if j < L.length l1 then L.index l1 j else L.index l2 (j - L.length l1)))
  = L.append_length l1 l2;
    match l1 with [] -> () | _ :: t -> if j = 0 then () else index_append t l2 (j - 1)

let rec mem_range (x i n: nat)
  : Lemma (ensures L.mem x (range_from i n) == (i <= x && x < n)) (decreases (if i >= n then 0 else n - i))
  = if i >= n then () else mem_range x (i + 1) n

let mem_blocks_below (x c: nat) : Lemma (L.mem x (blocks_below c) ==> x < c) =
  L.mem_filter is_block (range_from 0 c) x; mem_range x 0 c

let rec idx_of_append (x: nat) (l1 l2: list nat)
  : Lemma (idx_of x (L.append l1 l2) == (if L.mem x l1 then idx_of x l1 else L.length l1 + idx_of x l2))
  = match l1 with [] -> () | _ :: t -> idx_of_append x t l2

let rec idx_of_last (x: nat) (l: list nat)
  : Lemma (requires not (L.mem x l)) (ensures idx_of x (L.append l [x]) == L.length l)
  = match l with [] -> () | _ :: t -> idx_of_last x t

let rec idx_of_mem (x: nat) (l: list nat) : Lemma (requires L.mem x l) (ensures idx_of x l < L.length l) =
  match l with _ :: t -> if L.hd l = x then () else idx_of_mem x t

/// A block column's index among the block columns is the number of block columns below it.
let rec idx_block (c n: nat)
  : Lemma (requires is_block c /\ c < n)
          (ensures idx_of c (blocks_below n) == L.length (blocks_below c) /\ L.mem c (blocks_below n))
          (decreases n)
  = blocks_below_snoc (n - 1);
    if n = c + 1 then begin
      mem_blocks_below c c;
      idx_of_last c (blocks_below c);
      L.append_mem (blocks_below c) [c] c
    end else begin
      idx_block c (n - 1);
      idx_of_append c (blocks_below (n - 1)) (if is_block (n - 1) then [n - 1] else []);
      L.append_mem (blocks_below (n - 1)) (if is_block (n - 1) then [n - 1] else []) c
    end

/// Every column below 66 has a block.
let rec blocks_low (c: nat)
  : Lemma (requires c <= 66) (ensures L.length (blocks_below c) == c)
  = if c = 0 then ()
    else begin
      blocks_below_snoc (c - 1);
      keccak_slot_closed (c - 1);
      blocks_low (c - 1);
      L.append_length (blocks_below (c - 1)) [c - 1]
    end

let rec length_map (l: list nat) (f: nat -> nat) : Lemma (L.length (L.map f l) == L.length l) =
  match l with [] -> () | _ :: t -> length_map t f

let rec index_map (l: list nat) (f: nat -> nat) (j: nat { j < L.length l })
  : Lemma (length_map l f; L.index (L.map f l) j == f (L.index l j))
  = length_map l f; match l with _ :: t -> if j = 0 then () else index_map t f (j - 1)

let block_sizes_index (kappas: Seq.seq nat) (j: nat { j < L.length (block_cols kappas) })
  : Lemma (Seq.length (block_sizes kappas) == L.length (block_cols kappas) /\
           Seq.index (block_sizes kappas) j == size_of kappas (L.index (block_cols kappas) j))
  = length_map (block_cols kappas) (size_of kappas);
    index_map (block_cols kappas) (size_of kappas) j

/// Every offset is at most the total.
let all_le (o: Seq.seq nat) (r: nat) : prop = forall (i: nat). i < Seq.length o ==> Seq.index o i <= r

let place_le (sizes: Seq.seq nat) (o: Seq.seq nat) (r: nat) (h: nat)
  : Lemma (requires all_le o r) (ensures all_le (fst (place sizes (o, r) h)) (snd (place sizes (o, r) h)))
  = let aux (i: nat) : Lemma (i < Seq.length o ==> Seq.index (fst (place sizes (o, r) h)) i <= snd (place sizes (o, r) h)) =
      if i < Seq.length o && h < Seq.length o && i <> h then Seq.lemma_index_upd2 o h r i
    in
    if h < Seq.length o then FStar.Classical.forall_intro (Seq.lemma_index_upd1 o h);
    FStar.Classical.forall_intro aux

let rec fold_place_le (sizes: Seq.seq nat) (o: Seq.seq nat) (r: nat) (l: list nat)
  : Lemma (requires all_le o r)
          (ensures all_le (fst (L.fold_left (place sizes) (o, r) l)) (snd (L.fold_left (place sizes) (o, r) l)))
          (decreases l)
  = match l with
    | [] -> ()
    | h :: t ->
      place_le sizes o r h;
      fold_place_le sizes (fst (place sizes (o, r) h)) (snd (place sizes (o, r) h)) t

let stack_offsets_le (sizes: Seq.seq nat) (top: nat) (i: nat)
  : Lemma (requires (forall (j: nat). j < Seq.length sizes ==> Seq.index sizes j <= top) /\ i < Seq.length sizes)
          (ensures (let o = fst (stack_offsets sizes) in
                    Seq.length o == Seq.length sizes /\
                    Seq.index o i + Seq.length sizes <= Seq.length sizes * pow2 (top + 1)))
  = let n = Seq.length sizes in
    enum_is_order sizes top;
    fold_place_le sizes (Seq.create n 0) 0 (enum_below sizes n (top + 1));
    fold_place sizes (Seq.create n 0) 0 (enum_below sizes n (top + 1));
    weight_enum sizes n (top + 1)
