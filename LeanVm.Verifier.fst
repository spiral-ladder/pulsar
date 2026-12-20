module LeanVm.Verifier

/// Verification of one execution proof: the walk of `crates/verifier/src/lib.rs` at c5ee9d239, from the announced
/// sizes to the stacked opening's terminal check.
///
/// All scratch lives in four arenas, one per element type, sliced at constant offsets; disjointness of the slices then
/// follows from `loc_disjoint_gsub_buffer`.

module B = LowStar.Buffer
module HS = FStar.HyperStack
module ST = FStar.HyperStack.ST
module U8 = FStar.UInt8
module U32 = FStar.UInt32
module U64 = FStar.UInt64
module Cast = FStar.Int.Cast

open FStar.HyperStack.ST
open LowStar.BufferOps
open FStar.Mul
open LeanVm.Field
open LeanVm.Transcript

// E arena: WHIR's, the bus's, the Keccak reduction's, the bytecode evaluation's eq tables and multilinear tables, the
// ring switch's coefficients, challenges, scratch and Frobenius scratch, then the stack claims' points, values and
// scales, the announced sizes, the root's halves, the public point, the ring switch's point, and spare.
inline_for_extraction noextract let ea_len = 64768ul
inline_for_extraction noextract let e_we = 0ul
inline_for_extraction noextract let e_be = 3100ul
inline_for_extraction noextract let e_ke = 3800ul
inline_for_extraction noextract let e_low = 12800ul
inline_for_extraction noextract let e_high = 29184ul
inline_for_extraction noextract let e_btables = 45568ul
inline_for_extraction noextract let e_coeffs = 46976ul
inline_for_extraction noextract let e_ring_ch = 47040ul
inline_for_extraction noextract let e_ring_scratch = 47056ul
inline_for_extraction noextract let e_frob = 47120ul
inline_for_extraction noextract let e_points = 47184ul
inline_for_extraction noextract let e_values = 63568ul
inline_for_extraction noextract let e_scales = 64080ul
inline_for_extraction noextract let e_announced = 64592ul
inline_for_extraction noextract let e_halves = 64600ul
inline_for_extraction noextract let e_public = 64602ul
inline_for_extraction noextract let e_in_point = 64634ul
// U64 arena: the transcript, WHIR's, the bus layouts, the stack offsets, the placements' indices, the announced rows,
// the stack claims' indices.
inline_for_extraction noextract let ua_len = 2992ul
inline_for_extraction noextract let u_ts = 0ul
inline_for_extraction noextract let u_wu = 44ul
inline_for_extraction noextract let u_bu = 1831ul
inline_for_extraction noextract let u_offsets = 2155ul
inline_for_extraction noextract let u_index = 2313ul
inline_for_extraction noextract let u_rows = 2471ul
inline_for_extraction noextract let u_claim_index = 2477ul
// U32 arena: WHIR's, the table heights, the placements' sizes, the stack claims' sizes.
inline_for_extraction noextract let ia_len = 712ul
inline_for_extraction noextract let i_wc = 0ul
inline_for_extraction noextract let i_heights = 32ul
inline_for_extraction noextract let i_vars = 38ul
inline_for_extraction noextract let i_claim_vars = 196ul
// Byte arena: WHIR's, the placements' committed flags, the commitment's root.
inline_for_extraction noextract let ba_len = 288ul
inline_for_extraction noextract let b_wb = 0ul
inline_for_extraction noextract let b_committed = 96ul
inline_for_extraction noextract let b_root = 254ul

/// The most stack claims: the ring switch's, every committed column's, the OOD sample's, below the Rust's cap of 512.
inline_for_extraction noextract let max_claims = 512ul

noeq type ctx = {
  ea: B.lbuffer e 64768;
  ua: B.lbuffer U64.t 2992;
  ia: B.lbuffer U32.t 712;
  ba: B.lbuffer U8.t 288;
}

let ctx_loc (c: ctx) : GTot B.loc =
  B.loc_union (B.loc_union (B.loc_buffer c.ea) (B.loc_buffer c.ua)) (B.loc_union (B.loc_buffer c.ia) (B.loc_buffer c.ba))

let ctx_inv (h: HS.mem) (p: proof) (c: ctx) =
  proof_live h p /\ B.live h c.ea /\ B.live h c.ua /\ B.live h c.ia /\ B.live h c.ba /\
  B.all_disjoint [B.loc_buffer c.ea; B.loc_buffer c.ua; B.loc_buffer c.ia; B.loc_buffer c.ba] /\
  B.loc_disjoint (ctx_loc c) (LeanVm.Whir.proof_loc p)

let ctx_frame (p: proof) (c: ctx) (h0 h1: HS.mem) : Lemma
  (requires ctx_inv h0 p c /\ B.modifies (ctx_loc c) h0 h1)
  (ensures ctx_inv h1 p c)
=
  ()

inline_for_extraction noextract
let ts_of (c: ctx) : Stack transcript
  (requires fun h -> B.live h c.ua)
  (ensures fun h0 r h1 -> h0 == h1 /\ r == B.gsub c.ua u_ts 44ul)
=
  B.sub c.ua u_ts 44ul

/// The shape a proof announces, once checked.
type shape = {
  sstatus: status;
  log_memory: U32.t;
  log_bytecode: U32.t;
  log_inv_rate: U32.t;
  stack_log: U32.t;
}

inline_for_extraction noextract
let shape_fail (st: status) : shape = { sstatus = st; log_memory = 0ul; log_bytecode = 0ul; log_inv_rate = 0ul; stack_log = 0ul }

#push-options "--z3rlimit 80 --split_queries always"

let rec high_limbs_zero (a: B.lbuffer e 8) (i: U32.t{U32.v i <= 8}) : Stack bool
  (requires fun h -> B.live h a)
  (ensures fun h0 _ h1 -> h0 == h1)
  (decreases (8 - U32.v i))
=
  if i = 8ul then true else if (a.(i)).c1 <> 0uL then false else high_limbs_zero a (U32.add i 1ul)

let store_rows (c: ctx) (a: B.lbuffer e 8) : Stack unit
  (requires fun h -> B.live h c.ua /\ B.live h a /\ B.disjoint c.ua a)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer c.ua) h0 h1)
=
  let h0 = ST.get () in
  C.Loops.for 0ul 6ul (fun h _ -> B.live h c.ua /\ B.live h a /\ B.modifies (B.loc_buffer c.ua) h0 h) (fun i ->
    c.ua.(U32.add u_rows i) <- (a.(U32.add i 1ul)).c0)

/// The memory's log size, each table's row count and the PCS's log inverse rate, as eight scalars with zero high
/// limbs; then the layout they give.
let read_shape (p: proof) (c: ctx) (bytecode_len: U32.t) : Stack shape
  (requires fun h -> ctx_inv h p c)
  (ensures fun h0 r h1 -> B.modifies (ctx_loc c) h0 h1 /\ ctx_inv h1 p c /\
    (r.sstatus = Success ==> 16 <= U32.v r.stack_log /\ U32.v r.stack_log <= 30 /\ U32.v r.log_memory <= 30 /\
      U32.v r.log_bytecode <= 30 /\ 1 <= U32.v r.log_inv_rate /\ U32.v r.log_inv_rate <= 4))
=
  let h0 = ST.get () in
  let ts = ts_of c in
  let announced = B.sub c.ea e_announced 8ul in
  let st = next_scalars ts p 8ul announced in
  let h1 = ST.get () in
  ctx_frame p c h0 h1;
  if st <> Success then shape_fail st
  else if not (high_limbs_zero announced 0ul) then shape_fail AnnouncedHighLimb
  else begin
    let log_memory = (announced.(0ul)).c0 in
    let rate = (announced.(7ul)).c0 in
    if U64.lt rate 1uL || U64.gt rate 4uL then shape_fail PcsInverseRate
    else begin
      store_rows c announced;
      let log_bytecode = log2_strict (Cast.uint32_to_uint64 bytecode_len) in
      let h2 = ST.get () in
      ctx_frame p c h1 h2;
      if log_bytecode.ustatus <> Success then shape_fail log_bytecode.ustatus
      else begin
        let heights = B.sub c.ia i_heights 6ul in
        let st = LeanVm.Layout.table_heights log_bytecode.uvalue log_memory (B.sub c.ua u_rows 6ul) heights in
        let h3 = ST.get () in
        ctx_frame p c h2 h3;
        if st <> Success then shape_fail st
        else if U64.gt log_memory 30uL || U32.gt log_bytecode.uvalue 34ul || U32.lt log_bytecode.uvalue 4ul
        then shape_fail AnnouncedTableSizes
        else begin
          let log_memory = Cast.uint64_to_uint32 log_memory in
          let log_bytecode = U32.sub log_bytecode.uvalue 4ul in
          let pl = { LeanVm.Layout.committed = B.sub c.ba b_committed 158ul; LeanVm.Layout.variables = B.sub c.ia i_vars 158ul;
            LeanVm.Layout.index = B.sub c.ua u_index 158ul } in
          let stack_log = LeanVm.Layout.build_placements log_memory log_bytecode heights (B.sub c.ua u_offsets 158ul) pl in
          let h4 = ST.get () in
          ctx_frame p c h3 h4;
          if U32.lt stack_log 16ul || U32.gt stack_log 30ul then shape_fail CommittedSize
          else { sstatus = Success; log_memory = log_memory; log_bytecode = log_bytecode;
            log_inv_rate = Cast.uint64_to_uint32 rate; stack_log = stack_log }
        end
      end
    end
  end

#pop-options

#push-options "--z3rlimit 80 --split_queries always"

/// The OOD sample's slot until the claims are counted.
inline_for_extraction noextract let ood_slot = 511ul

let set_claim (c: ctx) (slot: U32.t{U32.v slot < 512}) (variables: U32.t) (index: U64.t) (value: e) : Stack unit
  (requires fun h -> B.live h c.ea /\ B.live h c.ua /\ B.live h c.ia)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_union (B.loc_buffer c.ea) (B.loc_union (B.loc_buffer c.ua) (B.loc_buffer c.ia))) h0 h1)
=
  c.ea.(U32.add e_values slot) <- value;
  c.ua.(U32.add u_claim_index slot) <- index;
  c.ia.(U32.add i_claim_vars slot) <- variables

/// The commitment's root, then its OOD sample: a grind, a point of the stack's variables, the committed multilinear
/// there. The sample waits in slot 511.
let read_commitment (p: proof) (c: ctx) (stack_log: U32.t{U32.v stack_log <= 30}) : Stack status
  (requires fun h -> ctx_inv h p c)
  (ensures fun h0 _ h1 -> B.modifies (ctx_loc c) h0 h1 /\ ctx_inv h1 p c)
=
  let h0 = ST.get () in
  let ts = ts_of c in
  let halves = B.sub c.ea e_halves 2ul in
  let st = next_scalars ts p 2ul halves in
  if st <> Success then st
  else begin
    LeanVm.Whir.store_root halves (B.sub c.ba b_root 32ul);
    let st = grind_check ts p LeanVm.Whir.ood_grinding_bits in
    if st <> Success then st
    else begin
      samples ts stack_log (B.sub c.ea (U32.add e_points (U32.mul 32ul ood_slot)) (FStar.Ghost.hide stack_log));
      let value = next_scalar ts p in
      let h1 = ST.get () in
      ctx_frame p c h0 h1;
      if value.status <> Success then value.status
      else begin
        set_claim c ood_slot stack_log 0uL value.value;
        let h2 = ST.get () in
        ctx_frame p c h1 h2;
        Success
      end
    end
  end

/// A column's claim, at `point` of `len` coordinates: appended at `slot` when the column is committed, its placement's
/// size the point's length. Returns the next slot.
let add_column_claim (c: ctx) (slot: U32.t{U32.v slot < 511}) (column: U32.t{U32.v column < 158}) (len: U32.t{U32.v len <= 32})
  (point: B.lbuffer e (U32.v len)) (value: e)
: Stack result_u32
  (requires fun h -> B.live h c.ea /\ B.live h c.ua /\ B.live h c.ia /\ B.live h c.ba /\ B.live h point /\
    B.all_disjoint [B.loc_buffer c.ua; B.loc_buffer c.ia; B.loc_buffer c.ba; B.loc_buffer c.ea] /\
    B.loc_disjoint (B.loc_buffer point) (B.loc_buffer (B.gsub c.ea (U32.add e_points (U32.mul 32ul slot)) 32ul)))
  (ensures fun h0 r h1 -> B.modifies (B.loc_union (B.loc_buffer c.ea) (B.loc_union (B.loc_buffer c.ua) (B.loc_buffer c.ia))) h0 h1 /\
    (r.ustatus = Success ==> U32.v r.uvalue <= U32.v slot + 1))
=
  let committed = c.ba.(U32.add b_committed column) in
  if committed = 0uy then { ustatus = Success; uvalue = slot }
  else begin
    let variables = c.ia.(U32.add i_vars column) in
    let index = c.ua.(U32.add u_index column) in
    if variables <> len then { ustatus = CommittedSize; uvalue = 0ul }
    else begin
      B.blit point 0ul (B.sub c.ea (U32.add e_points (U32.mul 32ul slot)) 32ul) 0ul len;
      set_claim c slot variables index value;
      { ustatus = Success; uvalue = U32.add slot 1ul }
    end
  end

#pop-options

#push-options "--z3rlimit 120 --split_queries always"

/// The program: its stacked words, which the bus's bytecode check evaluates.
noeq type program = {
  len: U32.t;
  words: B.buffer U64.t;
}

let program_ok (h: HS.mem) (p: proof) (c: ctx) (prog: program) =
  U32.v prog.len <= 0x10000000 /\ B.live h prog.words /\ B.length prog.words == U32.v prog.len /\
  not (B.g_is_null prog.words) /\ B.loc_disjoint (B.loc_buffer prog.words) (ctx_loc c)

inline_for_extraction noextract
let be_of (c: ctx) : Stack LeanVm.Bus.be_t
  (requires fun h -> B.live h c.ea)
  (ensures fun h0 r h1 -> h0 == h1 /\ r == B.gsub c.ea e_be 700ul)
=
  B.sub c.ea e_be 700ul

/// The bus: its GKR, the framework columns, the bytecode's share and check, then what each table owes each tree.
/// Returns the GKR's depth.
let run_bus (p: proof) (c: ctx) (prog: program) (sh: shape{sh.sstatus = Success /\ U32.v sh.log_bytecode <= 30})
: Stack result_u32
  (requires fun h -> ctx_inv h p c /\ program_ok h p c prog)
  (ensures fun h0 r h1 -> B.modifies (ctx_loc c) h0 h1 /\ ctx_inv h1 p c /\
    (r.ustatus = Success ==> U32.v r.uvalue <= 63 /\ U32.v sh.log_memory <= U32.v r.uvalue /\
      U32.v sh.log_bytecode <= U32.v r.uvalue))
=
  let h0 = ST.get () in
  let ts = ts_of c in
  let be = be_of c in
  let bu = B.sub c.ua u_bu 324ul in
  let heights = B.sub c.ia i_heights 6ul in
  let r = LeanVm.Bus.bus_begin ts p be bu heights sh.log_memory sh.log_bytecode in
  let h1 = ST.get () in
  ctx_frame p c h0 h1;
  if r.ustatus <> Success then r
  else begin
    let depth = r.uvalue in
    let st = LeanVm.Bus.bus_columns ts p be in
    let h2 = ST.get () in
    ctx_frame p c h1 h2;
    if st <> Success then { ustatus = st; uvalue = 0ul }
    else begin
      let bc = { LeanVm.Bus.len = prog.len; LeanVm.Bus.words = prog.words; LeanVm.Bus.low_w = B.sub c.ea e_low 16384ul;
        LeanVm.Bus.high_w = B.sub c.ea e_high 16384ul; LeanVm.Bus.tables = B.sub c.ea e_btables 1408ul } in
      let st = LeanVm.Bus.bus_bytecode ts p be bc sh.log_bytecode depth in
      let h3 = ST.get () in
      ctx_frame p c h2 h3;
      if st <> Success then { ustatus = st; uvalue = 0ul }
      else begin
        LeanVm.Bus.bus_finish be bu heights (B.sub c.ua u_rows 6ul) sh.log_memory sh.log_bytecode depth;
        let h4 = ST.get () in
        ctx_frame p c h3 h4;
        r
      end
    end
  end

#pop-options

#push-options "--z3rlimit 120 --split_queries always"

module BUS = LeanVm.Bus

let claims_loc (c: ctx) : GTot B.loc = B.loc_union (B.loc_buffer c.ea) (B.loc_union (B.loc_buffer c.ua) (B.loc_buffer c.ia))

/// The framework blocks' committed columns at zeta's prefixes: the memory image, the memory's final count, the
/// bytecode's final count.
let bus_claims (c: ctx) (log_memory log_bytecode: U32.t{U32.v log_memory <= 30 /\ U32.v log_bytecode <= 30}) : Stack result_u32
  (requires fun h -> B.live h c.ea /\ B.live h c.ua /\ B.live h c.ia /\ B.live h c.ba /\
    B.all_disjoint [B.loc_buffer c.ua; B.loc_buffer c.ia; B.loc_buffer c.ba; B.loc_buffer c.ea])
  (ensures fun h0 r h1 -> B.modifies (claims_loc c) h0 h1 /\ (r.ustatus = Success ==> U32.v r.uvalue <= 5))
=
  let be = be_of c in
  let memory_low = B.sub be BUS.o_zeta (FStar.Ghost.hide log_memory) in
  let s = add_column_claim c 1ul 0ul log_memory memory_low be.(BUS.o_memory) in
  if s.ustatus <> Success then s
  else begin
    let s = add_column_claim c s.uvalue 1ul log_memory memory_low be.(U32.add BUS.o_memory 1ul) in
    if s.ustatus <> Success then s
    else begin
      let s = add_column_claim c s.uvalue 2ul log_memory memory_low be.(BUS.o_memory_final) in
      if s.ustatus <> Success then s
      else add_column_claim c s.uvalue 3ul log_bytecode (B.sub be BUS.o_zeta (FStar.Ghost.hide log_bytecode))
        be.(BUS.o_bytecode_final)
    end
  end

/// xi's powers, then the batched table sumcheck at the bus point: the target is what the trees' leaf claims derive.
let run_tables (p: proof) (c: ctx) (depth: U32.t) : Stack status
  (requires fun h -> ctx_inv h p c)
  (ensures fun h0 _ h1 -> B.modifies (ctx_loc c) h0 h1 /\ ctx_inv h1 p c)
=
  let h0 = ST.get () in
  let ts = ts_of c in
  let be = be_of c in
  let st = grind_check ts p (grinding_bits 4uL) in
  if st <> Success then st
  else begin
    let xi = sample ts in
    LeanVm.Multilinear.powers xi 5ul (B.sub be BUS.o_xi 5ul);
    let target = e_add (e_mul be.(U32.add BUS.o_xi 2ul) be.(BUS.o_totals))
      (e_add (e_mul be.(U32.add BUS.o_xi 3ul) be.(U32.add BUS.o_totals 1ul))
        (e_mul be.(U32.add BUS.o_xi 4ul) be.(U32.add BUS.o_totals 2ul))) in
    let h1 = ST.get () in
    ctx_frame p c h0 h1;
    let st = BUS.table_sumcheck ts p be (B.sub c.ia i_heights 6ul) depth target in
    let h2 = ST.get () in
    ctx_frame p c h1 h2;
    st
  end

let rec table_claims_from (c: ctx) (t: U32.t{U32.v t < 6}) (k: U32.t) (slot: U32.t{U32.v slot < 511}) : Stack result_u32
  (requires fun h -> B.live h c.ea /\ B.live h c.ua /\ B.live h c.ia /\ B.live h c.ba /\
    B.all_disjoint [B.loc_buffer c.ua; B.loc_buffer c.ia; B.loc_buffer c.ba; B.loc_buffer c.ea])
  (ensures fun h0 r h1 -> B.modifies (claims_loc c) h0 h1 /\ (r.ustatus = Success ==> U32.v r.uvalue < 511))
  (decreases (if U32.v k < 92 then 92 - U32.v k else 0))
=
  let width = BUS.table_width t in
  let base = BUS.table_base t in
  if U32.gte k width || U32.gte k 92ul then { ustatus = Success; uvalue = slot }
  else begin
    let height = c.ia.(U32.add i_heights t) in
    let column = U32.add (U32.add 5ul base) k in
    if U32.gt height 30ul || U32.gte column 158ul || U32.gt (U32.add base k) 152ul || U32.gte slot 510ul then
      { ustatus = AnnouncedTableSizes; uvalue = 0ul }
    else begin
      let be = be_of c in
      let value = be.(U32.add BUS.o_evaluations (U32.add base k)) in
      let s = add_column_claim c slot column height (B.sub be BUS.o_table_point (FStar.Ghost.hide height)) value in
      if s.ustatus <> Success then s else table_claims_from c t (U32.add k 1ul) s.uvalue
    end
  end

let rec table_claims (c: ctx) (t: U32.t{U32.v t <= 6}) (slot: U32.t{U32.v slot < 511}) : Stack result_u32
  (requires fun h -> B.live h c.ea /\ B.live h c.ua /\ B.live h c.ia /\ B.live h c.ba /\
    B.all_disjoint [B.loc_buffer c.ua; B.loc_buffer c.ia; B.loc_buffer c.ba; B.loc_buffer c.ea])
  (ensures fun h0 r h1 -> B.modifies (claims_loc c) h0 h1 /\ (r.ustatus = Success ==> U32.v r.uvalue < 511))
  (decreases (6 - U32.v t))
=
  if t = 6ul then { ustatus = Success; uvalue = slot }
  else begin
    let s = table_claims_from c t 0ul slot in
    if s.ustatus <> Success then s else table_claims c (U32.add t 1ul) s.uvalue
  end

#pop-options

#push-options "--z3rlimit 120 --split_queries always"

module KG = LeanVm.KeccakGkr

/// The public input binds the memory: each limb's claim is that limb's public line at a challenge, which the verifier
/// evaluates itself, so the prover sends nothing.
let public_point (c: ctx) (challenge: e) : Stack unit
  (requires fun h -> B.live h c.ea)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer c.ea) h0 h1)
=
  B.fill (B.sub c.ea e_public 32ul) zero 32ul;
  c.ea.(e_public) <- challenge

let public_claims (p: proof) (c: ctx) (public_input: B.lbuffer U8.t 32) (log_memory: U32.t{1 <= U32.v log_memory /\ U32.v log_memory <= 30})
  (slot: U32.t{U32.v slot < 509})
: Stack result_u32
  (requires fun h -> ctx_inv h p c /\ B.live h public_input /\ B.loc_disjoint (B.loc_buffer public_input) (ctx_loc c))
  (ensures fun h0 r h1 -> B.modifies (ctx_loc c) h0 h1 /\ ctx_inv h1 p c /\ (r.ustatus = Success ==> U32.v r.uvalue < 511))
=
  let h0 = ST.get () in
  let challenge = sample (ts_of c) in
  let h1 = ST.get () in
  ctx_frame p c h0 h1;
  public_point c challenge;
  let h2 = ST.get () in
  ctx_frame p c h1 h2;
  let w0 = LowStar.Endianness.load64_le_i public_input 0ul in
  let w1 = LowStar.Endianness.load64_le_i public_input 8ul in
  let w2 = LowStar.Endianness.load64_le_i public_input 16ul in
  let w3 = LowStar.Endianness.load64_le_i public_input 24ul in
  // A two-entry multilinear `[low, high]` at `r` is `low + r (low + high)`.
  let v0 = e_add (e_of_k w0) (e_mul_k challenge (U64.logxor w0 w2)) in
  let v1 = e_add (e_of_k w1) (e_mul_k challenge (U64.logxor w1 w3)) in
  let s = add_column_claim c slot 0ul log_memory (B.sub c.ea e_public (FStar.Ghost.hide log_memory)) v0 in
  let h3 = ST.get () in
  ctx_frame p c h2 h3;
  if s.ustatus <> Success then s
  else begin
    let s = add_column_claim c s.uvalue 1ul log_memory (B.sub c.ea e_public (FStar.Ghost.hide log_memory)) v1 in
    let h4 = ST.get () in
    ctx_frame p c h3 h4;
    s
  end

inline_for_extraction noextract
let ke_of (c: ctx) : Stack KG.ke_t
  (requires fun h -> B.live h c.ea)
  (ensures fun h0 r h1 -> h0 == h1 /\ r == B.gsub c.ea e_ke 9000ul)
=
  B.sub c.ea e_ke 9000ul

/// The KECCAK table's point and output lanes into the reduction's arena.
let keccak_inputs (c: ctx) (log_steps: U32.t{U32.v log_steps <= 30}) : Stack unit
  (requires fun h -> B.live h c.ea)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer c.ea) h0 h1)
=
  let be = be_of c in
  let ke = ke_of c in
  B.blit (B.sub be BUS.o_table_point 32ul) 0ul (B.sub ke KG.k_out_point 38ul) 0ul log_steps;
  // The KECCAK table's columns start after 61 others; its output lanes after its 40 head and input columns.
  B.blit (B.sub be BUS.o_evaluations 153ul) 101ul (B.sub ke KG.k_slices 64ul) 0ul 25ul

/// The Keccak reduction from the KECCAK table's output claims, then the committed outputs' claim on q_keccak.
let run_keccak (p: proof) (c: ctx) (slot: U32.t{U32.v slot < 510}) : Stack result_u32
  (requires fun h -> ctx_inv h p c)
  (ensures fun h0 r h1 -> B.modifies (ctx_loc c) h0 h1 /\ ctx_inv h1 p c /\ (r.ustatus = Success ==> U32.v r.uvalue < 511))
=
  let h0 = ST.get () in
  let log_steps = c.ia.(U32.add i_heights 5ul) in
  if U32.lt log_steps 4ul || U32.gt log_steps 26ul then { ustatus = AnnouncedTableSizes; uvalue = 0ul }
  else begin
    keccak_inputs c log_steps;
    let h1 = ST.get () in
    ctx_frame p c h0 h1;
    let ke = ke_of c in
    let st = KG.verify_keccak (ts_of c) p ke log_steps in
    let h2 = ST.get () in
    ctx_frame p c h1 h2;
    if st <> Success then { ustatus = st; uvalue = 0ul }
    else begin
      let word = c.ea.(U32.add e_ke KG.k_word) in
      let s = add_column_claim c slot 4ul (U32.add log_steps 6ul)
        (B.sub c.ea (U32.add e_ke KG.k_out_point) (FStar.Ghost.hide (U32.add log_steps 6ul))) word in
      let h3 = ST.get () in
      ctx_frame p c h2 h3;
      s
    end
  end

/// Ring switching on the reduction's 64 slices: the target becomes slot 0's value, its point the ring point, and its
/// weight `q_keccak`'s selector times `W` at the point.
let run_ring (p: proof) (c: ctx) : Stack status
  (requires fun h -> ctx_inv h p c)
  (ensures fun h0 _ h1 -> B.modifies (ctx_loc c) h0 h1 /\ ctx_inv h1 p c)
=
  let h0 = ST.get () in
  let ke = ke_of c in
  let r = LeanVm.RingSwitch.ring_switch (ts_of c) p (B.sub ke KG.k_slices 64ul) (B.sub c.ea e_coeffs 64ul)
    (B.sub c.ea e_ring_ch 16ul) (B.sub c.ea e_ring_scratch 64ul) in
  let h1 = ST.get () in
  ctx_frame p c h0 h1;
  if r.status <> Success then r.status
  else begin
    B.blit (B.sub ke KG.k_in_point 38ul) 0ul (B.sub c.ea e_in_point 32ul) 0ul 32ul;
    let variables = c.ia.(U32.add i_vars 4ul) in
    let index = c.ua.(U32.add u_index 4ul) in
    set_claim c 0ul variables index r.value;
    let h2 = ST.get () in
    ctx_frame p c h1 h2;
    Success
  end

#pop-options

#push-options "--z3rlimit 120 --split_queries always"

/// The OOD sample's claim, last of the batch: from slot 511 to `slot`.
let ood_last (c: ctx) (slot: U32.t{U32.v slot < 511}) (stack_log: U32.t{U32.v stack_log <= 30}) : Stack unit
  (requires fun h -> B.live h c.ea /\ B.live h c.ua /\ B.live h c.ia)
  (ensures fun h0 _ h1 -> B.modifies (claims_loc c) h0 h1)
=
  B.blit (B.sub c.ea (U32.add e_points (U32.mul 32ul ood_slot)) 32ul) 0ul
    (B.sub c.ea (U32.add e_points (U32.mul 32ul slot)) 32ul) 0ul stack_log;
  let value = c.ea.(U32.add e_values ood_slot) in
  set_claim c slot stack_log 0uL value

let rec basis_from (c: ctx) (stack_log: U32.t{16 <= U32.v stack_log /\ U32.v stack_log <= 30}) (n: U32.t{U32.v n <= 512})
  (i: U32.t{1 <= U32.v i /\ U32.v i <= U32.v n}) (sum: e)
: Stack e
  (requires fun h -> B.live h c.ea /\ B.live h c.ua /\ B.live h c.ia)
  (ensures fun h0 _ h1 -> h0 == h1)
  (decreases (U32.v n - U32.v i))
=
  if U32.gte i n then sum
  else begin
    let variables = c.ia.(U32.add i_claim_vars i) in
    let index = c.ua.(U32.add u_claim_index i) in
    let scale = c.ea.(U32.add e_scales i) in
    let x = B.sub c.ea (U32.add e_we LeanVm.Whir.o_basis_point) (FStar.Ghost.hide stack_log) in
    let weight =
      if U32.gt variables stack_log then zero
      else e_mul
        (LeanVm.Multilinear.eq_eval variables (B.sub c.ea (U32.add e_points (U32.mul 32ul i)) (FStar.Ghost.hide variables))
          (B.sub c.ea (U32.add e_we LeanVm.Whir.o_basis_point) (FStar.Ghost.hide variables)))
        (LeanVm.Layout.eq_above stack_log x variables index)
    in
    basis_from c stack_log n (U32.add i 1ul) (e_add sum (e_mul scale weight))
  end

/// The batched weight at the basis point: the ring switch's, `q_keccak`'s selector times `W`, then every other
/// claim's eq weight on the stack, each at its power of the batching challenge.
let evaluate_basis (c: ctx) (stack_log: U32.t{16 <= U32.v stack_log /\ U32.v stack_log <= 30}) (n: U32.t{1 <= U32.v n /\ U32.v n <= 512})
: Stack e
  (requires fun h -> B.live h c.ea /\ B.live h c.ua /\ B.live h c.ia)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer c.ea) h0 h1)
=
  let variables = c.ia.(i_claim_vars) in
  let index = c.ua.(u_claim_index) in
  let scale = c.ea.(e_scales) in
  let ring =
    if U32.gt variables stack_log then zero
    else begin
      let x = B.sub c.ea (U32.add e_we LeanVm.Whir.o_basis_point) (FStar.Ghost.hide stack_log) in
      let above = LeanVm.Layout.eq_above stack_log x variables index in
      let w = LeanVm.RingSwitch.ring_weight variables (B.sub c.ea e_in_point (FStar.Ghost.hide variables))
        (B.sub c.ea (U32.add e_we LeanVm.Whir.o_basis_point) (FStar.Ghost.hide variables)) (B.sub c.ea e_coeffs 64ul)
        (B.sub c.ea e_frob (FStar.Ghost.hide variables)) in
      e_mul above w
    end
  in
  basis_from c stack_log n 1ul (e_mul scale ring)

/// Every claim on the committed stack in one opening: the same powers of one challenge batch the values into the
/// target and the weights into the basis WHIR evaluates at its terminal point.
let stacked_opening (p: proof) (c: ctx) (stack_log: U32.t{16 <= U32.v stack_log /\ U32.v stack_log <= 30})
  (log_inv_rate: U32.t) (n: U32.t{1 <= U32.v n /\ U32.v n <= 512})
: Stack status
  (requires fun h -> ctx_inv h p c)
  (ensures fun h0 _ h1 -> B.modifies (ctx_loc c) h0 h1 /\ ctx_inv h1 p c)
=
  let h0 = ST.get () in
  let ts = ts_of c in
  assert (B.loc_includes (ctx_loc c) (B.loc_buffer c.ea));
  assert (B.loc_includes (ctx_loc c) (B.loc_buffer ts));
  let scale = sample ts in
  LeanVm.Multilinear.powers scale n (B.sub c.ea e_scales (FStar.Ghost.hide n));
  let target = LeanVm.Multilinear.dot n (B.sub c.ea e_scales (FStar.Ghost.hide n)) (B.sub c.ea e_values (FStar.Ghost.hide n)) in
  let h1 = ST.get () in
  ctx_frame p c h0 h1;
  let s = { LeanVm.Whir.we = B.sub c.ea e_we 3100ul; LeanVm.Whir.wu = B.sub c.ua u_wu 1787ul;
    LeanVm.Whir.wc = B.sub c.ia i_wc 32ul; LeanVm.Whir.wb = B.sub c.ba b_wb 96ul } in
  assert (B.disjoint (B.gsub c.ba b_root 32ul) s.LeanVm.Whir.wb);
  assert (ts_inv h1 ts p);
  assert (B.all_disjoint [B.loc_buffer ts; B.loc_buffer s.LeanVm.Whir.we; B.loc_buffer s.LeanVm.Whir.wu;
    B.loc_buffer s.LeanVm.Whir.wc; B.loc_buffer s.LeanVm.Whir.wb]);
  assert (B.loc_disjoint (LeanVm.Whir.scratch_loc s) (LeanVm.Whir.proof_loc p));
  assert (B.loc_disjoint (B.loc_buffer ts) (LeanVm.Whir.proof_loc p));
  assert (B.loc_includes (B.loc_buffer c.ua) (B.loc_buffer ts));
  assert (B.loc_includes (B.loc_buffer c.ea) (B.loc_buffer s.LeanVm.Whir.we));
  assert (B.loc_includes (B.loc_buffer c.ua) (B.loc_buffer s.LeanVm.Whir.wu));
  assert (B.loc_includes (B.loc_buffer c.ia) (B.loc_buffer s.LeanVm.Whir.wc));
  assert (B.loc_includes (B.loc_buffer c.ba) (B.loc_buffer s.LeanVm.Whir.wb));
  assert (B.loc_includes (ctx_loc c) (LeanVm.Whir.footprint ts s));
  let w = LeanVm.Whir.verify_whir ts p s stack_log log_inv_rate target (B.sub c.ba b_root 32ul) in
  let h2 = ST.get () in
  ctx_frame p c h1 h2;
  if w.LeanVm.Whir.wstatus <> Success then w.LeanVm.Whir.wstatus
  else if w.LeanVm.Whir.replay_done then Success
  else begin
    let basis = evaluate_basis c stack_log n in
    let h3 = ST.get () in
    ctx_frame p c h2 h3;
    if e_mul (e_add basis w.LeanVm.Whir.wweight) w.LeanVm.Whir.wfolded = w.LeanVm.Whir.wclaim then Success else WhirTerminal
  end

#pop-options

#push-options "--z3rlimit 120 --split_queries always"

/// Where the first half of the walk leaves off: its status, the shape, and the next free claim slot.
type front = {
  fstatus: status;
  fshape: shape;
  fslot: U32.t;
}

inline_for_extraction noextract
let front_fail (st: status) : front = { fstatus = st; fshape = shape_fail st; fslot = 0ul }

/// The walk up to the table claims: the transcript, the shape and layout, the commitment, the bus and its claims, the
/// table sumcheck and its claims.
let verify_front (p: proof) (c: ctx) (prog: program) (fiat_shamir_iv public_input: B.lbuffer U8.t 32) (checked: bool)
: Stack front
  (requires fun h -> ctx_inv h p c /\ program_ok h p c prog /\ B.live h fiat_shamir_iv /\ B.live h public_input /\
    B.loc_disjoint (B.loc_union (B.loc_buffer fiat_shamir_iv) (B.loc_buffer public_input)) (ctx_loc c))
  (ensures fun h0 r h1 -> B.modifies (ctx_loc c) h0 h1 /\ ctx_inv h1 p c /\
    (r.fstatus = Success ==> r.fshape.sstatus = Success /\ U32.v r.fslot < 507 /\
      16 <= U32.v r.fshape.stack_log /\ U32.v r.fshape.stack_log <= 30 /\
      1 <= U32.v r.fshape.log_memory /\ U32.v r.fshape.log_memory <= 30))
=
  let h0 = ST.get () in
  assert (B.loc_includes (ctx_loc c) (B.loc_buffer (B.gsub c.ua u_ts 44ul)));
  assert (B.loc_includes (ctx_loc c) (claims_loc c));
  init (ts_of c) fiat_shamir_iv public_input checked;
  let h1 = ST.get () in
  ctx_frame p c h0 h1;
  let sh = read_shape p c prog.len in
  if sh.sstatus <> Success then front_fail sh.sstatus
  else begin
    let st = read_commitment p c sh.stack_log in
    if st <> Success then front_fail st
    else begin
      let bus = run_bus p c prog sh in
      if bus.ustatus <> Success then front_fail bus.ustatus
      else begin
        let h2 = ST.get () in
        let s = bus_claims c sh.log_memory sh.log_bytecode in
        let h3 = ST.get () in
        ctx_frame p c h2 h3;
        if s.ustatus <> Success then front_fail s.ustatus
        else begin
          let st = run_tables p c bus.uvalue in
          if st <> Success then front_fail st
          else begin
            let h4 = ST.get () in
            let s = table_claims c 0ul s.uvalue in
            let h5 = ST.get () in
            ctx_frame p c h4 h5;
            if s.ustatus <> Success then front_fail s.ustatus
            else if U32.gte s.uvalue 507ul || U32.lt sh.log_memory 1ul then front_fail StackedClaims
            else { fstatus = Success; fshape = sh; fslot = s.uvalue }
          end
        end
      end
    end
  end

/// The walk from the public input on: its claims, the Keccak reduction, the ring switch, the stacked opening and the
/// transcript's end.
let verify_back (p: proof) (c: ctx) (public_input: B.lbuffer U8.t 32) (f: front{f.fstatus = Success /\
  U32.v f.fslot < 507 /\ 16 <= U32.v f.fshape.stack_log /\ U32.v f.fshape.stack_log <= 30 /\
  1 <= U32.v f.fshape.log_memory /\ U32.v f.fshape.log_memory <= 30})
: Stack status
  (requires fun h -> ctx_inv h p c /\ B.live h public_input /\ B.loc_disjoint (B.loc_buffer public_input) (ctx_loc c))
  (ensures fun h0 _ h1 -> B.modifies (ctx_loc c) h0 h1)
=
  assert (B.loc_includes (ctx_loc c) (claims_loc c));
  let sh = f.fshape in
  let s = public_claims p c public_input sh.log_memory f.fslot in
  if s.ustatus <> Success then s.ustatus
  else if U32.gte s.uvalue 509ul then StackedClaims
  else begin
    let s = run_keccak p c s.uvalue in
    if s.ustatus <> Success then s.ustatus
    else begin
      let st = run_ring p c in
      if st <> Success then st
      else begin
        let h0 = ST.get () in
        ood_last c s.uvalue sh.stack_log;
        let h1 = ST.get () in
        ctx_frame p c h0 h1;
        let st = stacked_opening p c sh.stack_log sh.log_inv_rate (U32.add s.uvalue 1ul) in
        if st <> Success then st else finish (ts_of c) p
      end
    end
  end

/// Verify that `p` shows an execution of the program (its stacked words `prog`, whose Fiat-Shamir IV is
/// `fiat_shamir_iv`) on the 256-bit `public_input`. With `checked` false this is a replay: it walks the same
/// transcript and leaves out every check but those that keep the walk in bounds.
let verify (p: proof) (c: ctx) (prog: program) (fiat_shamir_iv public_input: B.lbuffer U8.t 32) (checked: bool)
: Stack status
  (requires fun h -> ctx_inv h p c /\ program_ok h p c prog /\ B.live h fiat_shamir_iv /\ B.live h public_input /\
    B.loc_disjoint (B.loc_union (B.loc_buffer fiat_shamir_iv) (B.loc_buffer public_input)) (ctx_loc c))
  (ensures fun h0 _ h1 -> B.modifies (ctx_loc c) h0 h1)
=
  let f = verify_front p c prog fiat_shamir_iv public_input checked in
  if f.fstatus <> Success then f.fstatus else verify_back p c public_input f

#pop-options
