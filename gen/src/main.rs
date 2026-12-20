//! Writes `LeanVm.LayoutData.fst`: the static part of leanVM's layout at the pinned revision, the bus blocks' tuple
//! forms, the tables' widths, padding images and constraints, recovered through the verifier's public API.
//!
//! Every form has degree at most 2. Its coefficients come from evaluations at zero, at each unit vector `e_i` and its
//! multiple by the generator, and at each pair `e_i + e_j`; the recovered form is then checked at random points.

use verifier::layout::{BusBlock, Form, GLOBAL_COLUMN_BASES, KECCAK_OUT, N_TABLES, QKECCAK, TABLE_WIDTHS, build_layout, qkeccak_slot, tables};
use verifier::{Bytecode, E};

const NONE: usize = 255;

struct Term {
    a: usize,
    b: usize,
    c: E,
}

fn unit(width: usize, i: usize, value: E) -> Vec<E> {
    let mut x = vec![E::new(0, 0); width];
    x[i] = value;
    x
}

fn interpolate(width: usize, f: &dyn Fn(&[E]) -> E) -> Vec<Term> {
    let zero = E::new(0, 0);
    let (one, g) = (E::new(1, 0), E::new(2, 0));
    let c0 = f(&vec![zero; width]);
    let mut terms = Vec::new();
    if c0 != zero {
        terms.push(Term { a: NONE, b: NONE, c: c0 });
    }
    let mut at_unit = Vec::with_capacity(width);
    for i in 0..width {
        // f(t e_i) = c0 + c_i t + c_ii t^2 at t = 1 and t = g.
        let a = f(&unit(width, i, one)) + c0;
        let b = f(&unit(width, i, g)) + c0;
        let c_ii = (b + g * a) * (g * g + g).inv();
        let c_i = a + c_ii;
        at_unit.push(a + c0);
        if c_i != zero {
            terms.push(Term { a: i, b: NONE, c: c_i });
        }
        if c_ii != zero {
            terms.push(Term { a: i, b: i, c: c_ii });
        }
    }
    for i in 0..width {
        for j in i + 1..width {
            let mut x = unit(width, i, one);
            x[j] = one;
            let c_ij = f(&x) + at_unit[i] + at_unit[j] + c0;
            if c_ij != zero {
                terms.push(Term { a: i, b: j, c: c_ij });
            }
        }
    }
    let mut state = 0x9E37_79B9_7F4A_7C15u64;
    let mut next = || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };
    for _ in 0..8 {
        let x: Vec<E> = (0..width).map(|_| E::new(next(), next())).collect();
        let value = terms.iter().fold(zero, |acc, t| {
            let xa = if t.a == NONE { one } else { x[t.a] };
            let xb = if t.b == NONE { one } else { x[t.b] };
            acc + t.c * xa * xb
        });
        assert_eq!(value, f(&x), "a form is not of degree 2 in its columns");
    }
    terms
}

struct Forms {
    a: Vec<String>,
    b: Vec<String>,
    c: Vec<String>,
    start: Vec<usize>,
}

impl Forms {
    fn add(&mut self, terms: Vec<Term>) {
        for t in terms {
            self.a.push(format!("{}uy", t.a));
            self.b.push(format!("{}uy", t.b));
            self.c.push(e_lit(t.c));
        }
        self.start.push(self.a.len());
    }

    fn next(&self) -> usize {
        self.start.len() - 1
    }
}

fn e_lit(e: E) -> String {
    format!("{{ c0 = 0x{:016x}uL; c1 = 0x{:016x}uL }}", e.c0, e.c1)
}

fn list(name: &str, ty: &str, values: &[String]) -> String {
    format!(
        "inline_for_extraction noextract\nlet {name}_list : list {ty} = [\n  {}\n]\n\nlet {name} : b:IB.libuffer {ty} {} (Seq.seq_of_list {name}_list){{B.frameOf b == HS.root /\\ B.recallable b}} =\n  assert_norm (List.Tot.length {name}_list = {});\n  IB.igcmalloc_of_list HS.root {name}_list\n",
        values.join(";\n  "),
        values.len(),
        values.len()
    )
}

fn main() {
    let mut program = vec![0u64; 16];
    program[3] = 1; // one XOR
    let bytecode = Bytecode::new(&program).expect("a one-instruction program");
    let layout = build_layout(&bytecode, 1, &[1; N_TABLES]).expect("the smallest layout");
    let tables = tables();

    let mut forms = Forms { a: Vec::new(), b: Vec::new(), c: Vec::new(), start: vec![0] };

    // Each side's blocks: owner, first coordinate form, coordinate count, and each coordinate's padding image.
    let mut sides = Vec::new();
    for blocks in [&layout.push, &layout.pull, &layout.count] {
        let blocks: &Vec<BusBlock> = blocks;
        let mut side = Vec::new();
        for block in blocks {
            let table = &tables[block.owner];
            let width = table.columns.len();
            let first = forms.next();
            let mut padding = Vec::new();
            for coordinate in &block.coordinates {
                let form: &Form = coordinate;
                forms.add(interpolate(width, &|x| form.evaluate(x)));
                padding.push(form.evaluate(&table.padding));
            }
            side.push((block.owner, first, block.coordinates.len(), padding));
        }
        sides.push(side);
    }
    // The constraints, a form each, by table.
    let mut constraint_first = Vec::new();
    let mut constraint_count = Vec::new();
    for table in &tables {
        let width = table.columns.len();
        let n = table.n_constraints();
        constraint_first.push(forms.next());
        constraint_count.push(n);
        for k in 0..n {
            let constraints = table.constraints;
            forms.add(interpolate(width, &move |x| constraints(x)[k]));
        }
    }

    let mut out = String::new();
    out.push_str("module LeanVm.LayoutData\n\n");
    out.push_str("/// Generated by `gen/` from leanVM `crates/verifier/src/layout.rs` at c5ee9d239. Do not edit.\n");
    out.push_str("///\n/// A form is terms `coefficient * column[a] * column[b]`, 255 standing for the factor 1. A block is its owner, its first\n/// coordinate form and its coordinate count, and each coordinate's value on the owner's padding row.\n\n");
    out.push_str("module B = LowStar.Buffer\nmodule IB = LowStar.ImmutableBuffer\nmodule HS = FStar.HyperStack\nmodule U8 = FStar.UInt8\nmodule U32 = FStar.UInt32\n\nopen LeanVm.Field\n\n");
    out.push_str(&format!("inline_for_extraction noextract let n_forms = {}ul\n", forms.next()));
    out.push_str(&format!("inline_for_extraction noextract let n_terms = {}ul\n\n", forms.a.len()));
    out.push_str(&list("term_a", "U8.t", &forms.a));
    out.push('\n');
    out.push_str(&list("term_b", "U8.t", &forms.b));
    out.push('\n');
    out.push_str(&list("term_c", "e", &forms.c));
    out.push('\n');
    let starts: Vec<String> = forms.start.iter().map(|v| format!("{v}ul")).collect();
    out.push_str(&list("form_start", "U32.t", &starts));
    out.push('\n');
    for (name, side) in ["push", "pull", "count"].iter().zip(&sides) {
        out.push_str(&format!("inline_for_extraction noextract let n_{name}_blocks = {}ul\n", side.len()));
        let owners: Vec<String> = side.iter().map(|b| format!("{}ul", b.0)).collect();
        let firsts: Vec<String> = side.iter().map(|b| format!("{}ul", b.1)).collect();
        let counts: Vec<String> = side.iter().map(|b| format!("{}ul", b.2)).collect();
        let paddings: Vec<String> = side.iter().flat_map(|b| b.3.iter().map(|&e| e_lit(e))).collect();
        out.push_str(&list(&format!("{name}_owner"), "U32.t", &owners));
        out.push('\n');
        out.push_str(&list(&format!("{name}_first"), "U32.t", &firsts));
        out.push('\n');
        out.push_str(&list(&format!("{name}_count"), "U32.t", &counts));
        out.push('\n');
        out.push_str(&list(&format!("{name}_padding"), "e", &paddings));
        out.push('\n');
    }
    let widths: Vec<String> = tables.iter().map(|t| format!("{}ul", t.columns.len())).collect();
    let cfirst: Vec<String> = constraint_first.iter().map(|v| format!("{v}ul")).collect();
    let ccount: Vec<String> = constraint_count.iter().map(|v| format!("{v}ul")).collect();
    out.push_str(&list("table_width", "U32.t", &widths));
    out.push('\n');
    out.push_str(&list("constraint_first", "U32.t", &cfirst));
    out.push('\n');
    out.push_str(&list("constraint_count", "U32.t", &ccount));
    // Every global column: kind (0 a block of its own, 1 a slot of q_keccak, 2 not committed), its slot, and what sizes
    // it: 0 the memory, 1 the bytecode, 2 q_keccak, 3 + t table t.
    let n_columns = GLOBAL_COLUMN_BASES[N_TABLES - 1] + TABLE_WIDTHS[N_TABLES - 1];
    let keccak_base = GLOBAL_COLUMN_BASES[N_TABLES - 1];
    let (mut kinds, mut slots, mut sources) = (Vec::new(), Vec::new(), Vec::new());
    for column in 0..n_columns {
        let source = match column {
            0..3 => 0,
            3 => 1,
            c if c == QKECCAK => 2,
            c => 3 + (0..N_TABLES).rev().find(|&t| c >= GLOBAL_COLUMN_BASES[t]).unwrap(),
        };
        let output = (keccak_base + KECCAK_OUT..keccak_base + KECCAK_OUT + 25).contains(&column);
        let (kind, slot) = match qkeccak_slot(column) {
            Some(slot) => (1, slot),
            None if output => (2, 0),
            None => (0, 0),
        };
        kinds.push(format!("{kind}uy"));
        slots.push(format!("{slot}ul"));
        sources.push(format!("{source}uy"));
    }
    out.push('\n');
    out.push_str(&format!("inline_for_extraction noextract let n_columns = {n_columns}ul\n\n"));
    out.push_str(&list("column_kind", "U8.t", &kinds));
    out.push('\n');
    out.push_str(&list("column_slot", "U32.t", &slots));
    out.push('\n');
    out.push_str(&list("column_source", "U8.t", &sources));
    print!("{out}");

    // Layout vectors for the tests: announced sizes, then the stack's log size and every column's placement.
    let mut vectors = String::from("// Generated by gen/ from leanVM c5ee9d239. Do not edit.\n");
    vectors.push_str("pub const Placement = struct { committed: bool, variables: u32, index: u64 };\n");
    vectors.push_str("pub const LayoutVector = struct { log_bytecode: u32, log_memory: u64, rows: [6]u64, stack_log: u32, placements: []const Placement };\n");
    vectors.push_str("pub const layout_vectors = [_]LayoutVector{\n");
    let cases: [(usize, u64, [u64; N_TABLES]); 4] = [
        (4, 1, [1; N_TABLES]),
        (6, 10, [100, 3, 0, 17, 5, 600]),
        (9, 20, [1 << 16, 1000, 1 << 12, 77777, 3, 1 << 14]),
        (12, 24, [1 << 20, 1 << 18, 5, 1, 1 << 19, 1 << 17]),
    ];
    for (log_bytecode, log_memory, rows) in cases {
        let mut program = vec![0u64; 1 << log_bytecode];
        let n = 1 << (log_bytecode - 4);
        program[3 * n..4 * n].fill(1);
        let bytecode = Bytecode::new(&program).expect("a program");
        let layout = build_layout(&bytecode, log_memory, &rows).expect("a layout");
        let placements: Vec<String> = layout
            .placements
            .iter()
            .map(|p| match p {
                Some(p) => format!(".{{ .committed = true, .variables = {}, .index = {} }}", p.variables, p.index),
                None => ".{ .committed = false, .variables = 0, .index = 0 }".to_string(),
            })
            .collect();
        vectors.push_str(&format!(
            "    .{{ .log_bytecode = {log_bytecode}, .log_memory = {log_memory}, .rows = .{{ {} }}, .stack_log = {}, .placements = &.{{ {} }} }},\n",
            rows.map(|r| r.to_string()).join(", "),
            layout.stack_log,
            placements.join(", ")
        ));
    }
    vectors.push_str("};\n");
    std::fs::write(std::env::args().nth(1).expect("the vectors' path"), vectors).expect("write the vectors");

    // Bytecode vectors: programs of XORs and KECCAKs whose operands come from xorshift64 seeded per case, each its IV
    // and its multilinear at a point drawn after the program. `program_words` in test.zig rebuilds the same words.
    let mut out = String::from("// Generated by gen/ from leanVM c5ee9d239. Do not edit.\n");
    out.push_str("pub const BytecodeVector = struct { variables: u32, seed: u64, iv: [32]u8, value: [2]u64 };\n");
    out.push_str("pub const bytecode_vectors = [_]BytecodeVector{\n");
    for (variables, seed) in [(4usize, 1u64), (7, 2), (15, 3), (17, 4)] {
        let mut state = seed.wrapping_mul(0x9E37_79B9_7F4A_7C15);
        let mut next = move || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state
        };
        let n = 1 << (variables - 4);
        let mut words = vec![0u64; 1 << variables];
        for pc in 0..n {
            if pc % 3 == 2 {
                words[3 * n + pc] = 1 << 5; // KECCAK
                for s in 4..12 {
                    words[s * n + pc] = next() % 1000;
                }
                words[12 * n + pc] = next() % 2;
                words[14 * n + pc] = 1;
            } else {
                words[3 * n + pc] = 1; // XOR
                for s in 4..7 {
                    words[s * n + pc] = next();
                }
            }
        }
        let bytecode = Bytecode::new(&words).expect("a program");
        let point: Vec<E> = (0..variables).map(|_| E::new(next(), next())).collect();
        let value = bytecode.evaluate(&point).expect("the right size");
        out.push_str(&format!(
            "    .{{ .variables = {variables}, .seed = {seed}, .iv = .{{ {} }}, .value = .{{ {}, {} }} }},\n",
            bytecode.fiat_shamir_iv().iter().map(|b| format!("{b}")).collect::<Vec<_>>().join(", "),
            value.c0,
            value.c1
        ));
    }
    out.push_str("};\n");
    // Each refused: a bad opcode, a nonzero slot 0, a DEREF with both flags, a non-power-of-two count.
    let mut refused = Vec::new();
    let base = |n: usize| {
        let mut words = vec![0u64; 16 * n];
        words[3 * n..4 * n].fill(1);
        words
    };
    let mut w = base(2);
    w[3 * 2] = 3;
    refused.push(w);
    let mut w = base(2);
    w[0] = 1;
    refused.push(w);
    let mut w = base(2);
    w[3 * 2] = 8;
    w[7 * 2] = 1;
    w[8 * 2] = 1;
    refused.push(w);
    refused.push(base(3));
    out.push_str("pub const refused_bytecodes = [_][]const u64{\n");
    for words in &refused {
        assert!(Bytecode::new(words).is_err(), "the Rust refuses it");
        out.push_str(&format!("    &.{{ {} }},\n", words.iter().map(|w| format!("{w}")).collect::<Vec<_>>().join(", ")));
    }
    out.push_str("};\n");
    std::fs::write(std::env::args().nth(2).expect("the bytecode vectors' path"), out).expect("write the vectors");
}
