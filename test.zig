const std = @import("std");

const E = extern struct { c0: u64, c1: u64 };

extern fn LeanVm_Field_k_mul(a: u64, b: u64) u64;
extern fn LeanVm_Field_k_inv(a: u64) u64;
extern fn LeanVm_Field_e_mul(a: E, b: E) E;
extern fn LeanVm_Field_e_square(a: E) E;
extern fn LeanVm_Field_e_inv(a: E) E;
extern fn LeanVm_Field_e_pow(a: E, exponent: u64) E;
extern fn LeanVm_Field_frobenius(a: E) E;
extern fn LeanVm_Keccak_keccak256(len: u32, data: [*]const u8, out: *[32]u8) void;

// From leanVM `crates/verifier/src/field.rs` tests at c5ee9d239: (a, b, a * b).
const k_vectors = [_][3]u64{
    .{ 0x01090913877ed8ed, 0x66ab35ac2768468f, 0x50c4519dc383744a },
    .{ 0xa7715ae18f12a3b5, 0x05743059f43fa4f5, 0xeb64cd9cd9cda6df },
    .{ 0xbd3efb4705e79ddd, 0x3aff618604de4ae0, 0xc3d7a95fa9cb59bb },
};

// (a, b, a * b, a * a, a^-1).
const e_vectors = [_][5][2]u64{
    .{
        .{ 0x8a1d921ca352a3c3, 0xa10d04b240699a83 },
        .{ 0x936d4747ab0e6d1c, 0xe46ab5adb68f9c7d },
        .{ 0xfbbffa3000b331c0, 0xbf494d14ce4eadf8 },
        .{ 0x3eb21e43df9bbb1c, 0x7836265481e5ee7d },
        .{ 0x4dbcb8833d2c881c, 0x01d5fd8ef4de46b1 },
    },
    .{
        .{ 0x4ced30628e0cd071, 0xc694494e11044370 },
        .{ 0x079184601cbc456d, 0xc2b90e2d4a7acb31 },
        .{ 0x1df92a5bbf394f60, 0x4f9871091371b5d2 },
        .{ 0x87f8c19a80de6b2b, 0xe1b7b5434dbf44ba },
        .{ 0xe5886c008822ac39, 0x5014981d45105c3b },
    },
    .{
        .{ 0x1f7678795f345ff4, 0xd584a285e92195e8 },
        .{ 0xa4fab233b7895f8e, 0xe8c4546870efc3e0 },
        .{ 0x39944740fab79b32, 0x677a979829fc8fea },
        .{ 0x33bf067a3def0161, 0x7dd98b6fdaf72b54 },
        .{ 0x126bd1f8da56668e, 0xf1e4a54eaa0dc2d0 },
    },
    .{
        .{ 0xf8a7e4e12a61d563, 0x852495966643d5c8 },
        .{ 0x5b2495d1eb090346, 0x786d6f68d7273a2f },
        .{ 0x6617b862c301fca8, 0x1edae1e051362791 },
        .{ 0xd03dc472c71a8299, 0xab7efb6717791597 },
        .{ 0x36a2e97ec7233d69, 0xb5f24753a7ede4d1 },
    },
};

// Keccak-256 of the bytes `00 01 ..` (mod 256), on each side of a block boundary.
const keccak_vectors = [_]struct { usize, *const [64]u8 }{
    .{ 0, "c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470" },
    .{ 1, "bc36789e7a1e281436464229828f817d6612f7b477d66591ff96a9e064bcc98a" },
    .{ 127, "c52f0bd08793b9e8601b29753539e1bf47f8e483eed0a901e8761982449c9b4c" },
    .{ 128, "ed4c9adc183fb8cb025b1500ec3eeae1b45517314441a187605de1bb8a64726e" },
    .{ 135, "cbdfd9dee5faad3818d6b06f95a219fd290b0e1706f6a82e5a595b9ce9faca62" },
    .{ 136, "7ce759f1ab7f9ce437719970c26b0a66ff11fe3e38e17df89cf5d29c7d7f807e" },
    .{ 137, "ac73d4fae68b8453f764007c1a20ce95994187861f0c3227a3a8e99a73a3b1db" },
    .{ 200, "bfb0aa97863e797943cf7c33bb7e880bb4543f3d2703c0923c6901c2af57b890" },
    .{ 271, "7c974895b2a88303ff2dc6b58f438ceb0b298cac91099ac0539cc0f477506191" },
    .{ 272, "fdf2ec49e749960d3c8521a0219af8d03e30e2b3bf19bd16150ee0eaf133d66e" },
    .{ 512, "f55ba327291604f0e5be6651752398b7be2331aad65f5763ce067df95cc13be1" },
};

fn e(limbs: [2]u64) E {
    return .{ .c0 = limbs[0], .c1 = limbs[1] };
}

/// Schoolbook multiply, then bit-by-bit long division by the modulus.
fn referenceMul(a: u64, b: u64) u64 {
    var p: u128 = 0;
    for (0..64) |i| {
        if ((a >> @intCast(i)) & 1 != 0) p ^= @as(u128, b) << @intCast(i);
    }
    var bit: usize = 127;
    while (bit >= 64) : (bit -= 1) {
        if ((p >> @intCast(bit)) & 1 != 0) p ^= ((@as(u128, 1) << 64) | 0x1B) << @intCast(bit - 64);
    }
    return @truncate(p);
}

test "base field matches the reference" {
    for (k_vectors) |v| try std.testing.expectEqual(v[2], LeanVm_Field_k_mul(v[0], v[1]));

    const corners = [_]u64{ 1, std.math.maxInt(u64), 1 << 63, 0xF000_0000_0000_0000, 0x1B };
    var operands: [9 + corners.len + 40]u64 = undefined;
    for (k_vectors, 0..) |v, i| @memcpy(operands[3 * i ..][0..3], &v);
    @memcpy(operands[9..][0..corners.len], &corners);
    var state: u64 = 0x9E37_79B9_7F4A_7C15;
    for (operands[9 + corners.len ..]) |*operand| {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        operand.* = state;
    }
    for (operands) |a| {
        for (operands) |b| try std.testing.expectEqual(referenceMul(a, b), LeanVm_Field_k_mul(a, b));
        try std.testing.expectEqual(@as(u64, 1), LeanVm_Field_k_mul(a, LeanVm_Field_k_inv(a)));
    }
    try std.testing.expectEqual(@as(u64, 0), LeanVm_Field_k_inv(0));
}

test "extension field matches the reference" {
    const one = E{ .c0 = 1, .c1 = 0 };
    for (e_vectors) |v| {
        try std.testing.expectEqual(e(v[2]), LeanVm_Field_e_mul(e(v[0]), e(v[1])));
        try std.testing.expectEqual(e(v[3]), LeanVm_Field_e_square(e(v[0])));
        try std.testing.expectEqual(e(v[4]), LeanVm_Field_e_inv(e(v[0])));
        for ([_]E{ e(v[0]), e(v[1]), e(v[2]), .{ .c0 = v[0][0], .c1 = 0 }, .{ .c0 = 0, .c1 = v[1][1] } }) |value| {
            try std.testing.expectEqual(one, LeanVm_Field_e_mul(value, LeanVm_Field_e_inv(value)));
            var squared = value;
            for (0..64) |_| squared = LeanVm_Field_e_square(squared);
            try std.testing.expectEqual(squared, LeanVm_Field_frobenius(value));
        }
        const a = e(v[0]);
        const a5 = LeanVm_Field_e_mul(LeanVm_Field_e_square(LeanVm_Field_e_square(a)), a);
        try std.testing.expectEqual(a5, LeanVm_Field_e_pow(a, 5));
    }
    const y = E{ .c0 = 0, .c1 = 1 };
    try std.testing.expectEqual(E{ .c0 = 1, .c1 = 2 }, LeanVm_Field_e_mul(y, y));
    try std.testing.expectEqual(E{ .c0 = 2, .c1 = 1 }, LeanVm_Field_frobenius(y));
    try std.testing.expectEqual(E{ .c0 = 0, .c1 = 0 }, LeanVm_Field_e_inv(.{ .c0 = 0, .c1 = 0 }));
}

test "keccak256 matches the reference" {
    var input: [512]u8 = undefined;
    for (&input, 0..) |*byte, i| byte.* = @truncate(i);
    for (keccak_vectors) |v| {
        var out: [32]u8 = undefined;
        LeanVm_Keccak_keccak256(@intCast(v[0]), &input, &out);
        var want: [32]u8 = undefined;
        _ = try std.fmt.hexToBytes(&want, v[1]);
        try std.testing.expectEqualSlices(u8, &want, &out);
    }
}

extern fn LeanVm_Field_e_add(a: E, b: E) E;
extern fn LeanVm_Multilinear_scaled_new(r: E, tables: *[1408]E) void;
extern fn LeanVm_Multilinear_scaled_mul(tables: *[1408]E, a: E) E;
extern fn LeanVm_Multilinear_powers(base: E, count: u32, out: [*]E) void;
extern fn LeanVm_Multilinear_dot(n: u32, left: [*]E, right: [*]E) E;
extern fn LeanVm_Multilinear_eq_eval(n: u32, left: [*]E, right: [*]E) E;
extern fn LeanVm_Multilinear_poly_eval(n: u32, coefficients: [*]E, point: E) E;
extern fn LeanVm_Multilinear_index_mle(n: u32, point: [*]E) E;
extern fn LeanVm_Multilinear_padding_weight(n: u32, point: [*]E, value: u64) E;
extern fn LeanVm_Multilinear_eq_kernel(n: u32, point: [*]E, out: [*]E, tables: *[1408]E) void;
extern fn LeanVm_Multilinear_multilinear_eval(n: u32, mle: [*]E, point: [*]E, cur: [*]E, tables: *[1408]E) E;
extern fn LeanVm_Multilinear_log2_ceil(value: u64) u32;

const Rng = struct {
    state: u64 = 0x9E37_79B9_7F4A_7C15,
    fn word(self: *Rng) u64 {
        self.state ^= self.state << 13;
        self.state ^= self.state >> 7;
        self.state ^= self.state << 17;
        return self.state;
    }
    fn element(self: *Rng) E {
        return .{ .c0 = self.word(), .c1 = self.word() };
    }
};

fn bitsOf(index: usize, out: []E) void {
    for (out, 0..) |*bit, k| bit.* = .{ .c0 = (index >> @intCast(k)) & 1, .c1 = 0 };
}

fn naiveEval(mle: []const E, point: []E) E {
    var bits: [16]E = undefined;
    var sum = E{ .c0 = 0, .c1 = 0 };
    for (mle, 0..) |value, i| {
        bitsOf(i, bits[0..point.len]);
        sum = LeanVm_Field_e_add(sum, LeanVm_Field_e_mul(value, LeanVm_Multilinear_eq_eval(@intCast(point.len), &bits, point.ptr)));
    }
    return sum;
}

test "multilinear helpers satisfy their defining identities" {
    var rng: Rng = .{};
    var tables: [1408]E = undefined;

    for (0..20) |_| {
        const r = rng.element();
        const value = rng.element();
        LeanVm_Multilinear_scaled_new(r, &tables);
        try std.testing.expectEqual(LeanVm_Field_e_mul(value, r), LeanVm_Multilinear_scaled_mul(&tables, value));
    }

    // Ten variables: the last two rounds scale at least 256 entries and go through the tables.
    const n = 10;
    var p: [n]E = undefined;
    var q: [n]E = undefined;
    for (&p, &q) |*x, *y| {
        x.* = rng.element();
        y.* = rng.element();
    }
    var kernel: [1 << n]E = undefined;
    LeanVm_Multilinear_eq_kernel(n, &p, &kernel, &tables);
    var bits: [n]E = undefined;
    for (kernel, 0..) |entry, i| {
        bitsOf(i, &bits);
        try std.testing.expectEqual(LeanVm_Multilinear_eq_eval(n, &bits, &p), entry);
    }
    var scratch: [1 << n]E = undefined;
    try std.testing.expectEqual(
        LeanVm_Multilinear_eq_eval(n, &p, &q),
        LeanVm_Multilinear_multilinear_eval(n, &kernel, &q, &scratch, &tables),
    );

    var mle: [16]E = undefined;
    for (&mle) |*value| value.* = rng.element();
    try std.testing.expectEqual(naiveEval(&mle, q[0..4]), LeanVm_Multilinear_multilinear_eval(4, &mle, &q, &scratch, &tables));

    try std.testing.expectEqual(
        LeanVm_Field_e_add(mle[0], LeanVm_Field_e_add(LeanVm_Field_e_mul(mle[1], p[0]), LeanVm_Field_e_mul(mle[2], LeanVm_Field_e_mul(p[0], p[0])))),
        LeanVm_Multilinear_poly_eval(3, &mle, p[0]),
    );
    try std.testing.expectEqual(
        LeanVm_Field_e_add(LeanVm_Field_e_mul(p[0], q[0]), LeanVm_Field_e_mul(p[1], q[1])),
        LeanVm_Multilinear_dot(2, &p, &q),
    );

    var power_table: [16]E = undefined;
    LeanVm_Multilinear_powers(.{ .c0 = 2, .c1 = 0 }, 16, &power_table);
    try std.testing.expectEqual(LeanVm_Field_e_pow(.{ .c0 = 2, .c1 = 0 }, 15), power_table[15]);
    try std.testing.expectEqual(naiveEval(&power_table, q[0..4]), LeanVm_Multilinear_index_mle(4, &q));

    for (0..17) |threshold| {
        var indicator: [16]E = undefined;
        for (&indicator, 0..) |*value, z| value.* = .{ .c0 = @intFromBool(z >= threshold), .c1 = 0 };
        try std.testing.expectEqual(naiveEval(&indicator, q[0..4]), LeanVm_Multilinear_padding_weight(4, &q, threshold));
    }

    for ([_]u64{ 0, 1, 2, 3, 4, 5, 1023, 1024, 1025, 1 << 63, std.math.maxInt(u64) }) |value| {
        const want: u32 = if (value <= 1) 0 else std.math.log2_int_ceil(u64, value);
        try std.testing.expectEqual(want, LeanVm_Multilinear_log2_ceil(value));
    }
}

const vectors = @import("layout_vectors.zig");

const Placements = extern struct { committed: [*]u8, variables: [*]u32, index: [*]u64 };
extern fn LeanVm_Layout_table_heights(log_bytecode: u32, log_memory: u64, rows: *[6]u64, heights: *[6]u32) u8;
extern fn LeanVm_Layout_build_placements(log_memory: u32, log_bytecode: u32, heights: *[6]u32, offsets: *[158]u64, pl: Placements) u32;

test "layout matches the Rust build_layout" {
    for (vectors.layout_vectors, 0..) |v, case| {
        var rows = v.rows;
        var heights: [6]u32 = undefined;
        try std.testing.expectEqual(@as(u8, 0), LeanVm_Layout_table_heights(v.log_bytecode, v.log_memory, &rows, &heights));
        var offsets: [158]u64 = undefined;
        var committed: [158]u8 = undefined;
        var variables: [158]u32 = undefined;
        var index: [158]u64 = undefined;
        const stack_log = LeanVm_Layout_build_placements(@intCast(v.log_memory), v.log_bytecode - 4, &heights, &offsets, .{
            .committed = &committed,
            .variables = &variables,
            .index = &index,
        });
        try std.testing.expectEqual(v.stack_log, stack_log);
        try std.testing.expectEqual(@as(usize, 158), v.placements.len);
        for (v.placements, 0..) |want, column| {
            errdefer std.debug.print("case {d} column {d}\n", .{ case, column });
            try std.testing.expectEqual(want.committed, committed[column] == 1);
            if (want.committed) {
                try std.testing.expectEqual(want.variables, variables[column]);
                try std.testing.expectEqual(want.index, index[column]);
            }
        }
    }
}

const bytecode_vectors = @import("bytecode_vectors.zig");

extern fn LeanVm_Bytecode_is_valid_encoding(len: u32, words: [*]const u64) bool;
extern fn LeanVm_Bytecode_fiat_shamir_iv(len: u32, words: [*]const u64, state: *[25]u64, block: *[136]u8, out: *[32]u8) void;
const ResultE = extern struct { status: u8, value: E };
extern fn LeanVm_Bytecode_evaluate(len: u32, words: [*]const u64, n: u32, point: [*]E, low_w: *[16384]E, high_w: *[16384]E, tables: *[1408]E) ResultE;

/// The program `gen/` builds for a vector, from the same xorshift64.
fn programWords(allocator: std.mem.Allocator, variables: u32, seed: u64, point: []E) ![]u64 {
    var state = seed *% 0x9E37_79B9_7F4A_7C15;
    const next = struct {
        fn f(s: *u64) u64 {
            s.* ^= s.* << 13;
            s.* ^= s.* >> 7;
            s.* ^= s.* << 17;
            return s.*;
        }
    }.f;
    const n = @as(usize, 1) << @intCast(variables - 4);
    const words = try allocator.alloc(u64, @as(usize, 1) << @intCast(variables));
    @memset(words, 0);
    for (0..n) |pc| {
        if (pc % 3 == 2) {
            words[3 * n + pc] = 1 << 5;
            for (4..12) |s| words[s * n + pc] = next(&state) % 1000;
            words[12 * n + pc] = next(&state) % 2;
            words[14 * n + pc] = 1;
        } else {
            words[3 * n + pc] = 1;
            for (4..7) |s| words[s * n + pc] = next(&state);
        }
    }
    for (point) |*p| {
        const c0 = next(&state);
        const c1 = next(&state);
        p.* = .{ .c0 = c0, .c1 = c1 };
    }
    return words;
}

test "bytecode matches the Rust Bytecode" {
    const allocator = std.testing.allocator;
    const low_w = try allocator.create([16384]E);
    defer allocator.destroy(low_w);
    const high_w = try allocator.create([16384]E);
    defer allocator.destroy(high_w);
    var tables: [1408]E = undefined;
    for (bytecode_vectors.bytecode_vectors) |v| {
        var point: [28]E = undefined;
        const words = try programWords(allocator, v.variables, v.seed, point[0..v.variables]);
        defer allocator.free(words);
        try std.testing.expect(LeanVm_Bytecode_is_valid_encoding(@intCast(words.len), words.ptr));
        var state: [25]u64 = undefined;
        var block: [136]u8 = undefined;
        var iv: [32]u8 = undefined;
        LeanVm_Bytecode_fiat_shamir_iv(@intCast(words.len), words.ptr, &state, &block, &iv);
        try std.testing.expectEqualSlices(u8, &v.iv, &iv);
        const r = LeanVm_Bytecode_evaluate(@intCast(words.len), words.ptr, v.variables, &point, low_w, high_w, &tables);
        try std.testing.expectEqual(@as(u8, 0), r.status);
        try std.testing.expectEqual(E{ .c0 = v.value[0], .c1 = v.value[1] }, r.value);
    }
    for (bytecode_vectors.refused_bytecodes) |words| {
        try std.testing.expect(!LeanVm_Bytecode_is_valid_encoding(@intCast(words.len), words.ptr));
    }
}
