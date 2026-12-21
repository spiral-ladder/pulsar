//! Differential tests of the Pulse C against the Low* C (`lowstar/LeanVm.c`), and of the
//! carry-less multiply instruction against the verified portable loop: the instruction's two axioms in
//! `code/LeanVm.Clmul.fst` are trusted, and this is the evidence behind them.

const std = @import("std");

const E = extern struct { c0: u64, c1: u64 };
const Wide = extern struct { lo: u64, hi: u64 };

extern fn p_k_mul(a: u64, b: u64) u64;
extern fn p_k_square(a: u64) u64;
extern fn p_times_x(a: u64) u64;
extern fn p_e_mul(a: E, b: E) E;
extern fn p_e_square(a: E) E;
extern fn p_frobenius(a: E) E;
extern fn p_clmul_portable(a: u64, b: u64) Wide;
extern fn p_clmul_hw(a: u64, b: u64) Wide;
extern fn p_has_hw() c_int;

extern fn l_k_mul(a: u64, b: u64) u64;
extern fn l_k_square(a: u64) u64;
extern fn l_times_x(a: u64) u64;
extern fn l_e_mul(a: E, b: E) E;
extern fn l_e_square(a: E) E;
extern fn l_frobenius(a: E) E;
extern fn l_clmul(a: u64, b: u64) Wide;

const rounds = 1_000_000;

/// Random words with the edge cases mixed in: zero, one, all ones, single top bits.
fn word(r: std.Random) u64 {
    return switch (r.uintLessThan(u8, 16)) {
        0 => 0,
        1 => 1,
        2 => ~@as(u64, 0),
        3 => @as(u64, 1) << r.int(u6),
        else => r.int(u64),
    };
}

fn elem(r: std.Random) E {
    return .{ .c0 = word(r), .c1 = word(r) };
}

test "clmul: the instruction agrees with the verified loop" {
    if (p_has_hw() == 0) return error.SkipZigTest;
    var prng = std.Random.DefaultPrng.init(1);
    const r = prng.random();
    for (0..rounds) |_| {
        const a = word(r);
        const b = word(r);
        try std.testing.expectEqual(p_clmul_portable(a, b), p_clmul_hw(a, b));
    }
}

test "clmul: the verified loop agrees with the Low* masked multiply" {
    var prng = std.Random.DefaultPrng.init(2);
    const r = prng.random();
    for (0..rounds) |_| {
        const a = word(r);
        const b = word(r);
        try std.testing.expectEqual(l_clmul(a, b), p_clmul_portable(a, b));
    }
}

test "K: Pulse agrees with Low*" {
    var prng = std.Random.DefaultPrng.init(3);
    const r = prng.random();
    for (0..rounds) |_| {
        const a = word(r);
        const b = word(r);
        try std.testing.expectEqual(l_k_mul(a, b), p_k_mul(a, b));
        try std.testing.expectEqual(l_k_square(a), p_k_square(a));
        try std.testing.expectEqual(l_times_x(a), p_times_x(a));
    }
}

test "E: Pulse agrees with Low*" {
    var prng = std.Random.DefaultPrng.init(4);
    const r = prng.random();
    for (0..rounds) |_| {
        const a = elem(r);
        const b = elem(r);
        try std.testing.expectEqual(l_e_mul(a, b), p_e_mul(a, b));
        try std.testing.expectEqual(l_e_square(a), p_e_square(a));
        try std.testing.expectEqual(l_frobenius(a), p_frobenius(a));
    }
}

extern fn p_keccak_f(state: *[25]u64) void;
extern fn p_keccak256(data: [*]const u8, len: usize, out: *[32]u8) void;
extern fn l_keccak_f(state: *[25]u64) void;
extern fn l_keccak256(data: [*]const u8, len: usize, out: *[32]u8) void;

test "keccak256: known vectors" {
    // Keccak-256 (Ethereum), not SHA3-256: the empty string and "abc".
    var out: [32]u8 = undefined;
    p_keccak256("".ptr, 0, &out);
    try std.testing.expectEqualSlices(u8, &hex("c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470"), &out);
    p_keccak256("abc".ptr, 3, &out);
    try std.testing.expectEqualSlices(u8, &hex("4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45"), &out);
}

fn hex(comptime s: []const u8) [s.len / 2]u8 {
    var out: [s.len / 2]u8 = undefined;
    _ = std.fmt.hexToBytes(&out, s) catch unreachable;
    return out;
}

test "keccak256: Pulse agrees with Low* on every length up to 1100 bytes" {
    var prng = std.Random.DefaultPrng.init(5);
    const r = prng.random();
    var data: [1100]u8 = undefined;
    r.bytes(&data);
    var p: [32]u8 = undefined;
    var l: [32]u8 = undefined;
    for (0..data.len + 1) |len| {
        p_keccak256(&data, len, &p);
        l_keccak256(&data, len, &l);
        try std.testing.expectEqualSlices(u8, &l, &p);
    }
}

test "keccak_f: Pulse agrees with Low*" {
    var prng = std.Random.DefaultPrng.init(6);
    const r = prng.random();
    for (0..10_000) |_| {
        var p: [25]u64 = undefined;
        for (&p) |*lane| lane.* = r.int(u64);
        var l = p;
        p_keccak_f(&p);
        l_keccak_f(&l);
        try std.testing.expectEqualSlices(u64, &l, &p);
    }
}

extern fn p_sumcheck(iv: *const [32]u8, public: *const [32]u8, stream: [*]const E, slen: u32, claim: E, count: u32,
    rounds: u32, has_eq: bool, eqs: [*]const E, point: [*]E, final: *E, after: *E, consumed: *u64) c_int;
extern fn l_sumcheck(iv: *const [32]u8, public: *const [32]u8, stream: [*]const E, slen: u32, claim: E, count: u32,
    rounds: u32, has_eq: bool, eqs: [*]const E, point: [*]E, final: *E, after: *E, consumed: *u64) c_int;

test "sumcheck: Pulse agrees with Low* on random streams" {
    var prng = std.Random.DefaultPrng.init(8);
    const r = prng.random();
    var stream: [1200]E = undefined;
    var eqs: [64]E = undefined;
    var agreed_ok: usize = 0;
    var agreed_fail: usize = 0;
    for (0..4000) |case| {
        var iv: [32]u8 = undefined;
        var public: [32]u8 = undefined;
        r.bytes(&iv);
        r.bytes(&public);
        for (&stream) |*x| x.* = elem(r);
        for (&eqs) |*x| x.* = elem(r);
        const counts = [_]u32{ 2, 3, 4, 5, 9, 17 };
        const count = counts[r.uintLessThan(usize, counts.len)];
        const n_rounds = r.uintLessThan(u32, 20);
        const has_eq = r.boolean();
        // Exactly enough scalars, or a few too few or too many.
        const needed = n_rounds * (count - 1);
        const slen: u32 = @intCast(@min(stream.len, @as(i64, needed) + r.intRangeAtMost(i64, -3, 3)));
        var pp: [64]E = undefined;
        var lp: [64]E = undefined;
        var pf: E = undefined;
        var lf: E = undefined;
        var pa: E = undefined;
        var la: E = undefined;
        var pc: u64 = 0;
        var lc: u64 = 0;
        const claim = elem(r);
        const pok = p_sumcheck(&iv, &public, &stream, slen, claim, count, n_rounds, has_eq, &eqs, &pp, &pf, &pa, &pc);
        const lok = l_sumcheck(&iv, &public, &stream, slen, claim, count, n_rounds, has_eq, &eqs, &lp, &lf, &la, &lc);
        errdefer std.debug.print("case {d}: count {d} n_rounds {d} eq {} slen {d}: pulse {d} lowstar {d}\n", .{ case, count, n_rounds, has_eq, slen, pok, lok });
        try std.testing.expectEqual(lok, pok);
        if (pok == 1) {
            try std.testing.expectEqual(lf, pf);
            try std.testing.expectEqual(la, pa);
            try std.testing.expectEqual(lc, pc);
            try std.testing.expectEqualSlices(E, lp[0..n_rounds], pp[0..n_rounds]);
            agreed_ok += 1;
        } else agreed_fail += 1;
    }
    std.debug.print("sumcheck: {d} agreed runs, {d} agreed rejections\n", .{ agreed_ok, agreed_fail });
}
