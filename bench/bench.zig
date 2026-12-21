//! Field kernels, Pulse C against Low* C, in one process: the same loops as `bench/bench.zig` on the `low` branch.
//! Each case runs alternately for both, `trials` times, and the median is reported.

const std = @import("std");

const E = extern struct { c0: u64, c1: u64 };

extern fn p_k_mul_chain(a: u64, b: u64, n: u64) u64;
extern fn p_e_mul_chain(a: E, b: E, n: u64) E;
extern fn p_e_square_chain(a: E, n: u64) E;
extern fn p_e_dot(xs: [*]const E, ys: [*]const E, n: usize) E;
extern fn p_keccak_f_chain(state: *[25]u64, n: u64) void;
extern fn p_keccak256(data: [*]const u8, len: usize, out: *[32]u8) void;
extern fn p_sumcheck(iv: *const [32]u8, public: *const [32]u8, stream: [*]const E, slen: u32, claim: E, count: u32,
    rounds: u32, has_eq: bool, eqs: [*]const E, point: [*]E, final: *E, after: *E, consumed: *u64) c_int;

extern fn l_k_mul_chain(a: u64, b: u64, n: u64) u64;
extern fn l_e_mul_chain(a: E, b: E, n: u64) E;
extern fn l_e_square_chain(a: E, n: u64) E;
extern fn l_e_dot(xs: [*]const E, ys: [*]const E, n: usize) E;
extern fn l_keccak_f_chain(state: *[25]u64, n: u64) void;
extern fn l_keccak256(data: [*]const u8, len: usize, out: *[32]u8) void;
extern fn l_sumcheck(iv: *const [32]u8, public: *const [32]u8, stream: [*]const E, slen: u32, claim: E, count: u32,
    rounds: u32, has_eq: bool, eqs: [*]const E, point: [*]E, final: *E, after: *E, consumed: *u64) c_int;

const Impl = struct {
    k_mul_chain: *const fn (u64, u64, u64) callconv(.c) u64,
    e_mul_chain: *const fn (E, E, u64) callconv(.c) E,
    e_square_chain: *const fn (E, u64) callconv(.c) E,
    e_dot: *const fn ([*]const E, [*]const E, usize) callconv(.c) E,
    keccak_f_chain: *const fn (*[25]u64, u64) callconv(.c) void,
    keccak256: *const fn ([*]const u8, usize, *[32]u8) callconv(.c) void,
    sumcheck: *const fn (*const [32]u8, *const [32]u8, [*]const E, u32, E, u32, u32, bool, [*]const E, [*]E, *E, *E,
        *u64) callconv(.c) c_int,
};

const pulse = Impl{
    .k_mul_chain = p_k_mul_chain,
    .e_mul_chain = p_e_mul_chain,
    .e_square_chain = p_e_square_chain,
    .e_dot = p_e_dot,
    .keccak_f_chain = p_keccak_f_chain,
    .keccak256 = p_keccak256,
    .sumcheck = p_sumcheck,
};

const lowstar = Impl{
    .k_mul_chain = l_k_mul_chain,
    .e_mul_chain = l_e_mul_chain,
    .e_square_chain = l_e_square_chain,
    .e_dot = l_e_dot,
    .keccak_f_chain = l_keccak_f_chain,
    .keccak256 = l_keccak256,
    .sumcheck = l_sumcheck,
};

const a = E{ .c0 = 0x8a1d921ca352a3c3, .c1 = 0xa10d04b240699a83 };
const b = E{ .c0 = 0x936d4747ab0e6d1c, .c1 = 0xe46ab5adb68f9c7d };

const dot_len = 4096;
const dot_reps = 1000;
var xs: [dot_len]E = undefined;
var ys: [dot_len]E = undefined;
var data: [1024]u8 = undefined;

fn fold(e: E) u64 {
    return e.c0 ^ (e.c1 *% 0x9E37_79B9_7F4A_7C15);
}

fn kMul(impl: *const Impl, ops: u64) u64 {
    return impl.k_mul_chain(a.c0, b.c0, ops);
}

fn eMul(impl: *const Impl, ops: u64) u64 {
    return fold(impl.e_mul_chain(a, b, ops));
}

fn eSquare(impl: *const Impl, ops: u64) u64 {
    return fold(impl.e_square_chain(a, ops));
}

fn eDot(impl: *const Impl, ops: u64) u64 {
    var acc: u64 = 0;
    for (0..ops / dot_len) |_| acc ^= fold(impl.e_dot(&xs, &ys, dot_len));
    return acc;
}

fn keccakF(impl: *const Impl, ops: u64) u64 {
    var state: [25]u64 = @splat(0);
    impl.keccak_f_chain(&state, ops);
    return state[0];
}

/// Each digest feeds the next input, so the loop measures latency.
fn keccakChain(impl: *const Impl, ops: u64, len: usize) u64 {
    var input = data;
    var out: [32]u8 = undefined;
    for (0..ops) |_| {
        impl.keccak256(&input, len, &out);
        @memcpy(input[0..32], &out);
    }
    return std.mem.readInt(u64, out[0..8], .little);
}

fn keccak64(impl: *const Impl, ops: u64) u64 {
    return keccakChain(impl, ops, 64);
}

fn keccak1k(impl: *const Impl, ops: u64) u64 {
    return keccakChain(impl, ops, 1024);
}

var sc_stream: [64]E = undefined;
var sc_eqs: [16]E = undefined;
const sc_iv: [32]u8 = @splat(7);

/// A sumcheck from a fresh transcript, as the table sumcheck runs one: 16 rounds of 4 coefficients, plain mode.
/// Includes the transcript's initial permutation.
fn sumcheckRun(impl: *const Impl, ops: u64, count: u32, has_eq: bool) u64 {
    var acc: u64 = 0;
    var point: [16]E = undefined;
    var final: E = undefined;
    var after: E = undefined;
    var consumed: u64 = 0;
    var public: [32]u8 = @splat(0);
    for (0..ops) |i| {
        public[0] = @truncate(i);
        const ok = impl.sumcheck(&sc_iv, &public, &sc_stream, 16 * (count - 1), a, count, 16, has_eq, &sc_eqs, &point,
            &final, &after, &consumed);
        acc ^= fold(final) ^ @as(u64, @intCast(ok));
    }
    return acc;
}

fn sumcheck4(impl: *const Impl, ops: u64) u64 {
    return sumcheckRun(impl, ops, 4, false);
}

fn sumcheck3eq(impl: *const Impl, ops: u64) u64 {
    return sumcheckRun(impl, ops, 3, true);
}

const Case = struct {
    name: []const u8,
    ops: u64,
    run: *const fn (impl: *const Impl, ops: u64) u64,
};

const cases = [_]Case{
    .{ .name = "K mul (latency)", .ops = 20_000_000, .run = kMul },
    .{ .name = "E mul (latency)", .ops = 10_000_000, .run = eMul },
    .{ .name = "E square (latency)", .ops = 20_000_000, .run = eSquare },
    .{ .name = "E dot product (per term)", .ops = dot_len * dot_reps, .run = eDot },
    .{ .name = "keccak_f", .ops = 2_000_000, .run = keccakF },
    .{ .name = "keccak256 64 B", .ops = 2_000_000, .run = keccak64 },
    .{ .name = "keccak256 1 KiB", .ops = 300_000, .run = keccak1k },
    .{ .name = "sumcheck 16x4 plain", .ops = 20_000, .run = sumcheck4 },
    .{ .name = "sumcheck 16x3 eq", .ops = 20_000, .run = sumcheck3eq },
};

const trials = 11;

fn now() u64 {
    var ts: std.c.timespec = undefined;
    _ = std.c.clock_gettime(.MONOTONIC, &ts);
    return @as(u64, @intCast(ts.sec)) * std.time.ns_per_s + @as(u64, @intCast(ts.nsec));
}

fn timed(case: Case, impl: *const Impl, checksum: *u64) f64 {
    const start = now();
    const result = case.run(impl, case.ops);
    const elapsed = now() - start;
    std.mem.doNotOptimizeAway(result);
    checksum.* = result;
    return @as(f64, @floatFromInt(elapsed)) / @as(f64, @floatFromInt(case.ops));
}

fn median(values: []f64) f64 {
    std.mem.sort(f64, values, {}, std.sort.asc(f64));
    return values[values.len / 2];
}

pub fn main() !void {
    var prng = std.Random.DefaultPrng.init(7);
    const r = prng.random();
    for (&xs, &ys) |*x, *y| {
        x.* = .{ .c0 = r.int(u64), .c1 = r.int(u64) };
        y.* = .{ .c0 = r.int(u64), .c1 = r.int(u64) };
    }
    r.bytes(&data);
    for (&sc_stream) |*x| x.* = .{ .c0 = r.int(u64), .c1 = r.int(u64) };
    for (&sc_eqs) |*x| x.* = .{ .c0 = r.int(u64), .c1 = r.int(u64) };

    std.debug.print("{s:<28} {s:>12} {s:>12} {s:>8}\n", .{ "kernel", "Pulse ns/op", "Low* ns/op", "ratio" });
    for (cases) |case| {
        var p: [trials]f64 = undefined;
        var l: [trials]f64 = undefined;
        var p_sum: u64 = 0;
        var l_sum: u64 = 0;
        for (0..trials) |t| {
            p[t] = timed(case, &pulse, &p_sum);
            l[t] = timed(case, &lowstar, &l_sum);
        }
        if (p_sum != l_sum) {
            std.debug.print("{s}: checksums differ\n", .{case.name});
            return error.Mismatch;
        }
        const pm = median(&p);
        const lm = median(&l);
        std.debug.print("{s:<28} {d:>12.2} {d:>12.2} {d:>8.2}\n", .{ case.name, pm, lm, pm / lm });
    }
}
