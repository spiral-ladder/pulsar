const std = @import("std");

const E = extern struct { c0: u64, c1: u64 };

extern fn c_k_mul_chain(a: u64, b: u64, n: u64) u64;
extern fn c_e_mul_chain(a: E, b: E, n: u64) E;
extern fn c_e_square_chain(a: E, n: u64) E;
extern fn c_e_inv_chain(a: E, b: E, n: u64) E;
extern fn c_e_dot(xs: [*]const E, ys: [*]const E, n: usize) E;
extern fn c_keccak_f_chain(state: *[25]u64, n: u64) void;
extern fn c_keccak256(data: [*]const u8, len: usize, out: *[32]u8) void;

extern fn rust_k_mul_chain(a: u64, b: u64, n: u64) u64;
extern fn rust_e_mul_chain(a: E, b: E, n: u64) E;
extern fn rust_e_square_chain(a: E, n: u64) E;
extern fn rust_e_inv_chain(a: E, b: E, n: u64) E;
extern fn rust_e_dot(xs: [*]const E, ys: [*]const E, n: usize) E;
extern fn rust_keccak_f_chain(state: *[25]u64, n: u64) void;
extern fn rust_keccak256(data: [*]const u8, len: usize, out: *[32]u8) void;

const a = E{ .c0 = 0x8a1d921ca352a3c3, .c1 = 0xa10d04b240699a83 };
const b = E{ .c0 = 0x936d4747ab0e6d1c, .c1 = 0xe46ab5adb68f9c7d };

const dot_len = 4096;
const dot_reps = 1000;
var xs: [dot_len]E = undefined;
var ys: [dot_len]E = undefined;
var data: [1024]u8 = undefined;

const Impl = struct {
    k_mul_chain: *const fn (u64, u64, u64) callconv(.c) u64,
    e_mul_chain: *const fn (E, E, u64) callconv(.c) E,
    e_square_chain: *const fn (E, u64) callconv(.c) E,
    e_inv_chain: *const fn (E, E, u64) callconv(.c) E,
    e_dot: *const fn ([*]const E, [*]const E, usize) callconv(.c) E,
    keccak_f_chain: *const fn (*[25]u64, u64) callconv(.c) void,
    keccak256: *const fn ([*]const u8, usize, *[32]u8) callconv(.c) void,
};

const c_impl = Impl{
    .k_mul_chain = c_k_mul_chain,
    .e_mul_chain = c_e_mul_chain,
    .e_square_chain = c_e_square_chain,
    .e_inv_chain = c_e_inv_chain,
    .e_dot = c_e_dot,
    .keccak_f_chain = c_keccak_f_chain,
    .keccak256 = c_keccak256,
};

const rust_impl = Impl{
    .k_mul_chain = rust_k_mul_chain,
    .e_mul_chain = rust_e_mul_chain,
    .e_square_chain = rust_e_square_chain,
    .e_inv_chain = rust_e_inv_chain,
    .e_dot = rust_e_dot,
    .keccak_f_chain = rust_keccak_f_chain,
    .keccak256 = rust_keccak256,
};

const Case = struct {
    name: []const u8,
    ops: u64,
    run: *const fn (impl: *const Impl, ops: u64) u64,
};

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

fn eInv(impl: *const Impl, ops: u64) u64 {
    return fold(impl.e_inv_chain(a, b, ops));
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

const cases = [_]Case{
    .{ .name = "K mul (latency)", .ops = 20_000_000, .run = kMul },
    .{ .name = "E mul (latency)", .ops = 10_000_000, .run = eMul },
    .{ .name = "E square (latency)", .ops = 20_000_000, .run = eSquare },
    .{ .name = "E inv (latency)", .ops = 200_000, .run = eInv },
    .{ .name = "E dot product (per term)", .ops = dot_len * dot_reps, .run = eDot },
    .{ .name = "keccak_f", .ops = 2_000_000, .run = keccakF },
    .{ .name = "keccak256 64 B", .ops = 2_000_000, .run = keccak64 },
    .{ .name = "keccak256 1 KiB", .ops = 300_000, .run = keccak1k },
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

fn median(values: *[trials]f64) f64 {
    std.mem.sort(f64, values, {}, std.sort.asc(f64));
    return values[trials / 2];
}

pub fn main() void {
    var state: u64 = 0x9E37_79B9_7F4A_7C15;
    const next = struct {
        fn f(s: *u64) u64 {
            s.* ^= s.* << 13;
            s.* ^= s.* >> 7;
            s.* ^= s.* << 17;
            return s.*;
        }
    }.f;
    for (&xs, &ys) |*x, *y| {
        x.* = .{ .c0 = next(&state), .c1 = next(&state) };
        y.* = .{ .c0 = next(&state), .c1 = next(&state) };
    }
    for (&data) |*byte| byte.* = @truncate(next(&state));

    std.debug.print("{s:<26} {s:>10} {s:>10} {s:>8}\n", .{ "ns/op (median of 11)", "Low* C", "Rust", "C/Rust" });
    for (cases) |case| {
        var c_times: [trials]f64 = undefined;
        var rust_times: [trials]f64 = undefined;
        var c_sum: u64 = 0;
        var rust_sum: u64 = 0;
        _ = timed(case, &c_impl, &c_sum);
        _ = timed(case, &rust_impl, &rust_sum);
        for (0..trials) |t| {
            if (t % 2 == 0) {
                c_times[t] = timed(case, &c_impl, &c_sum);
                rust_times[t] = timed(case, &rust_impl, &rust_sum);
            } else {
                rust_times[t] = timed(case, &rust_impl, &rust_sum);
                c_times[t] = timed(case, &c_impl, &c_sum);
            }
        }
        if (c_sum != rust_sum) std.debug.print("results differ for {s}: {x} {x}\n", .{ case.name, c_sum, rust_sum });
        const c_ns = median(&c_times);
        const rust_ns = median(&rust_times);
        std.debug.print("{s:<26} {d:>10.2} {d:>10.2} {d:>8.2}\n", .{ case.name, c_ns, rust_ns, c_ns / rust_ns });
    }
}
