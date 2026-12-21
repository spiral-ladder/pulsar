//! Differential tests of the Pulse multilinear helpers against the Low* port, on random inputs and edge cases.

const std = @import("std");

const E = extern struct { c0: u64, c1: u64 };

extern fn pm_dot(l: [*]E, r: [*]E, n: usize) E;
extern fn pm_eq_eval(l: [*]E, r: [*]E, n: usize) E;
extern fn pm_prod(xs: [*]E, n: usize) E;
extern fn pm_index_mle(point: [*]E, n: usize) E;
extern fn pm_e_mul(a: E, b: E) E;
extern fn lm_dot(l: [*]E, r: [*]E, n: usize) E;
extern fn lm_eq_eval(l: [*]E, r: [*]E, n: usize) E;
extern fn lm_index_mle(point: [*]E, n: usize) E;
extern fn lm_e_mul(a: E, b: E) E;
extern fn pm_eq_kernel(point: [*]E, n: usize, out: [*]E) void;
extern fn lm_eq_kernel(point: [*]E, n: usize, out: [*]E) void;
extern fn pm_multilinear_eval(cur: [*]E, len: usize, point: [*]E, n: usize) E;
extern fn lm_multilinear_eval(mle: [*]E, point: [*]E, n: usize, cur: [*]E) E;
extern fn pm_selector_point(selector: u64, len: usize, out: [*]E) void;
extern fn pm_padding_weight(point: [*]E, len: usize, n: u64) E;
extern fn lm_padding_weight(point: [*]E, len: usize, n: u64) E;
extern fn pm_powers(base: E, count: usize, out: [*]E) void;
extern fn lm_powers(base: E, count: usize, out: [*]E) void;
extern fn pm_log2_ceil(v: u64) u32;
extern fn lm_log2_ceil(v: u64) u32;
extern fn pm_log2_strict(v: u64) i64;
extern fn lm_log2_strict(v: u64) i64;

const max_len = 40;

fn randomE(rng: std.Random) E {
    return switch (rng.uintLessThan(u8, 8)) {
        0 => .{ .c0 = 0, .c1 = 0 },
        1 => .{ .c0 = 1, .c1 = 0 },
        2 => .{ .c0 = ~@as(u64, 0), .c1 = ~@as(u64, 0) },
        3 => .{ .c0 = @as(u64, 1) << rng.int(u6), .c1 = @as(u64, 1) << rng.int(u6) },
        else => .{ .c0 = rng.int(u64), .c1 = rng.int(u64) },
    };
}

fn eql(a: E, b: E) bool {
    return a.c0 == b.c0 and a.c1 == b.c1;
}

test "multilinear helpers: Pulse equals Low*" {
    var prng = std.Random.DefaultPrng.init(0x5eed);
    const rng = prng.random();
    var l: [max_len]E = undefined;
    var r: [max_len]E = undefined;
    const cases = 200_000;
    var i: usize = 0;
    while (i < cases) : (i += 1) {
        const n = rng.uintAtMost(usize, max_len);
        for (0..max_len) |k| {
            l[k] = randomE(rng);
            r[k] = randomE(rng);
        }
        try std.testing.expect(eql(pm_dot(&l, &r, n), lm_dot(&l, &r, n)));
        try std.testing.expect(eql(pm_eq_eval(&l, &r, n), lm_eq_eval(&l, &r, n)));
        try std.testing.expect(eql(pm_index_mle(&l, n), lm_index_mle(&l, n)));
        // The Low* port has no product of a list: compare with Low* multiplications in order.
        var acc = E{ .c0 = 1, .c1 = 0 };
        for (0..n) |k| acc = lm_e_mul(acc, l[k]);
        try std.testing.expect(eql(pm_prod(&l, n), acc));
    }
    std.debug.print("multilinear: {d} random cases x 4 functions agree\n", .{cases});
}

test "eq_kernel: Pulse equals Low*" {
    var prng = std.Random.DefaultPrng.init(0xe0);
    const rng = prng.random();
    const max_n = 12;
    var point: [max_n]E = undefined;
    var p_out: [1 << max_n]E = undefined;
    var l_out: [1 << max_n]E = undefined;
    const cases = 3_000;
    var i: usize = 0;
    while (i < cases) : (i += 1) {
        const n = rng.uintAtMost(usize, max_n);
        for (0..max_n) |k| point[k] = randomE(rng);
        pm_eq_kernel(&point, n, &p_out);
        lm_eq_kernel(&point, n, &l_out);
        for (0..@as(usize, 1) << @intCast(n)) |k| try std.testing.expect(eql(p_out[k], l_out[k]));
    }
    std.debug.print("eq_kernel: {d} random points of 0 to {d} coordinates agree\n", .{ cases, max_n });
}

test "multilinear_eval: Pulse equals Low*" {
    var prng = std.Random.DefaultPrng.init(0x3e);
    const rng = prng.random();
    const max_n = 12;
    var point: [max_n]E = undefined;
    var mle: [1 << max_n]E = undefined;
    var p_cur: [1 << max_n]E = undefined;
    var l_cur: [1 << max_n]E = undefined;
    const cases = 3_000;
    var i: usize = 0;
    while (i < cases) : (i += 1) {
        const n = rng.uintAtMost(usize, max_n);
        const len = @as(usize, 1) << @intCast(n);
        for (0..max_n) |k| point[k] = randomE(rng);
        for (0..len) |k| mle[k] = randomE(rng);
        @memcpy(p_cur[0..len], mle[0..len]);
        const got = pm_multilinear_eval(&p_cur, len, &point, n);
        const want = lm_multilinear_eval(&mle, &point, n, &l_cur);
        try std.testing.expect(eql(got, want));
    }
    std.debug.print("multilinear_eval: {d} random tables of 2^0 to 2^{d} entries agree\n", .{ cases, max_n });
}

test "selector_point, padding_weight, powers, log2: Pulse equals Low* or a reference" {
    var prng = std.Random.DefaultPrng.init(0x9ad);
    const rng = prng.random();
    var point: [63]E = undefined;
    var p_out: [63]E = undefined;
    var l_out: [63]E = undefined;
    const cases = 100_000;
    var i: usize = 0;
    while (i < cases) : (i += 1) {
        const len = rng.uintAtMost(usize, 63);
        for (&point) |*x| x.* = randomE(rng);
        const word: u64 = switch (rng.uintLessThan(u8, 4)) {
            0 => rng.uintAtMost(u64, 70),
            1 => @as(u64, 1) << rng.int(u6),
            2 => (@as(u64, 1) << rng.int(u6)) -% 1,
            else => rng.int(u64),
        };
        pm_selector_point(word, len, &p_out);
        for (0..len) |k| {
            const want = E{ .c0 = (word >> @intCast(k)) & 1, .c1 = 0 };
            try std.testing.expect(eql(p_out[k], want));
        }
        // Low* requires `word <= 2^len` for its padding weight; the Pulse one is the spec for any word.
        const bounded = if (len == 63) word else word % ((@as(u64, 1) << @intCast(len)) + 1);
        try std.testing.expect(eql(pm_padding_weight(&point, len, bounded), lm_padding_weight(&point, len, bounded)));
        pm_powers(point[0], len, &p_out);
        lm_powers(point[0], len, &l_out);
        for (0..len) |k| try std.testing.expect(eql(p_out[k], l_out[k]));
        try std.testing.expectEqual(lm_log2_ceil(word), pm_log2_ceil(word));
        try std.testing.expectEqual(lm_log2_strict(word), pm_log2_strict(word));
    }
    try std.testing.expectEqual(@as(i64, -1), pm_log2_strict(0));
    try std.testing.expectEqual(@as(i64, 63), pm_log2_strict(@as(u64, 1) << 63));
    try std.testing.expectEqual(@as(u32, 64), pm_log2_ceil(~@as(u64, 0)));
    try std.testing.expectEqual(@as(u32, 0), pm_log2_ceil(0));
    try std.testing.expectEqual(@as(u32, 0), pm_log2_ceil(1));
    std.debug.print("selector_point, padding_weight, powers, log2_ceil, log2_strict: {d} random cases agree\n", .{cases});
}

test "benchmark: eq_kernel and multilinear_eval at 2^16" {
    const n = 16;
    const len = 1 << n;
    var prng = std.Random.DefaultPrng.init(7);
    const rng = prng.random();
    var point: [n]E = undefined;
    for (&point) |*x| x.* = .{ .c0 = rng.int(u64), .c1 = rng.int(u64) };
    const mle = try std.heap.page_allocator.alloc(E, len);
    const a = try std.heap.page_allocator.alloc(E, len);
    const b = try std.heap.page_allocator.alloc(E, len);
    for (mle) |*x| x.* = .{ .c0 = rng.int(u64), .c1 = rng.int(u64) };
    const reps = 50;
    var best = [4]u64{ ~@as(u64, 0), ~@as(u64, 0), ~@as(u64, 0), ~@as(u64, 0) };
    var sink: u64 = 0;
    for (0..reps) |_| {
        var t = now();
        pm_eq_kernel(&point, n, a.ptr);
        best[0] = @min(best[0], now() - t);
        t = now();
        lm_eq_kernel(&point, n, b.ptr);
        best[1] = @min(best[1], now() - t);
        @memcpy(a, mle);
        t = now();
        sink +%= pm_multilinear_eval(a.ptr, len, &point, n).c0;
        best[2] = @min(best[2], now() - t);
        t = now();
        sink +%= lm_multilinear_eval(mle.ptr, &point, n, b.ptr).c0;
        best[3] = @min(best[3], now() - t);
    }
    std.debug.print("2^16, best of {d}, ns/entry: eq_kernel Pulse {d:.2} Low* {d:.2}; multilinear_eval Pulse {d:.2} Low* {d:.2} ({d})\n", .{
        reps,
        @as(f64, @floatFromInt(best[0])) / len, @as(f64, @floatFromInt(best[1])) / len,
        @as(f64, @floatFromInt(best[2])) / len, @as(f64, @floatFromInt(best[3])) / len, sink & 1,
    });
}

fn now() u64 {
    var ts: std.c.timespec = undefined;
    _ = std.c.clock_gettime(.MONOTONIC, &ts);
    return @as(u64, @intCast(ts.sec)) * 1_000_000_000 + @as(u64, @intCast(ts.nsec));
}
