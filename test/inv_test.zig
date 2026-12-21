//! Differential test of the Pulse K inverse (`dist-inv/LeanVm.c`) against the Low* C, and `a k_inv(a) = 1`, then a
//! latency benchmark of a dependent chain of inverses for both.

const std = @import("std");

extern fn pi_k_inv(a: u64) u64;
extern fn pi_k_mul(a: u64, b: u64) u64;
extern fn pi_k_inv_chain(a: u64, n: u64) u64;
extern fn li_k_inv(a: u64) u64;
extern fn li_k_inv_chain(a: u64, n: u64) u64;

const rounds = 1_000_000;

fn check(a: u64) !void {
    const p = pi_k_inv(a);
    try std.testing.expectEqual(li_k_inv(a), p);
    try std.testing.expectEqual(@as(u64, @intFromBool(a != 0)), pi_k_mul(a, p));
}

test "k_inv agrees with Low* and inverts" {
    try check(0);
    try check(1);
    try check(~@as(u64, 0));
    for (0..64) |i| try check(@as(u64, 1) << @intCast(i));
    var prng = std.Random.DefaultPrng.init(0x1e7);
    const r = prng.random();
    for (0..rounds) |_| try check(r.int(u64));
}

const ops = 2_000_000;
const trials = 11;

fn now() u64 {
    var ts: std.c.timespec = undefined;
    _ = std.c.clock_gettime(.MONOTONIC, &ts);
    return @as(u64, @intCast(ts.sec)) * std.time.ns_per_s + @as(u64, @intCast(ts.nsec));
}

fn timed(chain: *const fn (u64, u64) callconv(.c) u64, checksum: *u64) f64 {
    const start = now();
    const result = chain(0x8a1d921ca352a3c3, ops);
    const elapsed = now() - start;
    std.mem.doNotOptimizeAway(result);
    checksum.* = result;
    return @as(f64, @floatFromInt(elapsed)) / @as(f64, @floatFromInt(ops));
}

fn median(values: []f64) f64 {
    std.mem.sort(f64, values, {}, std.sort.asc(f64));
    return values[values.len / 2];
}

test "k_inv latency" {
    var p: [trials]f64 = undefined;
    var l: [trials]f64 = undefined;
    var p_sum: u64 = 0;
    var l_sum: u64 = 0;
    for (0..trials) |t| {
        p[t] = timed(pi_k_inv_chain, &p_sum);
        l[t] = timed(li_k_inv_chain, &l_sum);
    }
    try std.testing.expectEqual(l_sum, p_sum);
    const pm = median(&p);
    const lm = median(&l);
    std.debug.print("k_inv (latency): Pulse {d:.2} ns/op, Low* {d:.2} ns/op, ratio {d:.2}\n", .{ pm, lm, pm / lm });
}
