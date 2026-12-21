//! The whole verifier on every fixture, Pulse (`LeanVm.Verifier.verify`) against Low* (`Lowstar_Verifier_verify`),
//! each from the bytes: the IV from the bytecode, the wire decoded, the walk. Median of 11 alternating trials per
//! fixture; each trial times `reps` runs.

const std = @import("std");

extern fn p_verify(words: [*]const u64, len: usize, public_input: *const [4]u64, wire: [*]const u8, wlen: usize) bool;
extern fn l_verify_init() void;
extern fn l_verify(words: [*]const u64, len: u32, public_input: *const [32]u8, wire: [*]const u8, wlen: u32) u8;

const fixtures = "fixtures";
const trials = 11;
const reps = 20;

fn now() u64 {
    var ts: std.c.timespec = undefined;
    _ = std.c.clock_gettime(.MONOTONIC, &ts);
    return @as(u64, @intCast(ts.sec)) * std.time.ns_per_s + @as(u64, @intCast(ts.nsec));
}

fn median(xs: *[trials]f64) f64 {
    std.mem.sort(f64, xs, {}, std.sort.asc(f64));
    return xs[trials / 2];
}

pub fn main(init: std.process.Init) !void {
    const a = init.gpa;
    const io = init.io;
    l_verify_init();
    var dir = try std.Io.Dir.cwd().openDir(io, fixtures, .{ .iterate = true });
    defer dir.close(io);
    var names: std.ArrayList([]const u8) = .empty;
    var it = dir.iterate();
    while (try it.next(io)) |entry| {
        if (entry.kind == .directory) try names.append(a, try a.dupe(u8, entry.name));
    }
    std.mem.sort([]const u8, names.items, {}, struct {
        fn lt(_: void, x: []const u8, y: []const u8) bool {
            return std.mem.lessThan(u8, x, y);
        }
    }.lt);
    std.debug.print("| Fixture | Words | Proof bytes | Low* µs | Pulse µs | Pulse / Low* |\n| --- | ---: | ---: | ---: | ---: | ---: |\n", .{});
    for (names.items) |name| {
        var case = try dir.openDir(io, name, .{});
        defer case.close(io);
        const bytecode = try case.readFileAlloc(io, "bytecode.bin", a, .unlimited);
        const public_input = try case.readFileAlloc(io, "public_input.bin", a, .unlimited);
        const wire = try case.readFileAlloc(io, "proof.wire", a, .unlimited);
        const words = try a.alloc(u64, bytecode.len / 8);
        for (words, 0..) |*w, i| w.* = std.mem.readInt(u64, bytecode[8 * i ..][0..8], .little);
        const pb: *const [32]u8 = public_input[0..32];
        var pw: [4]u64 = undefined;
        for (&pw, 0..) |*x, i| x.* = std.mem.readInt(u64, pb[8 * i ..][0..8], .little);

        if (!p_verify(words.ptr, words.len, &pw, wire.ptr, wire.len)) return error.PulseRejects;
        if (l_verify(words.ptr, @intCast(words.len), pb, wire.ptr, @intCast(wire.len)) != 0) return error.LowstarRejects;

        var tp: [trials]f64 = undefined;
        var tl: [trials]f64 = undefined;
        for (0..trials) |t| {
            var s = now();
            for (0..reps) |_| std.mem.doNotOptimizeAway(l_verify(words.ptr, @intCast(words.len), pb, wire.ptr, @intCast(wire.len)));
            tl[t] = @as(f64, @floatFromInt(now() - s)) / (1000.0 * reps);
            s = now();
            for (0..reps) |_| std.mem.doNotOptimizeAway(p_verify(words.ptr, words.len, &pw, wire.ptr, wire.len));
            tp[t] = @as(f64, @floatFromInt(now() - s)) / (1000.0 * reps);
        }
        const ml = median(&tl);
        const mp = median(&tp);
        std.debug.print("| {s} | {d} | {d} | {d:.0} | {d:.0} | {d:.2} |\n", .{ name, words.len, wire.len, ml, mp, mp / ml });
    }
}
