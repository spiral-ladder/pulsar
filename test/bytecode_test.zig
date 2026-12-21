const std = @import("std");
const vectors = @import("vectors");

extern fn pb_fiat_shamir_iv(out: *[32]u8, buf: [*]u8, words: [*]const u64, n: usize) void;
extern fn pb_valid_encoding(words: [*]const u64, len: usize) bool;
extern fn lb_is_valid_encoding(len: u32, words: [*]const u64) bool;
extern fn lb_fiat_shamir_iv(len: u32, words: [*]const u64, state: *[25]u64, block: *[136]u8, out: *[32]u8) void;

const E = extern struct { c0: u64, c1: u64 };
extern fn pb_bytecode_value(words: [*]const u64, len: usize, point: [*]const E, n: usize, cur: [*]E, out: *E) void;
extern fn pb_computed_bytecode_value(words: [*]const u64, len: usize, point: [*]const E, n: usize, cur: [*]E, value: *const E) bool;
extern fn lb_evaluate(len: u32, words: [*]const u64, n: u32, point: [*]const E, low_w: *[16384]E, high_w: *[16384]E, tables: *[1408]E, out: *E) u8;

fn next(s: *u64) u64 {
    s.* ^= s.* << 13;
    s.* ^= s.* >> 7;
    s.* ^= s.* << 17;
    return s.*;
}

/// The program `gen/` builds for a vector, then its point (`programWords` in `test.zig` on the `low` branch).
fn programWords(allocator: std.mem.Allocator, variables: u32, seed: u64) ![]u64 {
    var point: [32]E = undefined;
    return programAndPoint(allocator, variables, seed, point[0..0]);
}

fn programAndPoint(allocator: std.mem.Allocator, variables: u32, seed: u64, point: []E) ![]u64 {
    var state = seed *% 0x9E37_79B9_7F4A_7C15;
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

fn pulseIv(allocator: std.mem.Allocator, words: []const u64) ![32]u8 {
    const buf = try allocator.alloc(u8, 9 + 8 * words.len);
    defer allocator.free(buf);
    var iv: [32]u8 = undefined;
    pb_fiat_shamir_iv(&iv, buf.ptr, words.ptr, words.len);
    return iv;
}

test "IV matches the Rust vectors" {
    const allocator = std.testing.allocator;
    for (vectors.bytecode_vectors) |v| {
        const words = try programWords(allocator, v.variables, v.seed);
        defer allocator.free(words);
        try std.testing.expect(pb_valid_encoding(words.ptr, words.len));
        const iv = try pulseIv(allocator, words);
        try std.testing.expectEqualSlices(u8, &v.iv, &iv);
    }
    for (vectors.refused_bytecodes) |words| {
        try std.testing.expect(!pb_valid_encoding(words.ptr, words.len));
    }
}

test "IV matches the Low* port on random words" {
    const allocator = std.testing.allocator;
    var state: u64 = 0x1234_5678_9ABC_DEF1;
    var agreed: usize = 0;
    for (0..3000) |t| {
        const len = if (t < 300) t else next(&state) % 4096;
        const words = try allocator.alloc(u64, len);
        defer allocator.free(words);
        for (words) |*w| w.* = switch (next(&state) % 4) {
            0 => 0,
            1 => ~@as(u64, 0),
            else => next(&state),
        };
        const iv = try pulseIv(allocator, words);
        var st: [25]u64 = undefined;
        var block: [136]u8 = undefined;
        var lv: [32]u8 = undefined;
        lb_fiat_shamir_iv(@intCast(len), words.ptr, &st, &block, &lv);
        std.testing.expectEqualSlices(u8, &lv, &iv) catch |e| {
            std.debug.print("disagree at length {d}\n", .{len});
            return e;
        };
        agreed += 1;
    }
    std.debug.print("IV: {d} random bytecodes agree with Low*\n", .{agreed});
}

/// A random instruction, mostly well formed, with single-slot faults mixed in.
fn randomInstruction(state: *u64, slots: *[16]u64, faults: bool) void {
    @memset(slots, 0);
    const op = next(state) % 6;
    slots[3] = @as(u64, 1) << @intCast(op);
    for (4..7) |s| slots[s] = next(state);
    switch (op) {
        3 => {
            const m = next(state) % 3;
            slots[7] = if (m == 1) 1 else 0;
            slots[8] = if (m == 2) 1 else 0;
        },
        5 => {
            for (7..12) |s| slots[s] = next(state);
            slots[12] = next(state) % 2;
            slots[13] = next(state) % 2;
            const m = next(state) % 3;
            slots[14] = if (m == 0) 0 else 1;
            slots[15] = if (m == 2) 1 else 0;
        },
        else => {},
    }
    if (faults and next(state) % 8 == 0) {
        const s = next(state) % 16;
        slots[s] = switch (next(state) % 4) {
            0 => 0,
            1 => 1,
            2 => 2,
            else => next(state),
        };
    }
}

test "validity matches the Low* port" {
    const allocator = std.testing.allocator;
    var state: u64 = 0xC0FF_EE12_3456_789B;
    var accepted: usize = 0;
    var refused: usize = 0;
    for (0..20000) |t| {
        const n: usize = if (t % 5 == 0) (next(&state) % 40) else @as(usize, 1) << @intCast(next(&state) % 6);
        const extra: usize = if (t % 7 == 0) next(&state) % 16 else 0;
        const len = 16 * n + extra;
        const words = try allocator.alloc(u64, len);
        defer allocator.free(words);
        @memset(words, 0);
        var slots: [16]u64 = undefined;
        const faulty = next(&state) % 2 == 0;
        for (0..n) |pc| {
            randomInstruction(&state, &slots, faulty);
            for (0..16) |s| words[s * n + pc] = slots[s];
        }
        for (16 * n..len) |i| words[i] = next(&state) % 3;
        const p = pb_valid_encoding(words.ptr, len);
        const l = lb_is_valid_encoding(@intCast(len), words.ptr);
        std.testing.expectEqual(l, p) catch |e| {
            std.debug.print("disagree: case {d}, n {d}, len {d}\n", .{ t, n, len });
            return e;
        };
        if (p) accepted += 1 else refused += 1;
    }
    std.debug.print("validity: {d} accepted, {d} refused, all agree with Low*\n", .{ accepted, refused });
}

fn pulseValue(allocator: std.mem.Allocator, words: []const u64, point: []const E) !E {
    const cur = try allocator.alloc(E, @max(words.len / 2, 1));
    defer allocator.free(cur);
    var v: E = undefined;
    pb_bytecode_value(words.ptr, words.len, point.ptr, point.len, cur.ptr, &v);
    return v;
}

test "value matches the Rust vectors" {
    const allocator = std.testing.allocator;
    for (vectors.bytecode_vectors) |v| {
        var point: [32]E = undefined;
        const words = try programAndPoint(allocator, v.variables, v.seed, point[0..v.variables]);
        defer allocator.free(words);
        const value = try pulseValue(allocator, words, point[0..v.variables]);
        try std.testing.expectEqual(E{ .c0 = v.value[0], .c1 = v.value[1] }, value);
        const cur = try allocator.alloc(E, words.len / 2);
        defer allocator.free(cur);
        var want = E{ .c0 = v.value[0], .c1 = v.value[1] };
        try std.testing.expect(pb_computed_bytecode_value(words.ptr, words.len, &point, v.variables, cur.ptr, &want));
        want.c1 ^= 1;
        try std.testing.expect(!pb_computed_bytecode_value(words.ptr, words.len, &point, v.variables, cur.ptr, &want));
    }
}

test "value matches the Low* port on random words" {
    const allocator = std.testing.allocator;
    const low_w = try allocator.create([16384]E);
    defer allocator.destroy(low_w);
    const high_w = try allocator.create([16384]E);
    defer allocator.destroy(high_w);
    var tables: [1408]E = undefined;
    var state: u64 = 0x0DDB_A11C_AFE5_0001;
    var cases: usize = 0;
    for (0..2000) |t| {
        // Mostly small tables; every hundredth from 2^13 to 2^18, past the Low* block of 2^14.
        const n: u32 = if (t % 100 == 99) 13 + @as(u32, @intCast(next(&state) % 6)) else @intCast(next(&state) % 13);
        const len = @as(usize, 1) << @intCast(n);
        const words = try allocator.alloc(u64, len);
        defer allocator.free(words);
        // Dense, sparse and all-zero tables, words from zero, one, all ones and random.
        const density = next(&state) % 4;
        for (words) |*w| {
            const keep = switch (density) {
                0 => true,
                1 => next(&state) % 4 == 0,
                2 => next(&state) % 64 == 0,
                else => false,
            };
            w.* = if (!keep) 0 else switch (next(&state) % 4) {
                0 => 1,
                1 => ~@as(u64, 0),
                else => next(&state),
            };
        }
        var point: [18]E = undefined;
        for (point[0..n]) |*p| p.* = switch (next(&state) % 6) {
            0 => .{ .c0 = 0, .c1 = 0 },
            1 => .{ .c0 = 1, .c1 = 0 },
            else => .{ .c0 = next(&state), .c1 = next(&state) },
        };
        const p = try pulseValue(allocator, words, point[0..n]);
        var l: E = undefined;
        try std.testing.expectEqual(@as(u8, 0), lb_evaluate(@intCast(len), words.ptr, n, &point, low_w, high_w, &tables, &l));
        std.testing.expectEqual(l, p) catch |e| {
            std.debug.print("disagree: case {d}, n {d}\n", .{ t, n });
            return e;
        };
        cases += 1;
    }
    std.debug.print("value: {d} random tables agree with Low*\n", .{cases});
}
