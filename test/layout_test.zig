//! Differential tests of the Pulse layout C (`dist-layout/LeanVm.c`) against the Low* C: `eq_above` and
//! `stack_point` on random points, windows and indices; `stack_offsets` against a copy of the Rust's sort and against
//! the Low* stacking; `placements_of` against Low* `build_placements` and the Rust `build_layout` vectors.

const std = @import("std");

const E = extern struct { c0: u64, c1: u64 };

extern fn pl_eq_above(point: [*]const E, n: u32, variables: u32, index: u64) E;
extern fn pl_stack_point(point: [*]const E, variables: u32, index: u64, stack_log: u32, out: [*]E) void;
extern fn ll_eq_above(point: [*]const E, n: u32, variables: u32, index: u64) E;
extern fn ll_stack_point(point: [*]const E, variables: u32, index: u64, stack_log: u32, out: [*]E) void;

extern fn pl_stack_offsets(sizes: [*]u32, n: usize, top: u32, offsets: [*]u64) u32;
extern fn pl_placements_of(kappas: [*]u32, n: usize, sizes: [*]u32, offsets: [*]u64, committed: [*]bool, variables: [*]u32, index: [*]u64) u32;
extern fn ll_table_heights(log_bytecode: u32, log_memory: u64, rows: *[6]u64, heights: *[6]u32) u8;
extern fn ll_kappa(column: u32, log_memory: u32, log_bytecode: u32, heights: *[6]u32) u32;
extern fn ll_column_kind(column: u32) u8;
extern fn ll_place_sizes(log_memory: u32, log_bytecode: u32, heights: *[6]u32, offsets: *[158]u64) u64;
extern fn ll_build_placements(log_memory: u32, log_bytecode: u32, heights: *[6]u32, offsets: *[158]u64, committed: *[158]u8, variables: *[158]u32, index: *[158]u64) u32;
extern fn ll_log2_ceil(v: u64) u32;

const vectors = @import("vectors");

const rounds = 200_000;

fn word(r: std.Random) u64 {
    return switch (r.uintLessThan(u8, 8)) {
        0 => 0,
        1 => 1,
        2 => ~@as(u64, 0),
        else => r.int(u64),
    };
}

test "eq_above agrees with Low*" {
    var prng = std.Random.DefaultPrng.init(0x1a7);
    const r = prng.random();
    var point: [64]E = undefined;
    for (0..rounds) |_| {
        const n = r.uintAtMost(u32, 64);
        const variables = r.uintAtMost(u32, n);
        for (point[0..n]) |*x| x.* = .{ .c0 = word(r), .c1 = word(r) };
        const index = word(r);
        const p = pl_eq_above(&point, n, variables, index);
        const l = ll_eq_above(&point, n, variables, index);
        try std.testing.expectEqual(l, p);
    }
}

test "stack_point agrees with Low*" {
    var prng = std.Random.DefaultPrng.init(0x5ac);
    const r = prng.random();
    var point: [64]E = undefined;
    var out_p: [64]E = undefined;
    var out_l: [64]E = undefined;
    for (0..rounds) |_| {
        const stack_log = r.uintAtMost(u32, 64);
        const variables = r.uintAtMost(u32, stack_log);
        for (point[0..variables]) |*x| x.* = .{ .c0 = word(r), .c1 = word(r) };
        const index = word(r);
        pl_stack_point(&point, variables, index, stack_log, &out_p);
        ll_stack_point(&point, variables, index, stack_log, &out_l);
        try std.testing.expectEqualSlices(E, out_l[0..stack_log], out_p[0..stack_log]);
    }
}

/// `stack_offsets` as the Rust writes it: sort by size descending, then index; lay the blocks end to end.
fn rust_stack_offsets(sizes: []const u32, offsets: []u64, order: []usize) u32 {
    for (order, 0..) |*o, i| o.* = i;
    const Ctx = struct {
        sizes: []const u32,
        fn less(ctx: @This(), a: usize, b: usize) bool {
            return ctx.sizes[a] > ctx.sizes[b] or (ctx.sizes[a] == ctx.sizes[b] and a < b);
        }
    };
    std.mem.sort(usize, order, Ctx{ .sizes = sizes }, Ctx.less);
    var total: u64 = 0;
    for (order) |i| {
        offsets[i] = total;
        total += @as(u64, 1) << @intCast(sizes[i]);
    }
    return if (total <= 1) 0 else 64 - @clz(total - 1);
}

test "stack_offsets agrees with the Rust sort" {
    var prng = std.Random.DefaultPrng.init(0x50f);
    const r = prng.random();
    var sizes: [300]u32 = undefined;
    var off_p: [300]u64 = undefined;
    var off_r: [300]u64 = undefined;
    var order: [300]usize = undefined;
    for (0..100_000) |case| {
        const n = r.uintAtMost(usize, 300);
        const top = r.uintAtMost(u32, 40);
        // A few distinct sizes, so ties are common.
        const spread = r.uintAtMost(u32, top);
        for (sizes[0..n]) |*x| x.* = top - r.uintAtMost(u32, spread);
        const log_p = pl_stack_offsets(&sizes, n, top, &off_p);
        const log_r = rust_stack_offsets(sizes[0..n], &off_r, order[0..n]);
        errdefer std.debug.print("case {d} n {d} top {d}\n", .{ case, n, top });
        try std.testing.expectEqual(log_r, log_p);
        try std.testing.expectEqualSlices(u64, off_r[0..n], off_p[0..n]);
    }
}

/// Random announced sizes: memory, bytecode and table heights, the KECCAK height at least its floor of 9.
fn random_shape(r: std.Random, heights: *[6]u32) struct { log_memory: u32, log_bytecode: u32 } {
    for (heights, 0..) |*h, t| h.* = if (t == 5) 9 + r.uintAtMost(u32, 21) else r.uintAtMost(u32, 30);
    return .{ .log_memory = 1 + r.uintAtMost(u32, 29), .log_bytecode = r.uintAtMost(u32, 30) };
}

test "stack_offsets agrees with the Low* stacking" {
    var prng = std.Random.DefaultPrng.init(0x57a);
    const r = prng.random();
    for (0..20_000) |case| {
        var heights: [6]u32 = undefined;
        const shape = random_shape(r, &heights);
        var ll_offsets: [158]u64 = undefined;
        const total = ll_place_sizes(shape.log_memory, shape.log_bytecode, &heights, &ll_offsets);
        var sizes: [158]u32 = undefined;
        var columns: [158]u32 = undefined;
        var n: usize = 0;
        for (0..158) |c| {
            if (ll_column_kind(@intCast(c)) == 0) {
                sizes[n] = ll_kappa(@intCast(c), shape.log_memory, shape.log_bytecode, &heights);
                columns[n] = @intCast(c);
                n += 1;
            }
        }
        var off_p: [158]u64 = undefined;
        const log_p = pl_stack_offsets(&sizes, n, 36, &off_p);
        errdefer std.debug.print("case {d}\n", .{case});
        try std.testing.expectEqual(ll_log2_ceil(total), log_p);
        for (0..n) |j| try std.testing.expectEqual(ll_offsets[columns[j]], off_p[j]);
    }
}

fn expect_placements(kappas: *[158]u32, want_log: u32, want_committed: *const [158]u8, want_variables: *const [158]u32, want_index: *const [158]u64) !void {
    var sizes: [158]u32 = undefined;
    var offsets: [158]u64 = undefined;
    var committed: [158]bool = undefined;
    var variables: [158]u32 = undefined;
    var index: [158]u64 = undefined;
    const log = pl_placements_of(kappas, 158, &sizes, &offsets, &committed, &variables, &index);
    try std.testing.expectEqual(want_log, log);
    for (0..158) |c| {
        errdefer std.debug.print("column {d}\n", .{c});
        try std.testing.expectEqual(want_committed[c] == 1, committed[c]);
        if (committed[c]) {
            try std.testing.expectEqual(want_variables[c], variables[c]);
            try std.testing.expectEqual(want_index[c], index[c]);
        }
    }
}

test "placements_of agrees with Low* build_placements" {
    var prng = std.Random.DefaultPrng.init(0x91a);
    const r = prng.random();
    for (0..20_000) |case| {
        var heights: [6]u32 = undefined;
        const shape = random_shape(r, &heights);
        var kappas: [158]u32 = undefined;
        for (&kappas, 0..) |*k, c| k.* = ll_kappa(@intCast(c), shape.log_memory, shape.log_bytecode, &heights);
        var offsets: [158]u64 = undefined;
        var committed: [158]u8 = undefined;
        var variables: [158]u32 = undefined;
        var index: [158]u64 = undefined;
        const log = ll_build_placements(shape.log_memory, shape.log_bytecode, &heights, &offsets, &committed, &variables, &index);
        errdefer std.debug.print("case {d}\n", .{case});
        try expect_placements(&kappas, log, &committed, &variables, &index);
    }
}

test "placements_of matches the Rust build_layout vectors" {
    for (vectors.layout_vectors, 0..) |v, case| {
        errdefer std.debug.print("vector {d}\n", .{case});
        var rows = v.rows;
        var heights: [6]u32 = undefined;
        try std.testing.expectEqual(@as(u8, 0), ll_table_heights(v.log_bytecode, v.log_memory, &rows, &heights));
        var kappas: [158]u32 = undefined;
        for (&kappas, 0..) |*k, c| k.* = ll_kappa(@intCast(c), @intCast(v.log_memory), v.log_bytecode - 4, &heights);
        var committed: [158]u8 = undefined;
        var variables: [158]u32 = undefined;
        var index: [158]u64 = undefined;
        try std.testing.expectEqual(@as(usize, 158), v.placements.len);
        for (v.placements, 0..) |p, c| {
            committed[c] = @intFromBool(p.committed);
            variables[c] = p.variables;
            index[c] = p.index;
        }
        try expect_placements(&kappas, v.stack_log, &committed, &variables, &index);
    }
}
