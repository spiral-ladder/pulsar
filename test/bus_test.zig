//! Differential tests of the Pulse bus (`dist-bus/LeanVm.c`: `LeanVm.Bus.verify_bus_balance_impl`, then the table
//! phase's challenge and `LeanVm.Bus.TableRun.table_sumcheck_impl`) against the Low* bus and table sumcheck
//! (`Lowstar_Verifier_run_bus`, `Lowstar_Verifier_run_tables`).
//!
//! Every fixture is a real proof. The Low* verifier runs it whole, with a hook that snapshots its context when it
//! reaches the bus; both sides then run the bus and the table sumcheck from that snapshot. Honest runs must accept
//! on both sides and end in the same transcript, having read the same scalars, with the same GKR point and values,
//! totals, table point and evaluations. Then mutations of the stream after the snapshot, the scalars the bus and the
//! tables claim, the transcript and the announced sizes: both sides must agree on accept or reject. The last test
//! times the step on both sides.

const std = @import("std");

const E = extern struct { c0: u64, c1: u64 };

extern fn l_decode(len: u32, bytes: [*]const u8, cap: u32, stream: [*]E, meta: *[48]u32, words: [*]u64, sib: [*]u8, slen: *u32, nph: *u32) bool;
extern fn l_iv(len: u32, words: [*]const u64, iv: *[32]u8) void;
extern fn l_verify_snap(stream: [*]E, slen: u32, meta: *[48]u32, nph: u32, words: [*]u64, sib: [*]u8, plen: u32, prog: [*]const u64, iv: *const [32]u8, pubi: [*]const u8, taken: *c_int) u8;
extern fn l_snap(ts: *[44]u64, lm: *u32, lb: *u32, heights: *[6]u32, rows: *[6]u64) void;
extern fn l_bus(stream: [*]E, slen: u32, meta: *[48]u32, nph: u32, words: [*]u64, sib: [*]u8, plen: u32, prog: [*]const u64, ts: *const [44]u64, lm: u32, lb: u32, heights: *const [6]u32, rows: *const [6]u64, ts_out: *[44]u64) u8;
extern fn l_restore(ts: *const [44]u64, lm: u32, lb: u32, heights: *const [6]u32, rows: *const [6]u64) void;
extern fn l_run(stream: [*]E, slen: u32, meta: *[48]u32, nph: u32, words: [*]u64, sib: [*]u8, plen: u32, prog: [*]const u64, ts_out: *[44]u64) u8;
extern fn l_values(zeta: *[63]E, values: *[3]E, totals: *[3]E, tpoint: *[30]E, evals: *[153]E) void;
extern fn p_bus(ts: *const [44]u64, stream: [*]const E, slen: u32, lm: u32, lb: u32, heights: *const [6]u32, rows: *const [6]u64, words: [*]const u64, wlen: u32) c_int;
extern fn p_values(zeta: *[63]E, values: *[3]E, totals: *[3]E, tpoint: *[30]E, evals: *[153]E, depth: *u32) void;
extern fn p_offsets(reads: *u32, end: *u32) void;
extern fn p_same_ts(ts: *const [44]u64) bool;

const fixtures = "fixtures";
const cases_per_fixture = 1200;
const cap = 1 << 20;
const words_len = 133120;
const sib_len = 2097152;
const kinds = 12;

const Proof = struct {
    stream: []E,
    meta: [48]u32 = undefined,
    words: []u64,
    sib: []u8,
    slen: u32 = 0,
    nph: u32 = 0,
};

const Snap = struct {
    ts: [44]u64 = undefined,
    lm: u32 = 0,
    lb: u32 = 0,
    heights: [6]u32 = undefined,
    rows: [6]u64 = undefined,
};

const Sizes = struct { lm: u32, lb: u32, heights: [6]u32, rows: [6]u64 };

const Outcome = struct { lowstar: bool, pulse: bool, same_ts: bool, same_values: bool };

fn eqE(a: []const E, b: []const E) bool {
    return std.mem.eql(u8, std.mem.sliceAsBytes(a), std.mem.sliceAsBytes(b));
}

fn maxHeight(h: [6]u32) u32 {
    var m: u32 = 0;
    for (h) |x| m = @max(m, x);
    return m;
}

/// The bus and the table sumcheck from the snapshot on both sides.
fn both(p: *Proof, f: *const Fixture, ts: *const [44]u64, z: Sizes) Outcome {
    var ts_out: [44]u64 = undefined;
    const lst = l_bus(p.stream.ptr, p.slen, &p.meta, p.nph, p.words.ptr, p.sib.ptr, @intCast(f.prog.len), f.prog.ptr, ts, z.lm, z.lb, &z.heights, &z.rows, &ts_out);
    const pst = p_bus(ts, p.stream.ptr, p.slen, z.lm, z.lb, &z.heights, &z.rows, f.prog.ptr, @intCast(f.prog.len));
    var same_values = true;
    if (lst == 0 and pst == 0) {
        var lz: [63]E = undefined;
        var lv: [3]E = undefined;
        var lt: [3]E = undefined;
        var lp: [30]E = undefined;
        var le: [153]E = undefined;
        var pz: [63]E = undefined;
        var pv: [3]E = undefined;
        var pt: [3]E = undefined;
        var pp: [30]E = undefined;
        var pe: [153]E = undefined;
        var depth: u32 = 0;
        l_values(&lz, &lv, &lt, &lp, &le);
        p_values(&pz, &pv, &pt, &pp, &pe, &depth);
        const n = maxHeight(z.heights);
        same_values = eqE(lz[0..depth], pz[0..depth]) and eqE(&lv, &pv) and eqE(&lt, &pt) and eqE(lp[0..n], pp[0..n]) and eqE(&le, &pe);
    }
    return .{ .lowstar = lst == 0, .pulse = pst == 0, .same_ts = p_same_ts(&ts_out), .same_values = same_values };
}

fn now() u64 {
    var ts: std.c.timespec = undefined;
    _ = std.c.clock_gettime(.MONOTONIC, &ts);
    return @as(u64, @intCast(ts.sec)) * std.time.ns_per_s + @as(u64, @intCast(ts.nsec));
}

const Fixture = struct { name: []u8, prog: []u64, iv: [32]u8, pubi: []u8, wire: []u8 };

fn loadFixtures(a: std.mem.Allocator, io: std.Io) !std.ArrayList(Fixture) {
    var list: std.ArrayList(Fixture) = .empty;
    var dir = try std.Io.Dir.cwd().openDir(io, fixtures, .{ .iterate = true });
    defer dir.close(io);
    var it = dir.iterate();
    while (try it.next(io)) |entry| {
        if (entry.kind != .directory) continue;
        var case = try dir.openDir(io, entry.name, .{});
        defer case.close(io);
        const bytecode = try case.readFileAlloc(io, "bytecode.bin", a, .unlimited);
        defer a.free(bytecode);
        const prog = try a.alloc(u64, bytecode.len / 8);
        for (prog, 0..) |*w, i| w.* = std.mem.readInt(u64, bytecode[8 * i ..][0..8], .little);
        var f: Fixture = .{
            .name = try a.dupe(u8, entry.name),
            .prog = prog,
            .iv = undefined,
            .pubi = try case.readFileAlloc(io, "public_input.bin", a, .unlimited),
            .wire = try case.readFileAlloc(io, "proof.wire", a, .unlimited),
        };
        l_iv(@intCast(prog.len), prog.ptr, &f.iv);
        try list.append(a, f);
    }
    std.mem.sort(Fixture, list.items, {}, struct {
        fn lt(_: void, x: Fixture, y: Fixture) bool {
            return std.mem.lessThan(u8, x.name, y.name);
        }
    }.lt);
    return list;
}

fn freeFixtures(a: std.mem.Allocator, list: *std.ArrayList(Fixture)) void {
    for (list.items) |f| {
        a.free(f.name);
        a.free(f.prog);
        a.free(f.pubi);
        a.free(f.wire);
    }
    list.deinit(a);
}

/// Decode and run the Low* verifier with the snapshot hook.
fn prepare(f: *const Fixture, p: *Proof, s: *Snap) !void {
    try std.testing.expect(l_decode(@intCast(f.wire.len), f.wire.ptr, cap, p.stream.ptr, &p.meta, p.words.ptr, p.sib.ptr, &p.slen, &p.nph));
    var taken: c_int = 0;
    const st = l_verify_snap(p.stream.ptr, p.slen, &p.meta, p.nph, p.words.ptr, p.sib.ptr, @intCast(f.prog.len), f.prog.ptr, &f.iv, f.pubi.ptr, &taken);
    try std.testing.expectEqual(@as(u8, 0), st);
    try std.testing.expect(taken != 0);
    l_snap(&s.ts, &s.lm, &s.lb, &s.heights, &s.rows);
    try std.testing.expectEqual(@as(usize, 1) << @intCast(s.lb + 4), f.prog.len);
}

fn flipU64(r: std.Random, x: *u64) void {
    x.* ^= @as(u64, 1) << r.int(u6);
}

fn flipE(r: std.Random, x: *E) void {
    if (r.boolean()) flipU64(r, &x.c0) else flipU64(r, &x.c1);
}

/// A size moved by one, two or to a random value in `0..=30`.
fn moveSize(r: std.Random, v: u32) u32 {
    return switch (r.uintLessThan(u8, 5)) {
        0 => if (v > 0) v - 1 else v + 1,
        1 => @min(v + 1, 30),
        2 => if (v > 1) v - 2 else v + 2,
        3 => @min(v + 2, 30),
        else => r.uintAtMost(u32, 30),
    };
}

test "bus: Pulse against Low* from the bus snapshot of every fixture" {
    const a = std.testing.allocator;
    const io = std.testing.io;
    var fx = try loadFixtures(a, io);
    defer freeFixtures(a, &fx);
    var p: Proof = .{ .stream = try a.alloc(E, cap), .words = try a.alloc(u64, words_len), .sib = try a.alloc(u8, sib_len) };
    defer {
        a.free(p.stream);
        a.free(p.words);
        a.free(p.sib);
    }
    var prng = std.Random.DefaultPrng.init(0xb05_2026);
    const r = prng.random();
    var count: [kinds][2]usize = @splat(.{ 0, 0 });
    var total: usize = 0;

    for (fx.items) |*f| {
        var s: Snap = .{};
        try prepare(f, &p, &s);
        const off0: usize = @intCast(s.ts[41]);
        const z0: Sizes = .{ .lm = s.lm, .lb = s.lb, .heights = s.heights, .rows = s.rows };
        // The honest run: where the reads and the table sumcheck end.
        const honest = both(&p, f, &s.ts, z0);
        try std.testing.expect(honest.lowstar and honest.pulse and honest.same_ts and honest.same_values);
        var off_reads: u32 = 0;
        var off_end: u32 = 0;
        p_offsets(&off_reads, &off_end);
        try std.testing.expect(off0 < off_reads and off_reads + 153 <= off_end);

        var c: usize = 0;
        while (c < cases_per_fixture) : (c += 1) {
            const kind = c % kinds;
            var ts = s.ts;
            var z = z0;
            const slen0 = p.slen;
            var undo_at: usize = 0;
            var undo_e: E = undefined;
            switch (kind) {
                0 => {},
                // A bit of a scalar the bus or the tables read.
                1 => {
                    undo_at = off0 + r.uintLessThan(usize, off_end - off0);
                    undo_e = p.stream[undo_at];
                    flipE(r, &p.stream[undo_at]);
                },
                // A bit of a claimed value: the memory image, the final counts, the share, the slot polynomial,
                // the bytecode's value (the last 14 scalars of the reads), or a table's evaluation.
                2 => {
                    undo_at = if (r.boolean()) off_reads - 1 - r.uintLessThan(usize, 14) else off_end - 1 - r.uintLessThan(usize, 153);
                    undo_e = p.stream[undo_at];
                    flipE(r, &p.stream[undo_at]);
                },
                // A scalar the bus reads set to zero.
                3 => {
                    undo_at = off0 + r.uintLessThan(usize, off_reads - off0);
                    undo_e = p.stream[undo_at];
                    p.stream[undo_at] = .{ .c0 = 0, .c1 = 0 };
                },
                // The stream cut inside the bus or the tables.
                4 => p.slen = @intCast(off0 + r.uintLessThan(usize, off_end - off0)),
                // A bit of the transcript (lanes, waiting scalars).
                5 => {
                    const at = r.uintLessThan(usize, 25 + 3 * @as(usize, @intCast(ts[37])));
                    flipU64(r, &ts[at]);
                },
                // A table's height.
                6 => {
                    const t = r.uintLessThan(usize, 6);
                    z.heights[t] = moveSize(r, z.heights[t]);
                },
                // A table's row count, at most `2^height`.
                7 => {
                    const t = r.uintLessThan(usize, 6);
                    const top: u64 = @as(u64, 1) << @intCast(z.heights[t]);
                    z.rows[t] = switch (r.uintLessThan(u8, 3)) {
                        0 => if (z.rows[t] > 0) z.rows[t] - 1 else 1,
                        1 => @min(z.rows[t] + 1, top),
                        else => r.uintAtMost(u64, top),
                    };
                },
                // The memory's log-size.
                8 => z.lm = moveSize(r, z.lm),
                // Two heights swapped.
                9 => {
                    const t = r.uintLessThan(usize, 6);
                    const u = r.uintLessThan(usize, 6);
                    std.mem.swap(u32, &z.heights[t], &z.heights[u]);
                },
                // A bit of an evaluation and a height together.
                10 => {
                    undo_at = off_end - 1 - r.uintLessThan(usize, 153);
                    undo_e = p.stream[undo_at];
                    flipE(r, &p.stream[undo_at]);
                    const t = r.uintLessThan(usize, 6);
                    z.heights[t] = moveSize(r, z.heights[t]);
                },
                // A scalar past the table sumcheck: never read.
                11 => if (off_end < p.slen) {
                    undo_at = off_end + r.uintLessThan(usize, p.slen - off_end);
                    undo_e = p.stream[undo_at];
                    flipE(r, &p.stream[undo_at]);
                } else {
                    undo_at = off_end;
                    undo_e = p.stream[undo_at];
                },
                else => unreachable,
            }

            const out = both(&p, f, &ts, z);
            total += 1;
            if (out.lowstar != out.pulse) {
                std.debug.print("{s}: kind {d} case {d}: lowstar {} pulse {}\n", .{ f.name, kind, c, out.lowstar, out.pulse });
                return error.Disagree;
            }
            if (out.pulse) {
                count[kind][0] += 1;
                if (!out.same_ts or !out.same_values) {
                    std.debug.print("{s}: kind {d} case {d}: transcript {} values {}\n", .{ f.name, kind, c, out.same_ts, out.same_values });
                    return error.Disagree;
                }
            } else count[kind][1] += 1;
            if (kind == 0 or kind == 11) try std.testing.expect(out.pulse);

            switch (kind) {
                1, 2, 3, 10, 11 => p.stream[undo_at] = undo_e,
                else => {},
            }
            p.slen = slen0;
        }
        std.debug.print("{s:<24} log_memory {d:>2} log_bytecode {d:>2} heights {any}: honest accepted on both sides\n", .{ f.name, s.lm, s.lb, s.heights });
    }
    std.debug.print("{d} cases, no disagreement\n", .{total});
    const names = [_][]const u8{ "honest", "read scalar bit", "claimed value bit", "read scalar zeroed", "stream cut", "transcript bit", "table height", "table rows", "log memory", "heights swapped", "evaluation + height", "unread scalar bit" };
    for (count, 0..) |cnt, k| std.debug.print("  {d:>2} {s:<20} both accept {d:>5}  both reject {d:>5}\n", .{ k, names[k], cnt[0], cnt[1] });
}

test "bus: time the bus and the table sumcheck, Pulse against Low*" {
    const a = std.testing.allocator;
    const io = std.testing.io;
    var fx = try loadFixtures(a, io);
    defer freeFixtures(a, &fx);
    var p: Proof = .{ .stream = try a.alloc(E, cap), .words = try a.alloc(u64, words_len), .sib = try a.alloc(u8, sib_len) };
    defer {
        a.free(p.stream);
        a.free(p.words);
        a.free(p.sib);
    }
    const trials = 11;
    for (fx.items) |*f| {
        var s: Snap = .{};
        try prepare(f, &p, &s);
        var lt: [trials]u64 = undefined;
        var pt: [trials]u64 = undefined;
        for (0..trials) |t| {
            var ts_out: [44]u64 = undefined;
            l_restore(&s.ts, s.lm, s.lb, &s.heights, &s.rows);
            const t0 = now();
            const lst = l_run(p.stream.ptr, p.slen, &p.meta, p.nph, p.words.ptr, p.sib.ptr, @intCast(f.prog.len), f.prog.ptr, &ts_out);
            const t1 = now();
            const pst = p_bus(&s.ts, p.stream.ptr, p.slen, s.lm, s.lb, &s.heights, &s.rows, f.prog.ptr, @intCast(f.prog.len));
            const t2 = now();
            try std.testing.expect(lst == 0 and pst == 0);
            lt[t] = t1 - t0;
            pt[t] = t2 - t1;
        }
        std.mem.sort(u64, &lt, {}, std.sort.asc(u64));
        std.mem.sort(u64, &pt, {}, std.sort.asc(u64));
        const lm = @as(f64, @floatFromInt(lt[trials / 2])) / 1e3;
        const pm = @as(f64, @floatFromInt(pt[trials / 2])) / 1e3;
        std.debug.print("{s:<24} log_bytecode {d:>2}  Low* {d:>9.1} us  Pulse {d:>9.1} us  Pulse/Low* {d:.2}\n", .{ f.name, s.lb, lm, pm, pm / lm });
    }
}
