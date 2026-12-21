//! Differential tests of the Pulse WHIR opening (`dist-whir/LeanVm.c`, `LeanVm.Whir.verify_stacked_opening_impl`
//! and `whir_finish`) against the Low* stacked opening (`Lowstar_Verifier_stacked_opening`).
//!
//! Every fixture is a real proof. The Low* verifier runs it whole, with a hook that snapshots its context when it
//! reaches the stacked opening; both sides then run the stacked opening from that snapshot: the Pulse side up to the
//! terminal check, whose basis value comes from the Low* `evaluate_basis` at the Pulse side's rotated point, then
//! `whir_finish`. Honest runs must accept on both sides and end in the same transcript (lanes, waiting scalars,
//! ground challenge, stream and opening offsets) with the same rotated point. Then mutations of the stream after the
//! snapshot, the openings, the root, the claims' values and the transcript: both sides must agree on accept or reject.
//! The last test times the stacked opening on both sides.

const std = @import("std");

const E = extern struct { c0: u64, c1: u64 };

extern fn l_decode(len: u32, bytes: [*]const u8, cap: u32, stream: [*]E, meta: *[48]u32, words: [*]u64, sib: [*]u8, slen: *u32, nph: *u32) bool;
extern fn l_iv(len: u32, words: [*]const u64, iv: *[32]u8) void;
extern fn l_verify_snap(stream: [*]E, slen: u32, meta: *[48]u32, nph: u32, words: [*]u64, sib: [*]u8, plen: u32, prog: [*]const u64, iv: *const [32]u8, pubi: [*]const u8, taken: *c_int) u8;
extern fn l_snap(stack_log: *u32, rate: *u32, n: *u32, ts: *[44]u64, root: *[32]u8, values: [*]E) void;
extern fn l_stacked(stream: [*]E, slen: u32, meta: *[48]u32, nph: u32, words: [*]u64, sib: [*]u8, ts: *const [44]u64, root: *const [32]u8, values: [*]const E, ts_out: *[44]u64) u8;
extern fn l_basis(bpt: *const [30]E) E;
extern fn l_bpt(out: *[30]E) void;
extern fn p_stacked(ts: *const [44]u64, root: *const [32]u8, stack_log: u32, rate: u32, n: u32, values: [*]const E, stream: [*]const E, slen: u32, pm: *const [48]u32, nph: u32, idx: [*]const u64, lv: [*]const u64, sb: [*]const u8, bpt: *[30]E) bool;
extern fn p_finish(b: E) bool;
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
    stack_log: u32 = 0,
    rate: u32 = 0,
    n: u32 = 0,
    ts: [44]u64 = undefined,
    root: [32]u8 = undefined,
    values: [512]E = undefined,
};

const Outcome = struct { lowstar: bool, pulse: bool, same_ts: bool, same_bpt: bool };

/// The stacked opening from the snapshot on both sides.
fn both(p: *Proof, s: *const Snap, ts: *const [44]u64, root: *const [32]u8, values: []const E) Outcome {
    var ts_out: [44]u64 = undefined;
    const lst = l_stacked(p.stream.ptr, p.slen, &p.meta, p.nph, p.words.ptr, p.sib.ptr, ts, root, values.ptr, &ts_out);
    var lbpt: [30]E = undefined;
    l_bpt(&lbpt);
    var bpt: [30]E = undefined;
    const pending = p_stacked(ts, root, s.stack_log, s.rate, s.n, values.ptr, p.stream.ptr, p.slen, &p.meta, p.nph, p.words.ptr, p.words.ptr + 2048, p.sib.ptr, &bpt);
    var pulse = false;
    var same_bpt = true;
    if (pending) {
        same_bpt = std.mem.eql(u8, std.mem.sliceAsBytes(bpt[0..s.stack_log]), std.mem.sliceAsBytes(lbpt[0..s.stack_log]));
        const b = l_basis(&bpt);
        pulse = p_finish(b);
    }
    return .{ .lowstar = lst == 0, .pulse = pulse, .same_ts = p_same_ts(&ts_out), .same_bpt = same_bpt };
}

/// Phase `i`'s six words.
fn phase(p: *const Proof, i: usize) [6]u32 {
    return p.meta[6 * i ..][0..6].*;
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
    l_snap(&s.stack_log, &s.rate, &s.n, &s.ts, &s.root, &s.values);
}

fn flipU64(r: std.Random, x: *u64) void {
    x.* ^= @as(u64, 1) << r.int(u6);
}

fn flipE(r: std.Random, x: *E) void {
    if (r.boolean()) flipU64(r, &x.c0) else flipU64(r, &x.c1);
}

test "whir: Pulse against Low* from the stacked-opening snapshot of every fixture" {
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
    var prng = std.Random.DefaultPrng.init(0x3417_2026);
    const r = prng.random();
    var count: [kinds][3]usize = @splat(.{ 0, 0, 0 });
    var total: usize = 0;

    for (fx.items) |*f| {
        var s: Snap = .{};
        try prepare(f, &p, &s);
        const off0: usize = @intCast(s.ts[41]);
        const cur0: usize = @intCast(s.ts[42]);
        try std.testing.expect(cur0 < p.nph);

        var c: usize = 0;
        while (c < cases_per_fixture) : (c += 1) {
            const kind = c % kinds;
            var ts = s.ts;
            var root = s.root;
            var values = s.values;
            const slen0 = p.slen;
            const nph0 = p.nph;
            const meta0 = p.meta;
            // A WHIR phase and one of its openings.
            const ph_i = cur0 + r.uintLessThan(usize, p.nph - cur0);
            const ph = phase(&p, ph_i);
            const j: usize = if (ph[0] > 0) r.uintLessThan(usize, ph[0]) else 0;
            var undo_at: usize = 0;
            var undo_word: u64 = 0;
            var undo_e: E = undefined;
            var undo_byte: u8 = 0;
            var applied = false;
            var swap: ?[2]usize = null;
            switch (kind) {
                0 => {},
                1 => {
                    undo_at = off0 + r.uintLessThan(usize, p.slen - off0);
                    undo_e = p.stream[undo_at];
                    flipE(r, &p.stream[undo_at]);
                },
                2 => if (ph[0] > 0 and ph[2] > 0) {
                    undo_at = 2048 + ph[4] + j * ph[2] + r.uintLessThan(usize, ph[2]);
                    undo_word = p.words[undo_at];
                    flipU64(r, &p.words[undo_at]);
                    applied = true;
                },
                3 => if (ph[0] > 0 and ph[1] > 0) {
                    undo_at = ph[5] + j * 32 * ph[1] + r.uintLessThan(usize, 32 * ph[1]);
                    undo_byte = p.sib[undo_at];
                    p.sib[undo_at] ^= @as(u8, 1) << r.int(u3);
                    applied = true;
                },
                4 => if (ph[0] > 0) {
                    undo_at = ph[3] + j;
                    undo_word = p.words[undo_at];
                    const top: u6 = @intCast(@max(ph[1], 1));
                    p.words[undo_at] ^= @as(u64, 1) << r.uintLessThan(u6, top);
                    applied = true;
                },
                5 => root[r.uintLessThan(usize, 32)] ^= @as(u8, 1) << r.int(u3),
                6 => p.slen = @intCast(off0 + r.uintLessThan(usize, p.slen - off0)),
                7 => flipE(r, &values[r.uintLessThan(usize, s.n)]),
                8 => {
                    const at = r.uintLessThan(usize, 25 + 3 * @as(usize, @intCast(ts[37])));
                    flipU64(r, &ts[at]);
                },
                9 => {
                    // Height or width one off, kept within the flat layout's bounds.
                    const field: usize = if (r.boolean()) 1 else 2;
                    const v = p.meta[6 * ph_i + field];
                    const nv: u32 = if (r.boolean() and v > 0) v - 1 else v + 1;
                    if ((field == 1 and nv <= 32) or (field == 2 and nv <= 64)) p.meta[6 * ph_i + field] = nv;
                },
                10 => p.nph -= 1,
                11 => if (ph[0] >= 2 and ph[2] > 0) {
                    const k = r.uintLessThan(usize, ph[0]);
                    if (k != j) swap = .{ j, k };
                },
                else => unreachable,
            }
            if (swap) |sw| {
                const w = ph[2];
                for (0..w) |t| std.mem.swap(u64, &p.words[2048 + ph[4] + sw[0] * w + t], &p.words[2048 + ph[4] + sw[1] * w + t]);
            }

            const out = both(&p, &s, &ts, &root, values[0..s.n]);
            total += 1;
            if (out.lowstar != out.pulse) {
                std.debug.print("{s}: kind {d} case {d}: lowstar {} pulse {}\n", .{ f.name, kind, c, out.lowstar, out.pulse });
                return error.Disagree;
            }
            if (out.pulse) {
                count[kind][0] += 1;
                if (!out.same_ts or !out.same_bpt) {
                    std.debug.print("{s}: kind {d} case {d}: transcript {} point {}\n", .{ f.name, kind, c, out.same_ts, out.same_bpt });
                    return error.Disagree;
                }
            } else count[kind][1] += 1;
            if (kind == 0) try std.testing.expect(out.pulse);

            // Undo.
            switch (kind) {
                1 => p.stream[undo_at] = undo_e,
                2, 4 => if (applied) {
                    p.words[undo_at] = undo_word;
                },
                3 => if (applied) {
                    p.sib[undo_at] = undo_byte;
                },
                else => {},
            }
            if (swap) |sw| {
                const w = ph[2];
                for (0..w) |t| std.mem.swap(u64, &p.words[2048 + ph[4] + sw[0] * w + t], &p.words[2048 + ph[4] + sw[1] * w + t]);
            }
            p.slen = slen0;
            p.nph = nph0;
            p.meta = meta0;
        }
        std.debug.print("{s:<24} stack_log {d:>2} rate {d} claims {d:>3}: honest accepted on both sides\n", .{ f.name, s.stack_log, s.rate, s.n });
    }
    std.debug.print("{d} cases, no disagreement\n", .{total});
    const names = [_][]const u8{ "honest", "stream scalar bit", "leaf word bit", "sibling byte bit", "position bit", "root bit", "stream cut", "claim value bit", "transcript bit", "height/width +-1", "last phase dropped", "two rows swapped" };
    for (count, 0..) |cnt, k| std.debug.print("  {d:>2} {s:<20} both accept {d:>5}  both reject {d:>5}\n", .{ k, names[k], cnt[0], cnt[1] });
}

test "whir: time the stacked opening, Pulse against Low*" {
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
            const t0 = now();
            const lst = l_stacked(p.stream.ptr, p.slen, &p.meta, p.nph, p.words.ptr, p.sib.ptr, &s.ts, &s.root, &s.values, &ts_out);
            const t1 = now();
            var bpt: [30]E = undefined;
            const pend = p_stacked(&s.ts, &s.root, s.stack_log, s.rate, s.n, &s.values, p.stream.ptr, p.slen, &p.meta, p.nph, p.words.ptr, p.words.ptr + 2048, p.sib.ptr, &bpt);
            const b = l_basis(&bpt);
            const fin = p_finish(b);
            const t2 = now();
            try std.testing.expect(lst == 0 and pend and fin);
            lt[t] = t1 - t0;
            pt[t] = t2 - t1;
        }
        std.mem.sort(u64, &lt, {}, std.sort.asc(u64));
        std.mem.sort(u64, &pt, {}, std.sort.asc(u64));
        const lm = @as(f64, @floatFromInt(lt[trials / 2])) / 1e3;
        const pm = @as(f64, @floatFromInt(pt[trials / 2])) / 1e3;
        std.debug.print("{s:<24} stack_log {d:>2}  Low* {d:>9.1} us  Pulse {d:>9.1} us  Pulse/Low* {d:.2}\n", .{ f.name, s.stack_log, lm, pm, pm / lm });
    }
}
