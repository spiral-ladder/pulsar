//! Differential tests of the Pulse Keccak GKR (`dist-keccakgkr/LeanVm.c`: `LeanVm.KeccakGkr.verify_keccak_impl`)
//! against the Low* one (`Lowstar_KeccakGkr_verify_keccak`), and a benchmark.
//!
//! Every fixture is a real proof. The Low* verifier runs it whole, with a hook that snapshots the transcript and the
//! step's inputs when it reaches the Keccak GKR step; both sides then run the step from that snapshot. Honest runs
//! must accept on both sides with the same word, points and slices, and end in the same transcript (lanes, waiting
//! scalars, ground challenge, stream offset), so the next challenge agrees too. Then mutations of the stream, the
//! transcript and the inputs: both sides must agree on accept or reject, and on everything above when they accept.
//! The last test times the step on both sides.

const std = @import("std");

const E = extern struct { c0: u64, c1: u64 };

extern fn p_transpose(w: [*]const E, out: [*]E) void;
extern fn l_transpose(w: [*]const E, out: [*]E) void;
extern fn p_instance_weights(s: E, mu: [*]E) void;
extern fn l_instance_weights(s: E, mu: [*]E) void;

extern fn l_fixture_count(root: [*:0]const u8) c_int;
extern fn l_fixture_name(i: c_int) [*:0]const u8;
extern fn l_run_fixture(i: c_int) c_int;
extern fn l_snapshot(ts: *[44]u64, inst: [*]E, log_steps: *u32, output: [*]E, stream_off: *u32, stream_len: *u32) c_int;
extern fn l_recorded(word: *E, out_point: [*]E, in_point: [*]E, slices: [*]E, ts_after: *[44]u64) c_int;
extern fn l_stream() [*]const E;
extern fn l_keccak(ts: *const [44]u64, stream: [*]const E, slen: u32, inst: [*]const E, log_steps: u32,
    output: [*]const E, word: *E, out_point: [*]E, in_point: [*]E, slices: [*]E, ts_after: *[44]u64) c_int;
extern fn l_sample(ts: *[44]u64) E;
extern fn l_time(ts: *const [44]u64, stream: [*]const E, slen: u32, inst: [*]const E, log_steps: u32, output: [*]const E) u64;
extern fn p_keccak(ts: *const [44]u64, stream: [*]const E, slen: u32, inst: [*]const E, log_steps: u32,
    output: [*]const E, word: *E, out_point: [*]E, in_point: [*]E, slices: [*]E) c_int;
extern fn p_same_ts(ts: *const [44]u64) c_int;
extern fn p_sample() E;
extern fn p_time(ts: *const [44]u64, stream: [*]const E, slen: u32, inst: [*]const E, log_steps: u32, output: [*]const E) u64;

const fixtures = "fixtures";
const cases_per_fixture = 1200;
const kinds = 12;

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

fn flip(x: E, r: std.Random) E {
    const b = @as(u64, 1) << r.int(u6);
    return if (r.boolean()) .{ .c0 = x.c0 ^ b, .c1 = x.c1 } else .{ .c0 = x.c0, .c1 = x.c1 ^ b };
}

test "keccak gkr: linear transpose agrees with Low*" {
    var prng = std.Random.DefaultPrng.init(41);
    const r = prng.random();
    var w: [1600]E = undefined;
    var po: [1600]E = undefined;
    var lo: [1600]E = undefined;
    for (0..2000) |_| {
        for (&w) |*x| x.* = elem(r);
        p_transpose(&w, &po);
        l_transpose(&w, &lo);
        try std.testing.expectEqualSlices(E, &lo, &po);
    }
}

test "keccak gkr: instance weights agree with Low*" {
    var prng = std.Random.DefaultPrng.init(42);
    const r = prng.random();
    var pm: [16]E = undefined;
    var lm: [16]E = undefined;
    for (0..100_000) |_| {
        const s = elem(r);
        p_instance_weights(s, &pm);
        l_instance_weights(s, &lm);
        try std.testing.expectEqualSlices(E, &lm, &pm);
    }
}

const Snapshot = struct {
    ts: [44]u64 = undefined,
    inst: [64]E = undefined,
    log_steps: u32 = 0,
    output: [25]E = undefined,
    off: u32 = 0,
    slen: u32 = 0,
};

const Outcome = struct {
    ok: c_int = 0,
    word: E = undefined,
    out_point: [70]E = undefined,
    in_point: [70]E = undefined,
    slices: [64]E = undefined,
    ts_after: [44]u64 = undefined,
    same_ts: bool = false,
    after: E = undefined,
};

fn runLowstar(s: *const Snapshot, stream: [*]const E, slen: u32) Outcome {
    var o = Outcome{};
    o.ok = l_keccak(&s.ts, stream, slen, &s.inst, s.log_steps, &s.output, &o.word, &o.out_point, &o.in_point,
        &o.slices, &o.ts_after);
    if (o.ok == 1) {
        var ts = o.ts_after;
        o.after = l_sample(&ts);
    }
    return o;
}

/// The Pulse step; on acceptance, whether its transcript is the Low* one after `l`, then the next challenge.
fn runPulse(s: *const Snapshot, stream: [*]const E, slen: u32, l: *const Outcome) Outcome {
    var o = Outcome{};
    o.ok = p_keccak(&s.ts, stream, slen, &s.inst, s.log_steps, &s.output, &o.word, &o.out_point, &o.in_point,
        &o.slices);
    if (o.ok == 1) {
        o.same_ts = p_same_ts(&l.ts_after) == 1;
        o.after = p_sample();
    }
    return o;
}

fn expectSame(l: *const Outcome, p: *const Outcome, log_steps: u32) !void {
    try std.testing.expectEqual(l.ok, p.ok);
    if (l.ok == 1) {
        try std.testing.expectEqual(l.word, p.word);
        try std.testing.expectEqualSlices(E, l.out_point[0 .. log_steps + 6], p.out_point[0 .. log_steps + 6]);
        try std.testing.expectEqualSlices(E, l.in_point[0 .. log_steps + 6], p.in_point[0 .. log_steps + 6]);
        try std.testing.expectEqualSlices(E, &l.slices, &p.slices);
        try std.testing.expect(p.same_ts);
        try std.testing.expectEqual(l.after, p.after);
    }
}

fn snapshotOf(i: c_int) !Snapshot {
    const st = l_run_fixture(i);
    if (st != 0) {
        std.debug.print("{s}: Low* verifier status {}\n", .{ l_fixture_name(i), st });
        return error.FixtureRefused;
    }
    var s = Snapshot{};
    if (l_snapshot(&s.ts, &s.inst, &s.log_steps, &s.output, &s.off, &s.slen) == 0) return error.NoSnapshot;
    return s;
}

test "keccak gkr: verify_keccak agrees with Low* on the fixtures and on mutations" {
    const n = l_fixture_count(fixtures);
    try std.testing.expect(n > 0);
    var prng = std.Random.DefaultPrng.init(43);
    const r = prng.random();
    const stream = try std.testing.allocator.alloc(E, 1 << 20);
    defer std.testing.allocator.free(stream);
    var acc: [kinds]usize = @splat(0);
    var rej: [kinds]usize = @splat(0);
    var i: c_int = 0;
    while (i < n) : (i += 1) {
        const s = try snapshotOf(i);
        const orig = l_stream()[0..s.slen];
        @memcpy(stream[0..s.slen], orig);
        // The honest step: both accept, and agree with what the whole Low* verifier saw.
        const lo = runLowstar(&s, stream.ptr, s.slen);
        const po = runPulse(&s, stream.ptr, s.slen, &lo);
        try std.testing.expectEqual(@as(c_int, 1), lo.ok);
        try expectSame(&lo, &po, s.log_steps);
        var rec = Outcome{ .ok = 1 };
        try std.testing.expectEqual(@as(c_int, 0), l_recorded(&rec.word, &rec.out_point, &rec.in_point, &rec.slices, &rec.ts_after));
        try std.testing.expectEqual(rec.word, po.word);
        try std.testing.expectEqualSlices(E, rec.in_point[0 .. s.log_steps + 6], po.in_point[0 .. s.log_steps + 6]);
        try std.testing.expectEqualSlices(E, rec.out_point[0 .. s.log_steps + 6], po.out_point[0 .. s.log_steps + 6]);
        try std.testing.expectEqualSlices(E, &rec.slices, &po.slices);
        try std.testing.expectEqualSlices(u64, &rec.ts_after, &lo.ts_after);
        const used: u32 = @intCast(lo.ts_after[41] - s.off);
        std.debug.print("{s:<24} log_steps {}, {} scalars read from offset {} of {}\n", .{ l_fixture_name(i), s.log_steps, used, s.off, s.slen });
        for (0..cases_per_fixture) |c| {
            const kind = c % kinds;
            @memcpy(stream[0..s.slen], orig);
            var m = s;
            var slen = s.slen;
            const at = s.off + r.uintLessThan(u32, used);
            switch (kind) {
                0 => {},
                1 => stream[at] = flip(stream[at], r),
                2 => stream[at] = elem(r),
                3 => stream[at] = .{ .c0 = 0, .c1 = 0 },
                4 => slen = s.off + r.uintLessThan(u32, used),
                5 => {
                    const nw: u32 = @intCast(m.ts[37]);
                    const k = r.uintLessThan(u32, 25 + 3 * nw);
                    m.ts[k] ^= @as(u64, 1) << r.int(u6);
                },
                6 => m.inst[r.uintLessThan(u32, s.log_steps)] = elem(r),
                7 => m.output[r.uintLessThan(u32, 25)] = elem(r),
                8 => {
                    var ls = 4 + r.uintLessThan(u32, 27);
                    if (ls == s.log_steps) ls = if (ls == 30) 4 else ls + 1;
                    if (ls > s.log_steps) {
                        for (s.log_steps..ls) |k| m.inst[k] = elem(r);
                    }
                    m.log_steps = ls;
                },
                9 => {
                    const b = s.off + r.uintLessThan(u32, used);
                    const t = stream[at];
                    stream[at] = stream[b];
                    stream[b] = t;
                },
                10 => if (s.slen > s.off + used) {
                    const b = s.off + used + r.uintLessThan(u32, s.slen - s.off - used);
                    stream[b] = flip(stream[b], r);
                },
                11 => {
                    stream[at] = flip(stream[at], r);
                    m.output[r.uintLessThan(u32, 25)] = elem(r);
                },
                else => unreachable,
            }
            const lc = runLowstar(&m, stream.ptr, slen);
            const pc = runPulse(&m, stream.ptr, slen, &lc);
            expectSame(&lc, &pc, m.log_steps) catch |err| {
                std.debug.print("{s}: case {} (kind {}) disagrees: Low* {}, Pulse {}\n", .{ l_fixture_name(i), c, kind, lc.ok, pc.ok });
                return err;
            };
            if (pc.ok == 1) acc[kind] += 1 else rej[kind] += 1;
        }
    }
    var total: usize = 0;
    for (0..kinds) |k| {
        std.debug.print("kind {:>2}: {:>5} both accept, {:>5} both reject\n", .{ k, acc[k], rej[k] });
        total += acc[k] + rej[k];
    }
    std.debug.print("{} cases agree\n", .{total});
}

fn lessThan(_: void, a: u64, b: u64) bool {
    return a < b;
}

test "keccak gkr: benchmark against Low*" {
    const n = l_fixture_count(fixtures);
    try std.testing.expect(n > 0);
    var i: c_int = 0;
    while (i < n) : (i += 1) {
        const s = try snapshotOf(i);
        const stream = l_stream();
        var lt: [11]u64 = undefined;
        var pt: [11]u64 = undefined;
        for (0..11) |k| {
            lt[k] = l_time(&s.ts, stream, s.slen, &s.inst, s.log_steps, &s.output);
            pt[k] = p_time(&s.ts, stream, s.slen, &s.inst, s.log_steps, &s.output);
            try std.testing.expect(lt[k] != 0 and pt[k] != 0);
        }
        std.mem.sort(u64, &lt, {}, lessThan);
        std.mem.sort(u64, &pt, {}, lessThan);
        const lm = lt[5];
        const pm = pt[5];
        std.debug.print("{s:<24} log_steps {:>2}  Low* {d:>8.1} us  Pulse {d:>8.1} us  Pulse/Low* {d:.2}\n", .{
            l_fixture_name(i), s.log_steps, @as(f64, @floatFromInt(lm)) / 1e3, @as(f64, @floatFromInt(pm)) / 1e3,
            @as(f64, @floatFromInt(pm)) / @as(f64, @floatFromInt(lm)),
        });
    }
}
