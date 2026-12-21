//! Differential tests of the Pulse wire decoder (`dist-wire/LeanVm.c`, `LeanVm.Wire.decode`) against the Low*
//! `LeanVm.Wire.decode` (`dist/lowstar/LeanVm.c`): every real proof in the fixtures directory, then mutations of
//! each (bit flips by region, truncation, extension, every count and size field, duplicated and changed queries,
//! a phase grown to 256 and 257 openings, zeroed leading row words, swapped rows, a dropped phase). On every case the
//! two sides must agree on accept or reject, and on accept on the stream, the phase words and every phase's queries,
//! leaves and siblings.

const std = @import("std");

const E = extern struct { c0: u64, c1: u64 };

extern fn pw_decode(len: usize, bytes: [*]const u8, cap: usize, stream: [*]E, pm: *[48]u32, words: [*]u64, sib: [*]u8, slen: *usize, nph: *usize) bool;
extern fn lw_decode(len: u32, bytes: [*]const u8, cap: u32, stream: [*]E, meta: *[48]u32, words: [*]u64, sib: [*]u8, slen: *u32, nph: *u32) bool;

const fixtures = "fixtures";
const cases_per_fixture = 4300;
const cap = 1 << 20;
const words_len = 133120;
const sib_len = 2097152;

const Side = struct {
    stream: []E,
    meta: [48]u32 = undefined,
    words: []u64,
    sib: []u8,
    slen: usize = 0,
    nph: usize = 0,
    ok: bool = false,

    fn init(a: std.mem.Allocator) !Side {
        return .{
            .stream = try a.alloc(E, cap),
            .words = try a.alloc(u64, words_len),
            .sib = try a.alloc(u8, sib_len),
        };
    }

    /// Fill what an earlier case may have written with `pattern`, so a region one side forgets to write differs.
    fn poison(s: *Side, pattern: u8, ext: *const Extent) void {
        @memset(std.mem.sliceAsBytes(s.stream[0..ext.stream]), pattern);
        @memset(std.mem.sliceAsBytes(s.words[0..ext.words]), pattern);
        @memset(s.sib[0..ext.sib], pattern);
        @memset(std.mem.sliceAsBytes(&s.meta), pattern);
    }
};

/// The furthest any case has written, per buffer.
const Extent = struct {
    stream: usize = 0,
    words: usize = 2048,
    sib: usize = 0,

    fn grow(x: *Extent, s: *const Side) void {
        x.stream = @max(x.stream, s.slen);
        var p: usize = 0;
        while (p < s.nph) : (p += 1) {
            const m = s.meta[6 * p ..][0..6];
            x.words = @max(x.words, 2048 + m[4] + m[0] * m[2]);
            x.sib = @max(x.sib, m[5] + m[0] * 32 * m[1]);
        }
    }
};

const Stats = struct { cases: usize = 0, both_accept: usize = 0, both_reject: usize = 0 };

/// Run one byte string through both decoders and compare.
fn check(bytes: []const u8, pw: *Side, lw: *Side, ext: *Extent, st: *Stats, what: []const u8) !void {
    pw.poison(0xA5, ext);
    lw.poison(0x5A, ext);
    pw.ok = pw_decode(bytes.len, bytes.ptr, cap, pw.stream.ptr, &pw.meta, pw.words.ptr, pw.sib.ptr, &pw.slen, &pw.nph);
    var ls: u32 = 0;
    var ln: u32 = 0;
    lw.ok = lw_decode(@intCast(bytes.len), bytes.ptr, cap, lw.stream.ptr, &lw.meta, lw.words.ptr, lw.sib.ptr, &ls, &ln);
    lw.slen = ls;
    lw.nph = ln;
    st.cases += 1;
    if (pw.ok != lw.ok) {
        std.debug.print("accept differs ({s}): pulse {} lowstar {} len {d}\n", .{ what, pw.ok, lw.ok, bytes.len });
        return error.Disagree;
    }
    if (!pw.ok) {
        st.both_reject += 1;
        return;
    }
    st.both_accept += 1;
    try std.testing.expectEqual(lw.slen, pw.slen);
    try std.testing.expectEqual(lw.nph, pw.nph);
    try std.testing.expectEqualSlices(u8, std.mem.sliceAsBytes(lw.stream[0..lw.slen]), std.mem.sliceAsBytes(pw.stream[0..pw.slen]));
    try std.testing.expectEqualSlices(u32, lw.meta[0 .. 6 * lw.nph], pw.meta[0 .. 6 * pw.nph]);
    var p: usize = 0;
    while (p < pw.nph) : (p += 1) {
        const m = pw.meta[6 * p ..][0..6];
        const count = m[0];
        const h = m[1];
        const w = m[2];
        try std.testing.expectEqualSlices(u64, lw.words[m[3]..][0..count], pw.words[m[3]..][0..count]);
        try std.testing.expectEqualSlices(u64, lw.words[2048 + m[4] ..][0 .. count * w], pw.words[2048 + m[4] ..][0 .. count * w]);
        try std.testing.expectEqualSlices(u8, lw.sib[m[5]..][0 .. count * 32 * h], pw.sib[m[5]..][0 .. count * 32 * h]);
    }
    ext.grow(pw);
}

/// Where each field of a proof's encoding sits.
const Phase = struct { at: usize, count: u32, queries: usize, header: usize, h: u32, lw: u32, rw: u32, n: usize, rows: usize, sibs: usize, end: usize };
const Layout = struct { stream_len: u32, phase_count_at: usize, nph: usize, phases: [8]Phase };

fn rd(b: []const u8, at: usize) u32 {
    return std.mem.readInt(u32, b[at..][0..4], .little);
}

fn wr(b: []u8, at: usize, v: u32) void {
    std.mem.writeInt(u32, b[at..][0..4], v, .little);
}

/// The fields of a well-formed proof, following `Proof::from_bytes`.
fn walk(b: []const u8) Layout {
    var lay: Layout = undefined;
    lay.stream_len = rd(b, 0);
    var o: usize = 4 + 16 * @as(usize, lay.stream_len);
    lay.phase_count_at = o;
    lay.nph = rd(b, o);
    o += 4;
    for (lay.phases[0..lay.nph]) |*ph| {
        ph.at = o;
        ph.count = rd(b, o);
        ph.queries = o + 4;
        var pos: [256]u32 = undefined;
        for (0..ph.count) |j| pos[j] = rd(b, ph.queries + 4 * j);
        std.mem.sort(u32, pos[0..ph.count], {}, std.sort.asc(u32));
        var n: usize = 0;
        for (pos[0..ph.count]) |x| {
            if (n == 0 or pos[n - 1] != x) {
                pos[n] = x;
                n += 1;
            }
        }
        ph.n = n;
        ph.header = ph.queries + 4 * @as(usize, ph.count);
        ph.h = rd(b, ph.header);
        ph.lw = rd(b, ph.header + 4);
        ph.rw = rd(b, ph.header + 8);
        ph.rows = ph.header + 12;
        ph.sibs = ph.rows + 8 * @as(usize, ph.rw) * n;
        var total: usize = 0;
        var l: u5 = 0;
        while (l < ph.h) : (l += 1) {
            var nodes: [256]u32 = undefined;
            var m: usize = 0;
            for (pos[0..n]) |x| {
                const y = x >> l;
                if (m == 0 or nodes[m - 1] != y) {
                    nodes[m] = y;
                    m += 1;
                }
            }
            for (nodes[0..m]) |x| {
                if (std.mem.indexOfScalar(u32, nodes[0..m], x ^ 1) == null) total += 1;
            }
            if (l == 31) break;
        }
        ph.end = ph.sibs + 32 * total;
        o = ph.end;
    }
    return lay;
}

fn flipIn(r: std.Random, buf: []u8, lo: usize, hi: usize) void {
    if (hi <= lo) return;
    const at = r.intRangeLessThan(usize, lo, hi);
    buf[at] ^= @as(u8, 1) << r.int(u3);
}

/// `count` duplicates of the phase's first query inserted after its queries, the count raised by `count`.
fn addQueries(a: std.mem.Allocator, b: []const u8, ph: Phase, extra: usize) ![]u8 {
    const out = try a.alloc(u8, b.len + 4 * extra);
    @memcpy(out[0..ph.header], b[0..ph.header]);
    const q0 = rd(b, ph.queries);
    for (0..extra) |k| wr(out, ph.header + 4 * k, q0);
    @memcpy(out[ph.header + 4 * extra ..], b[ph.header..]);
    wr(out, ph.at, ph.count + @as(u32, @intCast(extra)));
    return out;
}

test "wire decode: Pulse against Low* on the fixtures and their mutations" {
    const a = std.testing.allocator;
    const io = std.testing.io;
    var pw = try Side.init(a);
    var lw = try Side.init(a);
    defer {
        a.free(pw.stream);
        a.free(pw.words);
        a.free(pw.sib);
        a.free(lw.stream);
        a.free(lw.words);
        a.free(lw.sib);
    }
    var ext: Extent = .{};
    var st: Stats = .{};
    var kinds: [24]Stats = @splat(.{});

    var dir = try std.Io.Dir.cwd().openDir(io, fixtures, .{ .iterate = true });
    defer dir.close(io);
    var it = dir.iterate();
    var nfix: usize = 0;
    var prng = std.Random.DefaultPrng.init(0x5EED_3141);
    const r = prng.random();
    while (try it.next(io)) |entry| {
        if (entry.kind != .directory) continue;
        var case = try dir.openDir(io, entry.name, .{});
        defer case.close(io);
        const wire = try case.readFileAlloc(io, "proof.wire", a, .unlimited);
        defer a.free(wire);
        const stream_bin = try case.readFileAlloc(io, "stream.bin", a, .unlimited);
        defer a.free(stream_bin);
        nfix += 1;

        try check(wire, &pw, &lw, &ext, &st, "honest");
        try std.testing.expect(pw.ok);
        try std.testing.expectEqualSlices(u8, stream_bin, std.mem.sliceAsBytes(pw.stream[0..pw.slen]));
        const lay = walk(wire);
        try std.testing.expectEqual(wire.len, lay.phases[lay.nph - 1].end);

        const buf = try a.alloc(u8, wire.len + 64);
        defer a.free(buf);
        var c: usize = 0;
        while (c < cases_per_fixture) : (c += 1) {
            const kind = c % 22;
            const ph = lay.phases[r.uintLessThan(usize, lay.nph)];
            @memcpy(buf[0..wire.len], wire);
            var len = wire.len;
            var owned: ?[]u8 = null;
            switch (kind) {
                0 => flipIn(r, buf, 0, len),
                1 => flipIn(r, buf, 4, lay.phase_count_at),
                2 => flipIn(r, buf, ph.at, ph.at + 4),
                3 => flipIn(r, buf, ph.header, ph.header + 12),
                4 => flipIn(r, buf, ph.queries, ph.header),
                5 => flipIn(r, buf, ph.rows, ph.sibs),
                6 => flipIn(r, buf, ph.sibs, ph.end),
                7 => len = r.uintLessThan(usize, wire.len),
                8 => len = wire.len - 1 - r.uintLessThan(usize, 40),
                9 => {
                    const extra = 1 + r.uintLessThan(usize, 64);
                    r.bytes(buf[wire.len..][0..extra]);
                    len += extra;
                },
                10 => {
                    const deltas = [_]i64{ -2, -1, 1, 2, 1000, -1000 };
                    const d = deltas[r.uintLessThan(usize, deltas.len)];
                    wr(buf, 0, @intCast(@as(i64, lay.stream_len) + d));
                },
                11 => wr(buf, lay.phase_count_at, r.uintLessThan(u32, 10)),
                12 => {
                    const vals = [_]u32{ ph.count -% 1, ph.count + 1, 0, 256, 257, r.int(u32) };
                    wr(buf, ph.at, vals[r.uintLessThan(usize, vals.len)]);
                },
                13 => {
                    const vals = [_]u32{ ph.h -% 1, ph.h + 1, 0, 32, 33, r.uintLessThan(u32, 40) };
                    wr(buf, ph.header, vals[r.uintLessThan(usize, vals.len)]);
                },
                14 => {
                    const vals = [_]u32{ ph.lw -% 1, ph.lw + 1, ph.rw, 64, 65, r.uintLessThan(u32, 70) };
                    wr(buf, ph.header + 4, vals[r.uintLessThan(usize, vals.len)]);
                },
                15 => {
                    const vals = [_]u32{ ph.rw -% 1, ph.rw + 1, 0, ph.lw, ph.lw + 1, r.uintLessThan(u32, 70) };
                    wr(buf, ph.header + 8, vals[r.uintLessThan(usize, vals.len)]);
                },
                16 => owned = try addQueries(a, wire, ph, 1 + r.uintLessThan(usize, 4)),
                17 => owned = try addQueries(a, wire, ph, (if ((c / 22) % 2 == 0) @as(usize, 256) else 257) - ph.count),
                18 => {
                    if (ph.rw > 0) {
                        for (0..ph.n) |d| @memset(buf[ph.rows + 8 * @as(usize, ph.rw) * d ..][0..8], 0);
                    }
                },
                19 => {
                    wr(buf, lay.phase_count_at, @intCast(lay.nph - 1));
                    len = lay.phases[lay.nph - 1].at;
                },
                20 => {
                    const j = r.uintLessThan(usize, ph.count);
                    const v = if (r.boolean()) r.uintLessThan(u32, @as(u32, 1) << @intCast(@min(ph.h, 31))) else (@as(u32, 1) << @intCast(@min(ph.h, 31))) + r.uintLessThan(u32, 4);
                    wr(buf, ph.queries + 4 * j, v);
                },
                21 => {
                    if (ph.n >= 2 and ph.rw > 0) {
                        const rb = 8 * @as(usize, ph.rw);
                        const d0 = r.uintLessThan(usize, ph.n);
                        const d1 = r.uintLessThan(usize, ph.n);
                        var tmp: [512]u8 = undefined;
                        @memcpy(tmp[0..rb], buf[ph.rows + rb * d0 ..][0..rb]);
                        @memcpy(buf[ph.rows + rb * d0 ..][0..rb], buf[ph.rows + rb * d1 ..][0..rb]);
                        @memcpy(buf[ph.rows + rb * d1 ..][0..rb], tmp[0..rb]);
                    }
                },
                else => unreachable,
            }
            const bytes = if (owned) |o| o else buf[0..len];
            var ks: Stats = .{};
            check(bytes, &pw, &lw, &ext, &ks, "mutation") catch |e| {
                std.debug.print("fixture {s}, case {d}, kind {d}\n", .{ entry.name, c, kind });
                return e;
            };
            if (kind == 17) try std.testing.expectEqual((c / 22) % 2 == 0, pw.ok);
            if (kind == 19) try std.testing.expect(pw.ok);
            kinds[kind].cases += 1;
            kinds[kind].both_accept += ks.both_accept;
            kinds[kind].both_reject += ks.both_reject;
            st.cases += 1;
            st.both_accept += ks.both_accept;
            st.both_reject += ks.both_reject;
            if (owned) |o| a.free(o);
        }
    }
    try std.testing.expectEqual(@as(usize, 12), nfix);
    std.debug.print("\n{d} cases: {d} both accept, {d} both reject\n", .{ st.cases, st.both_accept, st.both_reject });
    for (kinds[0..22], 0..) |k, i| std.debug.print("  kind {d:>2}: {d:>5} cases, {d:>5} accept, {d:>5} reject\n", .{ i, k.cases, k.both_accept, k.both_reject });
}
