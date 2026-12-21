//! Differential tests of the Pulse Merkle and opening C (`dist-merkletest/LeanVm.c`) against the Low* C:
//! `open_one_impl` against Low* `path_root`, `all_open_impl` against Low* `roots_match`, and `commit` then `query`
//! from a fresh transcript against Low* `next_scalars` + `store_root` then `merkle`. Trees are sparse: the nodes on
//! the queried paths are real Keccak-256 hashes, every other subtree is a random digest, which a verifier cannot tell
//! apart from a full tree. Heights run to 32.

const std = @import("std");
const Keccak = std.crypto.hash.sha3.Keccak256;

const E = extern struct { c0: u64, c1: u64 };

const Flat = extern struct {
    pm: [*]const u32,
    nph: u32,
    idx: [*]const u64,
    nidx: u32,
    lv: [*]const u64,
    nlv: u32,
    sb: [*]const u8,
    nsb: u32,
};

const Step = extern struct {
    kind: u32,
    root: u32,
    height: u64,
    width: u64,
    pos_off: u32,
    npos: u32,
};

extern fn pm_open_one(root: *const [32]u8, leaves: [*]const u64, loff: usize, width: usize, sibs: [*]const u8, soff: usize, height: usize, position: u64) bool;
extern fn lm_open_one(root: *const [32]u8, leaves: [*]const u64, loff: usize, width: usize, sibs: [*]const u8, soff: usize, height: usize, position: u64) bool;
extern fn pm_all_open(root: *const [32]u8, positions: [*]const u64, indices: [*]const u64, ioff: usize, leaves: [*]const u64, loff: usize, width: usize, sibs: [*]const u8, soff: usize, height: usize, count: usize) bool;
extern fn lm_all_open(root: *const [32]u8, indices: [*]const u64, nidx: u32, ioff: u32, leaves: [*]const u64, nlv: u32, loff: u32, width: u32, sibs: [*]const u8, nsb: u32, soff: u32, height: u32, count: u32) bool;
extern fn pm_run(iv: *const [32]u8, pub_: *const [32]u8, stream: [*]const E, slen: u32, f: *const Flat, steps: [*]const Step, nsteps: u32, positions: [*]const u64, los: [*]u32, after: *E, consumed: *u64) u32;
extern fn lm_run(iv: *const [32]u8, pub_: *const [32]u8, stream: [*]const E, slen: u32, f: *const Flat, steps: [*]const Step, nsteps: u32, positions: [*]const u64, los: [*]u32, after: *E, consumed: *u64) u32;

fn hash(data: []const u8) [32]u8 {
    var out: [32]u8 = undefined;
    Keccak.hash(data, &out, .{});
    return out;
}

fn parent(a: [32]u8, b: [32]u8) [32]u8 {
    var buf: [64]u8 = undefined;
    @memcpy(buf[0..32], &a);
    @memcpy(buf[32..64], &b);
    return hash(&buf);
}

fn mix(x0: u64) u64 {
    var x = x0 +% 0x9E3779B97F4A7C15;
    x = (x ^ (x >> 30)) *% 0xBF58476D1CE4E5B9;
    x = (x ^ (x >> 27)) *% 0x94D049BB133111EB;
    return x ^ (x >> 31);
}

fn randomDigest(r: std.Random) [32]u8 {
    var d: [32]u8 = undefined;
    r.bytes(&d);
    return d;
}

const max_level_nodes = 1100;
const Node = struct { i: u64, d: [32]u8 };

/// A sparse tree: the nodes on the paths of `positions`, their siblings, and the root.
const Tree = struct {
    h: u32,
    w: u32,
    seed: u64,
    nodes: [33][max_level_nodes]Node,
    n: [33]u32,
    root: [32]u8,

    fn leafWord(t: *const Tree, q: u64, j: u64) u64 {
        return mix(t.seed ^ mix(q *% 0x2545F4914F6CDD1D +% j));
    }

    fn leafHash(t: *const Tree, q: u64) [32]u8 {
        var buf: [512]u8 = undefined;
        for (0..t.w) |j| std.mem.writeInt(u64, buf[8 * j ..][0..8], t.leafWord(q, j), .little);
        return hash(buf[0 .. 8 * t.w]);
    }

    fn find(t: *const Tree, l: u32, i: u64) ?[32]u8 {
        for (t.nodes[l][0..t.n[l]]) |nd| if (nd.i == i) return nd.d;
        return null;
    }

    fn put(t: *Tree, l: u32, i: u64, d: [32]u8) void {
        t.nodes[l][t.n[l]] = .{ .i = i, .d = d };
        t.n[l] += 1;
    }

    fn build(t: *Tree, h: u32, w: u32, positions: []const u64, r: std.Random) void {
        t.h = h;
        t.w = w;
        t.seed = r.int(u64);
        @memset(&t.n, 0);
        if (positions.len == 0) {
            t.root = randomDigest(r);
            return;
        }
        for (positions) |q| if (t.find(0, q) == null) t.put(0, q, t.leafHash(q));
        var l: u32 = 0;
        while (l < h) : (l += 1) {
            const n0 = t.n[l];
            for (0..n0) |k| {
                const i = t.nodes[l][k].i;
                if (t.find(l, i ^ 1) == null) t.put(l, i ^ 1, randomDigest(r));
            }
            for (0..t.n[l]) |k| {
                const p = t.nodes[l][k].i >> 1;
                if (t.find(l + 1, p) == null) t.put(l + 1, p, parent(t.find(l, 2 * p).?, t.find(l, 2 * p + 1).?));
            }
        }
        std.debug.assert(t.n[h] == 1);
        t.root = t.nodes[h][0].d;
    }

    /// The `h` siblings of position `q`, bottom first.
    fn path(t: *const Tree, q: u64, out: []u8) void {
        for (0..t.h) |l| {
            const s = t.find(@intCast(l), (q >> @intCast(l)) ^ 1).?;
            @memcpy(out[32 * l ..][0..32], &s);
        }
    }

    fn leaf(t: *const Tree, q: u64, out: []u64) void {
        for (0..t.w) |j| out[j] = t.leafWord(q, j);
    }
};

fn pickHeight(r: std.Random) u32 {
    const k = r.uintLessThan(u8, 10);
    return if (k < 6) r.uintAtMost(u32, 8) else if (k < 9) r.uintAtMost(u32, 20) else r.uintAtMost(u32, 32);
}

fn pickWidth(r: std.Random) u32 {
    return switch (r.uintLessThan(u8, 8)) {
        0 => 0,
        1 => 64,
        2, 3 => r.uintAtMost(u32, 4),
        else => r.uintAtMost(u32, 64),
    };
}

fn pickPosition(r: std.Random, h: u32) u64 {
    return if (h == 0) 0 else r.uintLessThan(u64, @as(u64, 1) << @intCast(h));
}

const Tally = struct {
    accept: u32 = 0,
    reject: u32 = 0,
    disagree: u32 = 0,
    skipped: u32 = 0,

    fn add(t: *Tally, p: bool, l: bool) void {
        if (p != l) t.disagree += 1 else if (p) t.accept += 1 else t.reject += 1;
    }
};

const OneKind = enum { honest, leaf_word, sibling_byte, position_low_bit, position_high_bits, height_up, height_down, width_up, width_down, root_byte };

test "merkle: open_one agrees with Low* path_root" {
    const allocator = std.testing.allocator;
    const tree = try allocator.create(Tree);
    defer allocator.destroy(tree);
    var prng = std.Random.DefaultPrng.init(71);
    const r = prng.random();
    var tallies: [std.enums.values(OneKind).len]Tally = @splat(.{});
    var leaves: [70]u64 = undefined;
    var sibs: [34 * 32]u8 = undefined;
    for (0..4000) |_| {
        const h = pickHeight(r);
        const w = pickWidth(r);
        const q = pickPosition(r, h);
        const ps = [_]u64{ q, pickPosition(r, h), pickPosition(r, h) };
        tree.build(h, w, &ps, r);
        for (std.enums.values(OneKind)) |kind| {
            var root = tree.root;
            for (&leaves) |*x| x.* = r.int(u64);
            r.bytes(&sibs);
            const loff = r.uintAtMost(usize, 2);
            const soff = 32 * r.uintAtMost(usize, 1) + r.uintAtMost(usize, 3);
            tree.leaf(q, leaves[loff..]);
            tree.path(q, sibs[soff..]);
            var height: usize = h;
            var width: usize = w;
            var pos = q;
            switch (kind) {
                .honest => {},
                .leaf_word => {
                    if (w == 0) continue;
                    leaves[loff + r.uintLessThan(usize, w)] ^= @as(u64, 1) << r.int(u6);
                },
                .sibling_byte => {
                    if (h == 0) continue;
                    sibs[soff + r.uintLessThan(usize, 32 * h)] ^= @as(u8, 1) << r.int(u3);
                },
                .position_low_bit => {
                    if (h == 0) continue;
                    pos ^= @as(u64, 1) << @intCast(r.uintLessThan(u32, h));
                },
                .position_high_bits => {
                    const hi = r.int(u64) << @intCast(h);
                    if (hi == 0) continue;
                    pos |= hi;
                },
                .height_up => {
                    if (h == 32) continue;
                    height += 1;
                },
                .height_down => {
                    if (h == 0) continue;
                    height -= 1;
                },
                .width_up => {
                    if (w == 64) continue;
                    width += 1;
                },
                .width_down => {
                    if (w == 0) continue;
                    width -= 1;
                },
                .root_byte => root[r.uintLessThan(usize, 32)] ^= @as(u8, 1) << r.int(u3),
            }
            const p = pm_open_one(&root, &leaves, loff, width, &sibs, soff, height, pos);
            const l = lm_open_one(&root, &leaves, loff, width, &sibs, soff, height, pos);
            tallies[@intFromEnum(kind)].add(p, l);
            if (kind == .honest or kind == .position_high_bits) {
                try std.testing.expect(p);
            }
        }
    }
    report("open_one", OneKind, &tallies);
    for (tallies) |t| try std.testing.expectEqual(@as(u32, 0), t.disagree);
}

const AllKind = enum { honest, leaf_word, sibling_byte, position, root_byte, other_tree_path };

test "merkle: all_open agrees with Low* roots_match" {
    const allocator = std.testing.allocator;
    const tree = try allocator.create(Tree);
    defer allocator.destroy(tree);
    const other = try allocator.create(Tree);
    defer allocator.destroy(other);
    var prng = std.Random.DefaultPrng.init(72);
    const r = prng.random();
    var tallies: [std.enums.values(AllKind).len]Tally = @splat(.{});
    var idx: [24]u64 = undefined;
    var lv: [16 * 64 + 8]u64 = undefined;
    var sb: [16 * 32 * 32 + 8]u8 = undefined;
    for (0..2000) |_| {
        const h = pickHeight(r);
        const w = pickWidth(r);
        const count = r.uintAtMost(u32, 16);
        const ioff = r.uintAtMost(u32, 8);
        const loff = r.uintAtMost(u32, 8);
        const soff = r.uintAtMost(u32, 8);
        for (0..count) |j| idx[ioff + j] = pickPosition(r, h);
        tree.build(h, w, idx[ioff..][0..count], r);
        for (std.enums.values(AllKind)) |kind| {
            for (0..count) |j| {
                tree.leaf(idx[ioff + j], lv[loff + j * w ..]);
                tree.path(idx[ioff + j], sb[soff + j * 32 * h ..]);
            }
            var root = tree.root;
            var saved = idx;
            const j = if (count == 0) 0 else r.uintLessThan(u32, count);
            switch (kind) {
                .honest => {},
                .leaf_word => {
                    if (count == 0 or w == 0) continue;
                    lv[loff + j * w + r.uintLessThan(u32, w)] ^= @as(u64, 1) << r.int(u6);
                },
                .sibling_byte => {
                    if (count == 0 or h == 0) continue;
                    sb[soff + j * 32 * h + r.uintLessThan(u32, 32 * h)] ^= @as(u8, 1) << r.int(u3);
                },
                .position => {
                    if (count == 0 or h == 0) continue;
                    saved[ioff + j] ^= @as(u64, 1) << @intCast(r.uintLessThan(u32, h));
                },
                .root_byte => root[r.uintLessThan(usize, 32)] ^= @as(u8, 1) << r.int(u3),
                .other_tree_path => {
                    if (count == 0) continue;
                    other.build(h, w, idx[ioff + j ..][0..1], r);
                    other.leaf(idx[ioff + j], lv[loff + j * w ..]);
                    other.path(idx[ioff + j], sb[soff + j * 32 * h ..]);
                },
            }
            const nlv: u32 = loff + count * w;
            const nsb: u32 = soff + count * 32 * h;
            const p = pm_all_open(&root, saved[ioff..].ptr, &saved, ioff, &lv, loff, w, &sb, soff, h, count);
            const l = lm_all_open(&root, &saved, ioff + count, ioff, &lv, nlv, loff, w, &sb, nsb, soff, h, count);
            tallies[@intFromEnum(kind)].add(p, l);
            if (kind == .honest) try std.testing.expect(p);
        }
    }
    report("all_open", AllKind, &tallies);
    for (tallies) |t| try std.testing.expectEqual(@as(u32, 0), t.disagree);
}

const max_phases = 8;
const max_trees = 3;

/// A proof's flat openings, the transcript stream and the verifier's steps.
const Session = struct {
    iv: [32]u8,
    pub_: [32]u8,
    stream: [16]E,
    slen: u32,
    pm: [6 * max_phases]u32,
    nph: u32,
    idx: [600]u64,
    nidx: u32,
    lv: [20000]u64,
    nlv: u32,
    sb: [1 << 17]u8,
    nsb: u32,
    steps: [32]Step,
    nsteps: u32,
    positions: [600]u64,
    npositions: u32,
    ntrees: u32,
    commit_step: [max_trees]u32,

    fn flat(s: *const Session) Flat {
        return .{ .pm = &s.pm, .nph = s.nph, .idx = &s.idx, .nidx = s.nidx, .lv = &s.lv, .nlv = s.nlv, .sb = &s.sb, .nsb = s.nsb };
    }

    /// The Pulse `query` precondition (`flat_ok`): every phase within the arrays, width at most 64, height at most 32.
    fn flatOk(s: *const Session) bool {
        for (0..s.nph) |p| {
            const c: u64 = s.pm[6 * p];
            const h: u64 = s.pm[6 * p + 1];
            const w: u64 = s.pm[6 * p + 2];
            if (w > 64 or h > 32) return false;
            if (s.pm[6 * p + 3] + c > s.nidx) return false;
            if (s.pm[6 * p + 4] + c * w > s.nlv) return false;
            if (s.pm[6 * p + 5] + c * 32 * h > s.nsb) return false;
        }
        for (s.steps[0..s.nsteps]) |st| if (st.kind == 1 and st.pos_off + st.npos > s.positions.len) return false;
        return true;
    }

    /// The step that reads phase `p`: the `p`-th query.
    fn phaseStep(s: *const Session, p: u32) ?u32 {
        var k: u32 = 0;
        for (s.steps[0..s.nsteps], 0..) |st, i| {
            if (st.kind != 1) continue;
            if (k == p) return @intCast(i);
            k += 1;
        }
        return null;
    }
};

const Outcome = struct {
    done: u32,
    los: [32]u32,
    after: E,
    consumed: u64,
};

fn runPulse(s: *const Session) Outcome {
    var o: Outcome = undefined;
    @memset(&o.los, 0);
    const f = s.flat();
    o.done = pm_run(&s.iv, &s.pub_, &s.stream, s.slen, &f, &s.steps, s.nsteps, &s.positions, &o.los, &o.after, &o.consumed);
    return o;
}

fn runLowstar(s: *const Session) Outcome {
    var o: Outcome = undefined;
    @memset(&o.los, 0);
    const f = s.flat();
    o.done = lm_run(&s.iv, &s.pub_, &s.stream, s.slen, &f, &s.steps, s.nsteps, &s.positions, &o.los, &o.after, &o.consumed);
    return o;
}

/// The same steps succeed, with the same leaf offsets; after a full run, the same transcript. A failed run's
/// transcript is not compared: the Low* `next_scalars` consumes the scalars it finds before it runs out, the Pulse
/// `read_many` checks the length first, and a rejected proof's transcript is never used.
fn sameOutcome(s: *const Session, a: Outcome, b: Outcome) bool {
    if (a.done != b.done) return false;
    if (a.done == s.nsteps and (a.consumed != b.consumed or a.after.c0 != b.after.c0 or a.after.c1 != b.after.c1))
        return false;
    var nq: usize = 0;
    for (s.steps[0..a.done]) |st| nq += @intFromBool(st.kind == 1);
    return std.mem.eql(u32, a.los[0..nq], b.los[0..nq]);
}

/// Plan the steps, build the trees their queries open, write the stream and the flat openings.
fn generate(s: *Session, trees: []Tree, r: std.Random) void {
    r.bytes(&s.iv);
    r.bytes(&s.pub_);
    s.ntrees = 1 + r.uintLessThan(u32, max_trees);
    s.nsteps = 0;
    s.nph = 0;
    s.npositions = 0;
    var hs: [max_trees]u32 = undefined;
    var ws: [max_trees]u32 = undefined;
    for (0..s.ntrees) |t| {
        hs[t] = pickHeight(r);
        ws[t] = pickWidth(r);
        s.commit_step[t] = s.nsteps;
        s.steps[s.nsteps] = .{ .kind = 0, .root = 0, .height = hs[t], .width = ws[t], .pos_off = 0, .npos = 0 };
        s.nsteps += 1;
        const nq = if (t + 1 == s.ntrees) 1 + r.uintAtMost(u32, 2) else r.uintAtMost(u32, 2);
        for (0..nq) |_| {
            if (s.nph == max_phases) break;
            const root = r.uintAtMost(u32, @intCast(t));
            const npos = if (r.uintLessThan(u8, 8) == 0) 0 else 1 + r.uintLessThan(u32, 6);
            const off = s.npositions;
            for (0..npos) |_| {
                s.positions[s.npositions] = pickPosition(r, hs[root]);
                s.npositions += 1;
            }
            s.steps[s.nsteps] = .{ .kind = 1, .root = root, .height = 0, .width = 0, .pos_off = off, .npos = npos };
            s.nsteps += 1;
            s.nph += 1;
        }
    }
    @memset(s.positions[s.npositions..], 0);
    var tps: [600]u64 = undefined;
    for (0..s.ntrees) |t| {
        var n: usize = 0;
        for (s.steps[0..s.nsteps]) |st| {
            if (st.kind != 1 or st.root != t) continue;
            @memcpy(tps[n..][0..st.npos], s.positions[st.pos_off..][0..st.npos]);
            n += st.npos;
        }
        trees[t].build(hs[t], ws[t], tps[0..n], r);
    }
    s.slen = 0;
    for (0..s.ntrees) |t| {
        const d = &trees[t].root;
        s.stream[s.slen] = .{ .c0 = std.mem.readInt(u64, d[0..8], .little), .c1 = std.mem.readInt(u64, d[8..16], .little) };
        s.stream[s.slen + 1] = .{ .c0 = std.mem.readInt(u64, d[16..24], .little), .c1 = std.mem.readInt(u64, d[24..32], .little) };
        s.slen += 2;
    }
    for (0..r.uintAtMost(u32, 2)) |_| {
        s.stream[s.slen] = .{ .c0 = r.int(u64), .c1 = r.int(u64) };
        s.slen += 1;
    }
    var io: u32 = 0;
    var lo: u32 = 0;
    var so: u32 = 0;
    var p: u32 = 0;
    for (s.steps[0..s.nsteps]) |st| {
        if (st.kind != 1) continue;
        const t = &trees[st.root];
        const h = t.h;
        const w = t.w;
        for (0..r.uintAtMost(u32, 2)) |_| {
            s.idx[io] = r.int(u64);
            io += 1;
        }
        for (0..r.uintAtMost(u32, 3)) |_| {
            s.lv[lo] = r.int(u64);
            lo += 1;
        }
        for (0..r.uintAtMost(u32, 40)) |_| {
            s.sb[so] = r.int(u8);
            so += 1;
        }
        s.pm[6 * p ..][0..6].* = .{ st.npos, h, w, io, lo, so };
        for (s.positions[st.pos_off..][0..st.npos]) |q| {
            s.idx[io] = q;
            io += 1;
            t.leaf(q, s.lv[lo..]);
            lo += w;
            t.path(q, s.sb[so..]);
            so += 32 * h;
        }
        p += 1;
    }
    for (0..r.uintAtMost(u32, 3)) |_| {
        s.idx[io] = r.int(u64);
        io += 1;
    }
    for (0..r.uintAtMost(u32, 70)) |_| {
        s.lv[lo] = r.int(u64);
        lo += 1;
    }
    for (0..r.uintAtMost(u32, 33 * 32)) |_| {
        s.sb[so] = r.int(u8);
        so += 1;
    }
    s.nidx = io;
    s.nlv = lo;
    s.nsb = so;
}

const RunKind = enum {
    honest,
    leaf_word,
    sibling_byte,
    index,
    query_position,
    position_low_bits_both,
    position_high_bits_both,
    other_tree_path,
    other_root,
    phase_height,
    phase_width,
    commit_height,
    commit_width,
    phase_count,
    query_count,
    empty_phase,
    empty_phase_nonempty_query,
    phase_offset,
    stream_root_bit,
    stream_short,
    phases_missing,
};

/// A random phase whose fields satisfy `want`, as the phase number.
fn pickPhase(s: *const Session, r: std.Random, comptime want: fn (c: u32, h: u32, w: u32) bool) ?u32 {
    if (s.nph == 0) return null;
    const start = r.uintLessThan(u32, s.nph);
    for (0..s.nph) |k| {
        const p: u32 = @intCast((start + k) % s.nph);
        if (want(s.pm[6 * p], s.pm[6 * p + 1], s.pm[6 * p + 2])) return p;
    }
    return null;
}

fn nonEmpty(c: u32, _: u32, _: u32) bool {
    return c > 0;
}
fn nonEmptyWide(c: u32, _: u32, w: u32) bool {
    return c > 0 and w > 0;
}
fn nonEmptyTall(c: u32, h: u32, _: u32) bool {
    return c > 0 and h > 0;
}
fn anyPhase(_: u32, _: u32, _: u32) bool {
    return true;
}

/// Apply `kind` to `s`; false when it does not apply to this session.
fn mutate(s: *Session, trees: []Tree, other: *Tree, kind: RunKind, r: std.Random) bool {
    switch (kind) {
        .honest => return true,
        .leaf_word => {
            const p = pickPhase(s, r, nonEmptyWide) orelse return false;
            const c = s.pm[6 * p];
            const w = s.pm[6 * p + 2];
            s.lv[s.pm[6 * p + 4] + r.uintLessThan(u32, c * w)] ^= @as(u64, 1) << r.int(u6);
        },
        .sibling_byte => {
            const p = pickPhase(s, r, nonEmptyTall) orelse return false;
            const c = s.pm[6 * p];
            const h = s.pm[6 * p + 1];
            s.sb[s.pm[6 * p + 5] + r.uintLessThan(u32, c * 32 * h)] ^= @as(u8, 1) << r.int(u3);
        },
        .index => {
            const p = pickPhase(s, r, nonEmpty) orelse return false;
            s.idx[s.pm[6 * p + 3] + r.uintLessThan(u32, s.pm[6 * p])] ^= @as(u64, 1) << r.int(u6);
        },
        .query_position => {
            const p = pickPhase(s, r, nonEmpty) orelse return false;
            const st = s.steps[s.phaseStep(p).?];
            s.positions[st.pos_off + r.uintLessThan(u32, st.npos)] ^= @as(u64, 1) << r.int(u6);
        },
        .position_low_bits_both, .position_high_bits_both => {
            const p = pickPhase(s, r, nonEmpty) orelse return false;
            const h = s.pm[6 * p + 1];
            const st = s.steps[s.phaseStep(p).?];
            const j = r.uintLessThan(u32, st.npos);
            var flip: u64 = undefined;
            if (kind == .position_low_bits_both) {
                if (h == 0) return false;
                flip = @as(u64, 1) << @intCast(r.uintLessThan(u32, h));
            } else {
                flip = r.int(u64) << @intCast(h);
                if (flip == 0) return false;
            }
            s.positions[st.pos_off + j] ^= flip;
            s.idx[s.pm[6 * p + 3] + j] ^= flip;
        },
        .other_tree_path => {
            const p = pickPhase(s, r, nonEmpty) orelse return false;
            const h = s.pm[6 * p + 1];
            const w = s.pm[6 * p + 2];
            const j = r.uintLessThan(u32, s.pm[6 * p]);
            const q = s.idx[s.pm[6 * p + 3] + j];
            other.build(h, w, &[_]u64{q}, r);
            other.leaf(q, s.lv[s.pm[6 * p + 4] + j * w ..]);
            other.path(q, s.sb[s.pm[6 * p + 5] + j * 32 * h ..]);
        },
        .other_root => {
            if (s.ntrees < 2) return false;
            const p = pickPhase(s, r, anyPhase) orelse return false;
            const k = s.phaseStep(p).?;
            var committed: u32 = 0;
            for (s.steps[0..k]) |st| committed += @intFromBool(st.kind == 0);
            if (committed < 2) return false;
            const old = s.steps[k].root;
            s.steps[k].root = (old + 1 + r.uintLessThan(u32, committed - 1)) % committed;
        },
        .phase_height => {
            const p = pickPhase(s, r, anyPhase) orelse return false;
            const h = s.pm[6 * p + 1];
            s.pm[6 * p + 1] = if (h == 32 or (h > 0 and r.boolean())) h - 1 else h + 1;
        },
        .phase_width => {
            const p = pickPhase(s, r, anyPhase) orelse return false;
            const w = s.pm[6 * p + 2];
            s.pm[6 * p + 2] = if (w == 64 or (w > 0 and r.boolean())) w - 1 else w + 1;
        },
        .commit_height => {
            const t = r.uintLessThan(u32, s.ntrees);
            const st = &s.steps[s.commit_step[t]];
            const old = st.height;
            st.height = r.uintAtMost(u64, 63);
            if (st.height == old) st.height = (old + 1) % 64;
        },
        .commit_width => {
            const t = r.uintLessThan(u32, s.ntrees);
            const st = &s.steps[s.commit_step[t]];
            const old = st.width;
            st.width = r.uintAtMost(u64, 80);
            if (st.width == old) st.width = old + 1;
        },
        .phase_count => {
            const p = pickPhase(s, r, anyPhase) orelse return false;
            const c = s.pm[6 * p];
            s.pm[6 * p] = if (c > 0 and r.boolean()) c - 1 else c + 1;
        },
        .query_count => {
            const p = pickPhase(s, r, anyPhase) orelse return false;
            const st = &s.steps[s.phaseStep(p).?];
            if (st.npos > 0 and r.boolean()) st.npos -= 1 else st.npos += 1;
        },
        .empty_phase => {
            const p = pickPhase(s, r, nonEmpty) orelse return false;
            s.pm[6 * p] = 0;
            s.pm[6 * p + 1] = r.uintAtMost(u32, 32);
            s.pm[6 * p + 2] = r.uintAtMost(u32, 64);
            s.steps[s.phaseStep(p).?].npos = 0;
        },
        .empty_phase_nonempty_query => {
            const p = pickPhase(s, r, nonEmpty) orelse return false;
            s.pm[6 * p] = 0;
        },
        .phase_offset => {
            const p = pickPhase(s, r, nonEmpty) orelse return false;
            const field = 3 + r.uintLessThan(u32, 3);
            const cap = switch (field) {
                3 => s.nidx,
                4 => s.nlv,
                else => s.nsb,
            };
            s.pm[6 * p + field] = r.uintAtMost(u32, cap);
        },
        .stream_root_bit => {
            const k = r.uintLessThan(u32, 2 * s.ntrees);
            if (r.boolean()) s.stream[k].c0 ^= @as(u64, 1) << r.int(u6) else s.stream[k].c1 ^= @as(u64, 1) << r.int(u6);
        },
        .stream_short => {
            if (s.slen == 0) return false;
            s.slen = r.uintLessThan(u32, 2 * s.ntrees);
        },
        .phases_missing => {
            if (s.nph == 0) return false;
            s.nph = r.uintLessThan(u32, s.nph);
        },
    }
    _ = trees;
    return true;
}

fn report(comptime name: []const u8, comptime K: type, tallies: []const Tally) void {
    std.debug.print("\n{s}: kind, agreeing accepts, agreeing rejects, disagreements, skipped\n", .{name});
    var acc: u32 = 0;
    var rej: u32 = 0;
    var dis: u32 = 0;
    for (std.enums.values(K), tallies) |k, t| {
        std.debug.print("  {s}: {d} {d} {d} {d}\n", .{ @tagName(k), t.accept, t.reject, t.disagree, t.skipped });
        acc += t.accept;
        rej += t.reject;
        dis += t.disagree;
    }
    std.debug.print("  total: {d} accepts, {d} rejects, {d} disagreements\n", .{ acc, rej, dis });
}

test "merkle: commit then query from a fresh transcript agrees with Low*" {
    const allocator = std.testing.allocator;
    const trees = try allocator.alloc(Tree, max_trees);
    defer allocator.free(trees);
    const other = try allocator.create(Tree);
    defer allocator.destroy(other);
    const base = try allocator.create(Session);
    defer allocator.destroy(base);
    const s = try allocator.create(Session);
    defer allocator.destroy(s);
    var prng = std.Random.DefaultPrng.init(73);
    const r = prng.random();
    var tallies: [std.enums.values(RunKind).len]Tally = @splat(.{});
    var shown: u32 = 0;
    for (0..1500) |case| {
        generate(base, trees, r);
        for (std.enums.values(RunKind)) |kind| {
            s.* = base.*;
            const t = &tallies[@intFromEnum(kind)];
            if (!mutate(s, trees, other, kind, r)) continue;
            if (!s.flatOk()) {
                t.skipped += 1;
                continue;
            }
            const p = runPulse(s);
            const l = runLowstar(s);
            const same = sameOutcome(s, p, l);
            if (same) {
                if (p.done == s.nsteps) t.accept += 1 else t.reject += 1;
            } else {
                t.disagree += 1;
                if (shown < 5) {
                    shown += 1;
                    std.debug.print("\ndisagreement: case {d} kind {s}: pulse done {d} consumed {d}, low* done {d} consumed {d}, steps {d}\n", .{ case, @tagName(kind), p.done, p.consumed, l.done, l.consumed, s.nsteps });
                }
            }
            if (kind == .honest) try std.testing.expectEqual(s.nsteps, p.done);
        }
    }
    report("commit+query", RunKind, &tallies);
    for (tallies) |t| try std.testing.expectEqual(@as(u32, 0), t.disagree);
}

// The Low* port caps a phase at 256 openings (`max_queries`); the Pulse code and the spec it is proved against do
// not. An honest phase of 257 openings shows the difference.
test "merkle: a phase of 257 honest openings" {
    const allocator = std.testing.allocator;
    const trees = try allocator.alloc(Tree, 1);
    defer allocator.free(trees);
    const s = try allocator.create(Session);
    defer allocator.destroy(s);
    var prng = std.Random.DefaultPrng.init(74);
    const r = prng.random();
    for ([_]u32{ 256, 257 }) |count| {
        r.bytes(&s.iv);
        r.bytes(&s.pub_);
        const h: u32 = 9;
        const w: u32 = 2;
        for (0..count) |j| s.positions[j] = pickPosition(r, h);
        trees[0].build(h, w, s.positions[0..count], r);
        const d = &trees[0].root;
        s.stream[0] = .{ .c0 = std.mem.readInt(u64, d[0..8], .little), .c1 = std.mem.readInt(u64, d[8..16], .little) };
        s.stream[1] = .{ .c0 = std.mem.readInt(u64, d[16..24], .little), .c1 = std.mem.readInt(u64, d[24..32], .little) };
        s.slen = 2;
        s.ntrees = 1;
        s.nsteps = 2;
        s.steps[0] = .{ .kind = 0, .root = 0, .height = h, .width = w, .pos_off = 0, .npos = 0 };
        s.steps[1] = .{ .kind = 1, .root = 0, .height = 0, .width = 0, .pos_off = 0, .npos = count };
        s.nph = 1;
        s.pm[0..6].* = .{ count, h, w, 0, 0, 0 };
        for (0..count) |j| {
            s.idx[j] = s.positions[j];
            trees[0].leaf(s.positions[j], s.lv[j * w ..]);
            trees[0].path(s.positions[j], s.sb[j * 32 * h ..]);
        }
        s.nidx = count;
        s.nlv = count * w;
        s.nsb = count * 32 * h;
        try std.testing.expect(s.flatOk());
        const p = runPulse(s);
        const l = runLowstar(s);
        std.debug.print("\n{d} openings: pulse accepts {}, low* accepts {}\n", .{ count, p.done == 2, l.done == 2 });
        try std.testing.expectEqual(@as(u32, 2), p.done);
        try std.testing.expectEqual(@as(u32, if (count <= 256) 2 else 1), l.done);
    }
}
