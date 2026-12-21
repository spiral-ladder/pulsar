//! End to end: the extracted Pulse verifier (`LeanVm.Verifier.verify`, `dist/LeanVm.c`) on every fixture, which it
//! must accept, then mutations of the proof's bytes, the public input and the bytecode, each run through the Pulse
//! verifier and the Low* one (`dist/lowstar/LeanVm.c`): they must agree on accept or reject.

const std = @import("std");

extern fn p_verify(words: [*]const u64, len: usize, public_input: *const [4]u64, wire: [*]const u8, wlen: usize) bool;
extern fn l_verify_init() void;
extern fn l_verify(words: [*]const u64, len: u32, public_input: *const [32]u8, wire: [*]const u8, wlen: u32) u8;

const fixtures = "fixtures";
const cases_per_fixture = 1700;
const kinds = 10;

const kind_names = [kinds][]const u8{
    "a bit of the proof's bytes",
    "a bit of a stream scalar",
    "a stream scalar replaced",
    "an announced size changed",
    "the bytes cut short",
    "1 to 64 bytes appended",
    "a bit of a Merkle opening's bytes",
    "a bit of the public input",
    "a bit of a bytecode word",
    "the bytecode halved or doubled",
};

const Fixture = struct {
    name: []const u8,
    words: []u64,
    pub_bytes: [32]u8,
    wire: []u8,
    slen: usize,
};

fn le_words(b: *const [32]u8) [4]u64 {
    var w: [4]u64 = undefined;
    for (&w, 0..) |*x, i| x.* = std.mem.readInt(u64, b[8 * i ..][0..8], .little);
    return w;
}

fn both(words: []const u64, pb: *const [32]u8, wire: []const u8) [2]bool {
    const pw = le_words(pb);
    const p = p_verify(words.ptr, words.len, &pw, wire.ptr, wire.len);
    const l = l_verify(words.ptr, @intCast(words.len), pb, wire.ptr, @intCast(wire.len)) == 0;
    return .{ p, l };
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

    var fx: std.ArrayList(Fixture) = .empty;
    for (names.items) |name| {
        var case = try dir.openDir(io, name, .{});
        defer case.close(io);
        const bytecode = try case.readFileAlloc(io, "bytecode.bin", a, .unlimited);
        const public_input = try case.readFileAlloc(io, "public_input.bin", a, .unlimited);
        const wire = try case.readFileAlloc(io, "proof.wire", a, .unlimited);
        const words = try a.alloc(u64, bytecode.len / 8);
        for (words, 0..) |*w, i| w.* = std.mem.readInt(u64, bytecode[8 * i ..][0..8], .little);
        try fx.append(a, .{ .name = name, .words = words, .pub_bytes = public_input[0..32].*, .wire = wire,
            .slen = std.mem.readInt(u32, wire[0..4], .little) });
    }

    var failures: usize = 0;
    for (fx.items) |f| {
        const r = both(f.words, &f.pub_bytes, f.wire);
        const ok = r[0] and r[1];
        if (!ok) failures += 1;
        std.debug.print("{s:<24} pulse {s}  lowstar {s}  {s}\n", .{ f.name, if (r[0]) "accept" else "REJECT",
            if (r[1]) "accept" else "REJECT", if (ok) "PASS" else "FAIL" });
    }

    var prng = std.Random.DefaultPrng.init(0x5eed_1ea9);
    const rnd = prng.random();
    var acc: [kinds]usize = @splat(0);
    var rej: [kinds]usize = @splat(0);
    var dis: [kinds]usize = @splat(0);
    const scratch_wire = try a.alloc(u8, 1 << 21);
    const scratch_words = try a.alloc(u64, 1 << 16);
    for (fx.items) |f| {
        var c: usize = 0;
        while (c < cases_per_fixture) : (c += 1) {
            const kind = c % kinds;
            var wire = scratch_wire[0..f.wire.len];
            @memcpy(wire, f.wire);
            var words = scratch_words[0..f.words.len];
            @memcpy(words, f.words);
            var pb = f.pub_bytes;
            const stream_end = 4 + 16 * f.slen;
            var size_slot: usize = 0;
            var size_old: u64 = 0;
            var size_new: u64 = 0;
            switch (kind) {
                0 => {
                    const i = rnd.uintLessThan(usize, wire.len);
                    wire[i] ^= @as(u8, 1) << rnd.int(u3);
                },
                1 => {
                    const i = 4 + rnd.uintLessThan(usize, 16 * f.slen);
                    wire[i] ^= @as(u8, 1) << rnd.int(u3);
                },
                2 => {
                    const s = rnd.uintLessThan(usize, f.slen);
                    rnd.bytes(wire[4 + 16 * s ..][0..16]);
                    // Keep the high limb's top bit in range of nothing in particular: any 128 bits.
                },
                3 => {
                    const s = rnd.uintLessThan(usize, 8);
                    const v: u64 = switch (rnd.uintLessThan(u8, 4)) {
                        0 => rnd.uintLessThan(u64, 40),
                        1 => std.mem.readInt(u64, wire[4 + 16 * s ..][0..8], .little) +% 1,
                        2 => std.mem.readInt(u64, wire[4 + 16 * s ..][0..8], .little) -% 1,
                        else => rnd.int(u64),
                    };
                    size_slot = s;
                    size_old = std.mem.readInt(u64, wire[4 + 16 * s ..][0..8], .little);
                    size_new = v;
                    std.mem.writeInt(u64, wire[4 + 16 * s ..][0..8], v, .little);
                },
                4 => {
                    wire = wire[0..rnd.uintLessThan(usize, wire.len)];
                },
                5 => {
                    const n = 1 + rnd.uintLessThan(usize, 64);
                    wire = scratch_wire[0 .. f.wire.len + n];
                    rnd.bytes(wire[f.wire.len..]);
                },
                6 => {
                    const i = stream_end + rnd.uintLessThan(usize, wire.len - stream_end);
                    wire[i] ^= @as(u8, 1) << rnd.int(u3);
                },
                7 => {
                    pb[rnd.uintLessThan(usize, 32)] ^= @as(u8, 1) << rnd.int(u3);
                },
                8 => {
                    const i = rnd.uintLessThan(usize, words.len);
                    words[i] ^= @as(u64, 1) << rnd.int(u6);
                },
                else => {
                    if (rnd.boolean()) {
                        words = words[0 .. words.len / 2];
                    } else {
                        words = scratch_words[0 .. 2 * f.words.len];
                        @memset(words[f.words.len..], 0);
                    }
                },
            }
            const r = both(words, &pb, wire);
            if (r[0] != r[1]) {
                dis[kind] += 1;
                std.debug.print("DISAGREE {s} kind {d} case {d}: pulse {} lowstar {}\n", .{ f.name, kind, c, r[0], r[1] });
            } else if (r[0]) {
                acc[kind] += 1;
                if (kind == 3) std.debug.print("accepted: {s} announced size {d} changed from {d} to {d}\n", .{ f.name, size_slot, size_old, size_new });
            } else rej[kind] += 1;
        }
    }
    var total: usize = 0;
    var total_dis: usize = 0;
    std.debug.print("\n| Kind | Mutation | Both accept | Both reject | Disagree |\n| ---: | --- | ---: | ---: | ---: |\n", .{});
    for (0..kinds) |k| {
        std.debug.print("| {d} | {s} | {d} | {d} | {d} |\n", .{ k, kind_names[k], acc[k], rej[k], dis[k] });
        total += acc[k] + rej[k] + dis[k];
        total_dis += dis[k];
    }
    std.debug.print("{d} fixtures, {d} failed; {d} mutations, {d} disagreements\n", .{ fx.items.len, failures, total, total_dis });
    if (failures != 0 or total_dis != 0) std.process.exit(1);
}
