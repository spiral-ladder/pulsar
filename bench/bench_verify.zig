//! The extracted Low* verifier's time per proof: decoding and verification, median of 21 runs, on every fixture of
//! leanVM's `export-verifier-fixtures-rust.sh`. The fixtures' directory is the first argument.

const std = @import("std");

const E = extern struct { c0: u64, c1: u64 };

const Proof = extern struct {
    stream_len: u32,
    stream: [*]E,
    n_phases: u32,
    phase_meta: [*]u32,
    n_paths: u32,
    indices: [*]u64,
    n_leaf_words: u32,
    leaves: [*]u64,
    n_sibling_bytes: u32,
    siblings: [*]u8,
};

const Ctx = extern struct { ea: [*]E, ua: [*]u64, ia: [*]u32, ba: [*]u8 };
const Program = extern struct { len: u32, words: [*]const u64 };
const Decoded = extern struct { dok: bool, dstream: u32, dphases: u32, dpaths: u32, dleaf_words: u32, dsib_bytes: u32 };

extern fn LeanVm_Bytecode_fiat_shamir_iv(len: u32, words: [*]const u64, state: *[25]u64, block: *[136]u8, out: *[32]u8) void;
extern fn LeanVm_Wire_decode(len: u32, bytes: [*]const u8, cap: u32, stream: [*]E, meta: *[48]u32, words: [*]u64, sib: [*]u8, su: [*]u64, sb: [*]u8) Decoded;
extern fn LeanVm_Verifier_verify(p: Proof, c: Ctx, prog: Program, iv: *const [32]u8, public_input: *const [32]u8, checked: bool) u8;

const stream_cap = 1 << 20;

fn now() u64 {
    var ts: std.c.timespec = undefined;
    _ = std.c.clock_gettime(.MONOTONIC, &ts);
    return @as(u64, @intCast(ts.sec)) * std.time.ns_per_s + @as(u64, @intCast(ts.nsec));
}

const Buffers = struct {
    stream: []E,
    meta: [48]u32 = undefined,
    words: []u64,
    sib: []u8,
    su: []u64,
    sb: []u8,
    ea: []E,
    ua: []u64,
    ia: []u32,
    ba: []u8,

    fn init(a: std.mem.Allocator) !Buffers {
        return .{
            .stream = try a.alloc(E, stream_cap),
            .words = try a.alloc(u64, 133120),
            .sib = try a.alloc(u8, 2097152),
            .su = try a.alloc(u64, 17408),
            .sb = try a.alloc(u8, 287296),
            .ea = try a.alloc(E, 64768),
            .ua = try a.alloc(u64, 2992),
            .ia = try a.alloc(u32, 712),
            .ba = try a.alloc(u8, 288),
        };
    }
};

/// 0 accepted, 1..31 the verifier's status, 255 refused by decoding.
fn run(b: *Buffers, words: []const u64, iv: *const [32]u8, public_input: *const [32]u8, wire: []const u8) u8 {
    const d = LeanVm_Wire_decode(@intCast(wire.len), wire.ptr, stream_cap, b.stream.ptr, &b.meta, b.words.ptr, b.sib.ptr, b.su.ptr, b.sb.ptr);
    if (!d.dok) return 255;
    const proof = Proof{
        .stream_len = d.dstream,
        .stream = b.stream.ptr,
        .n_phases = d.dphases,
        .phase_meta = &b.meta,
        .n_paths = 2048,
        .indices = b.words.ptr,
        .n_leaf_words = 131072,
        .leaves = b.words.ptr + 2048,
        .n_sibling_bytes = 2097152,
        .siblings = b.sib.ptr,
    };
    const ctx = Ctx{ .ea = b.ea.ptr, .ua = b.ua.ptr, .ia = b.ia.ptr, .ba = b.ba.ptr };
    const prog = Program{ .len = @intCast(words.len), .words = words.ptr };
    return LeanVm_Verifier_verify(proof, ctx, prog, iv, public_input, true);
}

pub fn main(init: std.process.Init) !void {
    const a = init.gpa;
    const io = init.io;
    var args = try init.minimal.args.iterateAllocator(a);
    defer args.deinit();
    _ = args.next();
    const root = args.next() orelse return error.MissingFixturesDirectory;

    var b = try Buffers.init(a);
    var dir = try std.Io.Dir.cwd().openDir(io, root, .{ .iterate = true });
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

    for (names.items) |name| {
        var case = try dir.openDir(io, name, .{});
        defer case.close(io);
        const bytecode = try case.readFileAlloc(io, "bytecode.bin", a, .unlimited);
        const public_input = try case.readFileAlloc(io, "public_input.bin", a, .unlimited);
        const wire = try case.readFileAlloc(io, "proof.wire", a, .unlimited);
        const words = try a.alloc(u64, bytecode.len / 8);
        for (words, 0..) |*w, i| w.* = std.mem.readInt(u64, bytecode[8 * i ..][0..8], .little);
        var state: [25]u64 = undefined;
        var block: [136]u8 = undefined;
        var iv: [32]u8 = undefined;
        LeanVm_Bytecode_fiat_shamir_iv(@intCast(words.len), words.ptr, &state, &block, &iv);

        var times: [21]f64 = undefined;
        var status: u8 = 0;
        for (&times) |*t| {
            const start = now();
            status = run(&b, words, &iv, public_input[0..32], wire);
            t.* = @as(f64, @floatFromInt(now() - start)) / 1e6;
        }
        std.mem.sort(f64, &times, {}, std.sort.asc(f64));
        std.debug.print("{s:<24} {d:>8.3} ms  status {d}\n", .{ name, times[10], status });
    }
}
