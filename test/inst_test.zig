//! Does anything bind the Keccak step's instance point end to end? The Pulse verifier built from
//! `dist-inst/LeanVm.c` (the extracted C with a hook before the Keccak step) runs every fixture with one coordinate
//! of the `KECCAK` table's point replaced by a random element just before `verify_keccak`: it counts how often the
//! step itself accepts and how often the whole proof is accepted.

const std = @import("std");

extern fn p_verify(words: [*]const u64, len: usize, public_input: *const [4]u64, wire: [*]const u8, wlen: usize) bool;
extern fn inst_set(on: c_int, j: usize, c0: u64, c1: u64) void;
extern fn inst_step_ok() c_int;
extern fn inst_ls() usize;
extern fn inst_restore(on: c_int) void;

const fixtures = "fixtures";
const per_coordinate = 40;

pub fn main(init: std.process.Init) !void {
    var args = try init.minimal.args.iterateAllocator(init.gpa);
    defer args.deinit();
    _ = args.next();
    const restore = args.next() != null;
    inst_restore(if (restore) 1 else 0);
    std.debug.print("output claim's point {s}\n", .{if (restore) "restored to the honest one" else "as the step computed it"});
    const a = init.gpa;
    const io = init.io;
    var dir = try std.Io.Dir.cwd().openDir(io, fixtures, .{ .iterate = true });
    defer dir.close(io);
    var names: std.ArrayList([]const u8) = .empty;
    var it = dir.iterate();
    while (try it.next(io)) |entry| {
        if (entry.kind == .directory) try names.append(a, try a.dupe(u8, entry.name));
    }
    var prng = std.Random.DefaultPrng.init(0x1257_a7ce);
    const rnd = prng.random();
    var step_acc: [32]usize = @splat(0);
    var full_acc: [32]usize = @splat(0);
    var runs: [32]usize = @splat(0);
    var ls: usize = 0;
    for (names.items) |name| {
        var case = try dir.openDir(io, name, .{});
        defer case.close(io);
        const bytecode = try case.readFileAlloc(io, "bytecode.bin", a, .unlimited);
        const public_input = try case.readFileAlloc(io, "public_input.bin", a, .unlimited);
        const wire = try case.readFileAlloc(io, "proof.wire", a, .unlimited);
        const words = try a.alloc(u64, bytecode.len / 8);
        for (words, 0..) |*w, i| w.* = std.mem.readInt(u64, bytecode[8 * i ..][0..8], .little);
        var pw: [4]u64 = undefined;
        for (&pw, 0..) |*x, i| x.* = std.mem.readInt(u64, public_input[8 * i ..][0..8], .little);
        inst_set(0, 0, 0, 0);
        if (!p_verify(words.ptr, words.len, &pw, wire.ptr, wire.len)) return error.Rejects;
        ls = inst_ls();
        var fs: usize = 0;
        var ff: usize = 0;
        for (0..ls) |j| {
            for (0..per_coordinate) |_| {
                inst_set(1, j, rnd.int(u64), rnd.int(u64));
                const full = p_verify(words.ptr, words.len, &pw, wire.ptr, wire.len);
                runs[j] += 1;
                if (inst_step_ok() == 1) {
                    step_acc[j] += 1;
                    fs += 1;
                }
                if (full) {
                    full_acc[j] += 1;
                    ff += 1;
                }
            }
        }
        inst_set(0, 0, 0, 0);
        std.debug.print("{s:<24} step accepts {d:>3} of {d}, whole proof {d}\n", .{ name, fs, ls * per_coordinate, ff });
    }
    std.debug.print("| Coordinate | Runs | Keccak step accepts | Whole proof accepted |\n| ---: | ---: | ---: | ---: |\n", .{});
    var ts: usize = 0;
    var tf: usize = 0;
    var tr: usize = 0;
    for (0..ls) |j| {
        std.debug.print("| {d} | {d} | {d} | {d} |\n", .{ j, runs[j], step_acc[j], full_acc[j] });
        ts += step_acc[j];
        tf += full_acc[j];
        tr += runs[j];
    }
    std.debug.print("| all | {d} | {d} | {d} |\n", .{ tr, ts, tf });
}
