//! Differential tests of the Pulse ring-switching kernels against the Low* C.

const std = @import("std");

const E = extern struct { c0: u64, c1: u64 };

extern fn p_frobenius8(v: E, p: u32) E;
extern fn p_ring_psi(v: E, g: [*]const E) E;
extern fn l_frobenius8(v: E, p: u32) E;
extern fn l_ring_psi(v: E, g: [*]const E) E;

const rounds = 100_000;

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

test "ring switch: frobenius8 agrees with Low*" {
    var prng = std.Random.DefaultPrng.init(21);
    const r = prng.random();
    for (0..rounds) |_| {
        const v = elem(r);
        const p = r.uintAtMost(u32, 8);
        try std.testing.expectEqual(l_frobenius8(v, p), p_frobenius8(v, p));
    }
}

test "ring switch: ring_psi agrees with Low*" {
    var prng = std.Random.DefaultPrng.init(22);
    const r = prng.random();
    var g: [8]E = undefined;
    for (0..rounds) |_| {
        for (&g) |*x| x.* = elem(r);
        const v = elem(r);
        try std.testing.expectEqual(l_ring_psi(v, &g), p_ring_psi(v, &g));
    }
}

extern fn p_ring_target(s: [*]const E, f: [*]const E, g: [*]const E) E;
extern fn l_ring_target(s: [*]const E, f: [*]const E, g: [*]const E) E;

test "ring switch: ring_target agrees with Low*" {
    var prng = std.Random.DefaultPrng.init(23);
    const r = prng.random();
    var s: [64]E = undefined;
    var f: [8]E = undefined;
    var g: [8]E = undefined;
    for (0..rounds / 10) |_| {
        for (&s) |*x| x.* = elem(r);
        for (&f) |*x| x.* = elem(r);
        for (&g) |*x| x.* = elem(r);
        try std.testing.expectEqual(l_ring_target(&s, &f, &g), p_ring_target(&s, &f, &g));
    }
}

extern fn p_ring_coefficients(f: [*]const E, g: [*]const E, out: [*]E) void;
extern fn l_ring_coefficients(f: [*]const E, g: [*]const E, out: [*]E) void;

test "ring switch: ring_coefficients agrees with Low*" {
    var prng = std.Random.DefaultPrng.init(24);
    const r = prng.random();
    var f: [8]E = undefined;
    var g: [8]E = undefined;
    var pc: [64]E = undefined;
    var lc: [64]E = undefined;
    for (0..rounds / 10) |_| {
        for (&f) |*x| x.* = elem(r);
        for (&g) |*x| x.* = elem(r);
        p_ring_coefficients(&f, &g, &pc);
        l_ring_coefficients(&f, &g, &lc);
        try std.testing.expectEqualSlices(E, &lc, &pc);
    }
}

extern fn p_ring_weight(n: u32, r: [*]const E, rp: [*]const E, cs: [*]const E) E;
extern fn l_ring_weight(n: u32, r: [*]const E, rp: [*]const E, cs: [*]const E) E;

test "ring switch: ring_weight agrees with Low*" {
    var prng = std.Random.DefaultPrng.init(25);
    const r = prng.random();
    var pt: [32]E = undefined;
    var rp: [32]E = undefined;
    var cs: [64]E = undefined;
    for (0..rounds / 10) |_| {
        const n = r.uintAtMost(u32, 32);
        for (&pt) |*x| x.* = elem(r);
        for (&rp) |*x| x.* = elem(r);
        for (&cs) |*x| x.* = elem(r);
        try std.testing.expectEqual(l_ring_weight(n, &pt, &rp, &cs), p_ring_weight(n, &pt, &rp, &cs));
    }
}

extern fn p_ring_switch(iv: *const [32]u8, public: *const [32]u8, stream: [*]const E, slen: u32, s: [*]const E,
    target: *E, coeffs: [*]E, after: *E, consumed: *u64) c_int;
extern fn l_ring_switch(iv: *const [32]u8, public: *const [32]u8, stream: [*]const E, slen: u32, s: [*]const E,
    target: *E, coeffs: [*]E, after: *E, consumed: *u64) c_int;

// Random transcripts; the nonce is searched with the Pulse code until the grind passes, so most cases accept.
test "ring switch: ring_switch agrees with Low* from a fresh transcript" {
    var prng = std.Random.DefaultPrng.init(26);
    const r = prng.random();
    var accepted: usize = 0;
    var rejected: usize = 0;
    for (0..200) |case| {
        var iv: [32]u8 = undefined;
        var public: [32]u8 = undefined;
        r.bytes(&iv);
        r.bytes(&public);
        var s: [64]E = undefined;
        for (&s) |*x| x.* = elem(r);
        var stream: [4]E = undefined;
        for (&stream) |*x| x.* = elem(r);
        // Empty or nonce-only streams in a tenth of the cases.
        const slen: u32 = if (case % 10 == 0) 0 else if (case % 10 == 1) 1 else 4;
        var pt: E = undefined;
        var pc: [64]E = undefined;
        var pa: E = undefined;
        var pn: u64 = 0;
        var lt: E = undefined;
        var lc: [64]E = undefined;
        var la: E = undefined;
        var ln: u64 = 0;
        if (case % 2 == 0 and slen > 0) {
            var nonce: u64 = 0;
            while (nonce < 1 << 20) : (nonce += 1) {
                stream[0] = .{ .c0 = nonce, .c1 = 0 };
                if (p_ring_switch(&iv, &public, &stream, slen, &s, &pt, &pc, &pa, &pn) == 1) break;
            }
        }
        const pok = p_ring_switch(&iv, &public, &stream, slen, &s, &pt, &pc, &pa, &pn);
        const lok = l_ring_switch(&iv, &public, &stream, slen, &s, &lt, &lc, &la, &ln);
        try std.testing.expectEqual(lok, pok);
        if (pok == 1) {
            accepted += 1;
            try std.testing.expectEqual(lt, pt);
            try std.testing.expectEqualSlices(E, &lc, &pc);
            try std.testing.expectEqual(la, pa);
            try std.testing.expectEqual(ln, pn);
        } else rejected += 1;
    }
    std.debug.print("ring_switch: {} accepted, {} rejected\n", .{ accepted, rejected });
    try std.testing.expect(accepted > 50);
}
