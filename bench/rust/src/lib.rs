//! The Rust side of the benchmark: loops over leanVM's verifier field (through the `verifier` crate at the pinned
//! revision) and its Keccak, copied verbatim from `crates/verifier/src/hash.rs` there, where the module is private.

use verifier::{E, K};

#[repr(C)]
#[derive(Clone, Copy)]
pub struct Ec {
    c0: u64,
    c1: u64,
}

fn to_e(e: Ec) -> E {
    E::new(e.c0, e.c1)
}

fn from_e(e: E) -> Ec {
    Ec { c0: e.c0, c1: e.c1 }
}

#[unsafe(no_mangle)]
pub extern "C" fn rust_k_mul_chain(a: u64, b: u64, n: u64) -> u64 {
    let (mut x, b) = (K(a), K(b));
    for _ in 0..n {
        x = x * b;
    }
    x.0
}

#[unsafe(no_mangle)]
pub extern "C" fn rust_e_mul_chain(a: Ec, b: Ec, n: u64) -> Ec {
    let (mut x, b) = (to_e(a), to_e(b));
    for _ in 0..n {
        x = x * b;
    }
    from_e(x)
}

#[unsafe(no_mangle)]
pub extern "C" fn rust_e_square_chain(a: Ec, n: u64) -> Ec {
    let mut x = to_e(a);
    for _ in 0..n {
        x = x.square();
    }
    from_e(x)
}

#[unsafe(no_mangle)]
pub extern "C" fn rust_e_inv_chain(a: Ec, b: Ec, n: u64) -> Ec {
    let (mut x, b) = (to_e(a), to_e(b));
    for _ in 0..n {
        x = (x + b).inv();
    }
    from_e(x)
}

/// # Safety
/// `xs` and `ys` point to `n` values each.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rust_e_dot(xs: *const Ec, ys: *const Ec, n: usize) -> Ec {
    let (xs, ys) = unsafe { (std::slice::from_raw_parts(xs, n), std::slice::from_raw_parts(ys, n)) };
    let mut acc = E::new(0, 0);
    for (&x, &y) in xs.iter().zip(ys) {
        acc += to_e(x) * to_e(y);
    }
    from_e(acc)
}

/// # Safety
/// `state` points to 25 lanes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rust_keccak_f_chain(state: *mut [u64; STATE_LANES], n: u64) {
    let state = unsafe { &mut *state };
    for _ in 0..n {
        keccak_f(state);
    }
}

/// # Safety
/// `data` points to `len` bytes and `out` to 32.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rust_keccak256(data: *const u8, len: usize, out: *mut [u8; 32]) {
    unsafe { *out = keccak_hash(std::slice::from_raw_parts(data, len)) };
}

pub const STATE_LANES: usize = 25;
/// The sponge rate in bytes.
const RATE: usize = 136;
pub const ROUNDS: usize = 24;

pub const KECCAK_RC: [u64; ROUNDS] = [
    0x0000000000000001,
    0x0000000000008082,
    0x800000000000808A,
    0x8000000080008000,
    0x000000000000808B,
    0x0000000080000001,
    0x8000000080008081,
    0x8000000000008009,
    0x000000000000008A,
    0x0000000000000088,
    0x0000000080008009,
    0x000000008000000A,
    0x000000008000808B,
    0x800000000000008B,
    0x8000000000008089,
    0x8000000000008003,
    0x8000000000008002,
    0x8000000000000080,
    0x000000000000800A,
    0x800000008000000A,
    0x8000000080008081,
    0x8000000000008080,
    0x0000000080000001,
    0x8000000080008008,
];
pub const KECCAK_RHO: [u32; STATE_LANES] = [
    0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14,
];
/// Where lane `x + 5y` lands.
pub const KECCAK_PI: [usize; STATE_LANES] = {
    let mut pi = [0; STATE_LANES];
    let mut i = 0;
    while i < STATE_LANES {
        pi[i] = i / 5 + 5 * ((2 * (i % 5) + 3 * (i / 5)) % 5);
        i += 1;
    }
    pi
};
pub fn keccak_f(a: &mut [u64; STATE_LANES]) {
    for rc in KECCAK_RC {
        // Row by row, so every index is a constant: an index computed per lane vectorizes to gathers.
        let c: [u64; 5] = std::array::from_fn(|x| a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20]);
        let d: [u64; 5] = std::array::from_fn(|x| c[(x + 4) % 5] ^ c[(x + 1) % 5].rotate_left(1));
        for row in a.as_chunks_mut::<5>().0 {
            for (lane, d) in row.iter_mut().zip(d) {
                *lane ^= d;
            }
        }
        let mut b = [0u64; STATE_LANES];
        for i in 0..STATE_LANES {
            b[KECCAK_PI[i]] = a[i].rotate_left(KECCAK_RHO[i]);
        }
        for (row, b) in a.as_chunks_mut::<5>().0.iter_mut().zip(b.as_chunks::<5>().0) {
            *row = std::array::from_fn(|x| b[x] ^ (!b[(x + 1) % 5] & b[(x + 2) % 5]));
        }
        a[0] ^= rc;
    }
}

fn xor_block(state: &mut [u64; STATE_LANES], block: &[u8; RATE]) {
    for (lane, word) in state.iter_mut().zip(block.as_chunks::<8>().0) {
        *lane ^= u64::from_le_bytes(*word);
    }
}

/// Keccak-256 of `data`: 136-byte blocks, the last holding the remaining 0 to 135 bytes and the padding
/// `0x01 ‖ 0^* ‖ 0x80`.
pub fn keccak_hash(data: &[u8]) -> [u8; 32] {
    let mut state = [0u64; STATE_LANES];
    let (blocks, tail) = data.as_chunks::<RATE>();
    for block in blocks {
        xor_block(&mut state, block);
        keccak_f(&mut state);
    }
    let mut block = [0u8; RATE];
    block[..tail.len()].copy_from_slice(tail);
    block[tail.len()] ^= 0x01;
    block[RATE - 1] ^= 0x80;
    xor_block(&mut state, &block);
    keccak_f(&mut state);
    let mut value = [0u8; 32];
    for (bytes, lane) in value.as_chunks_mut().0.iter_mut().zip(state) {
        *bytes = lane.to_le_bytes();
    }
    value
}

