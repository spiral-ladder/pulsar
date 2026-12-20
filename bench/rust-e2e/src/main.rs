//! The Rust verifier on every fixture: decoding and `verify_execution`, the span the Low* harness times, median of
//! 21 runs. The fixtures' directory is the first argument.

use std::time::Instant;

use verifier::{Bytecode, Proof, verify_execution};

fn main() {
    let root = std::env::args().nth(1).expect("the fixtures' directory");
    let mut names: Vec<_> = std::fs::read_dir(&root)
        .expect("a directory")
        .filter_map(|entry| entry.ok())
        .filter(|entry| entry.path().is_dir())
        .map(|entry| entry.file_name().into_string().expect("a name"))
        .collect();
    names.sort();
    for name in names {
        let dir = std::path::Path::new(&root).join(&name);
        let bytes = std::fs::read(dir.join("bytecode.bin")).expect("the bytecode");
        let words: Vec<u64> = bytes.chunks(8).map(|w| u64::from_le_bytes(w.try_into().unwrap())).collect();
        let public_input: [u8; 32] = std::fs::read(dir.join("public_input.bin")).expect("the public input").try_into().unwrap();
        let wire = std::fs::read(dir.join("proof.wire")).expect("the proof");
        let bytecode = Bytecode::new(&words).expect("a program");
        let mut times = Vec::new();
        for _ in 0..21 {
            let start = Instant::now();
            let proof = Proof::from_bytes(&wire).expect("one encoding");
            let result = verify_execution(&bytecode, &public_input, &proof);
            times.push(start.elapsed().as_secs_f64() * 1e3);
            assert!(result.is_ok(), "{name}: {result:?}");
        }
        times.sort_by(|a, b| a.partial_cmp(b).unwrap());
        println!("{name:<24} {:>8.3} ms", times[10]);
    }
}
