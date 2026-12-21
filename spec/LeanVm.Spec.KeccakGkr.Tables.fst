module LeanVm.Spec.KeccakGkr.Tables

/// The Rust tables `RMFE_EMBED` and `RMFE_PROJECT` (`crates/verifier/src/keccak.rs`), proved equal to the
/// embedding `rmfe` computes (`LeanVm.Spec.KeccakGkr`) by normalization.

open LeanVm.Spec.KeccakGkr

/// `RMFE_EMBED` (`keccak.rs`).
let rmfe_embed_table : list nat = [
  0x40c50b; 0x7f79f2; 0x4b4e0a; 0x72740c; 0x5357da; 0x1d1c9e; 0x04be6e; 0x785246;
  0x097cdc; 0x109e7e; 0x1f1454; 0x213cfc; 0x4cfcc8; 0x775770; 0x187386; 0x818a16]

/// `RMFE_PROJECT` (`keccak.rs`).
let rmfe_project_table : list nat = [
  0x1; 0x7fffffffffff; 0x274e9d3a74e9; 0x1d3a74e9d3a7;
  0x65cb972e5cb9; 0x5cb972e5cb97; 0x6690aec7cd21; 0x5d8f9a42bb1f;
  0x73485763e690; 0x3750967c6ea1; 0x12cf8dd4259f; 0x1ba84b3e3750;
  0x0ad0c9f715a1; 0x064fb8ad0c9f; 0x456864fb8ad0; 0x400000000000]

let rmfe_embed_eq () : Lemma (rmfe_embed == rmfe_embed_table) = assert_norm (rmfe_embed == rmfe_embed_table)

let rmfe_project_eq () : Lemma (rmfe_project == rmfe_project_table) =
  assert_norm (rmfe_project == rmfe_project_table)
