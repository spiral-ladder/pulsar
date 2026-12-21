module LeanVm.Keccak

/// Keccak-f[1600] and Ethereum's Keccak-256, both hacl-pulse's, proved against its `Spec.SHA3`.
///
/// leanVM hashes with Keccak-256: the SHA-3 sponge at rate 136 with the original padding byte `0x01` where FIPS 202
/// uses `0x06` (the Lean statement's `keccak256With`, "padding 0x01 ... 0x80"). hacl-pulse's sponge takes the byte
/// as a parameter, so Keccak-256 is its `keccak_impl` at rate 136 and suffix `0x01`:
/// https://github.com/FStarLang/hacl-pulse/blob/635c0d27561e05ef0c242db692faef1c09a4c9ab/code/hash/Hacl.Hash.SHA3.fst#L57-L111
/// and the Fiat-Shamir transcript, which calls the permutation directly, uses its `permute_impl`:
/// https://github.com/FStarLang/hacl-pulse/blob/635c0d27561e05ef0c242db692faef1c09a4c9ab/code/hash/Hacl.Hash.SHA3.Core.fsti#L38-L50
///
/// hacl-pulse types its data as secret integers so that its code is constant-time by typing. The verifier's data is
/// public. Byte buffers are lent to it as secret and given back as public with `Hacl.Secret.Array.to_secret` and
/// `Hacl.Secret.Declassify.of_secret`, which compile to nothing; the 25-lane state stays secret-typed, and is
/// `uint64_t *` in C.

#lang-pulse

open Pulse.Lib.Pervasives
open Spec.SHA3
open Hacl.Impl.Table
open Hacl.Hash.SHA3.Core

module A = Pulse.Lib.Array
module SZ = FStar.SizeT
module Seq = FStar.Seq
module U8 = FStar.UInt8
module S8 = Hacl.Secret.UInt8
module S64 = Hacl.Secret.UInt64
module SA = Hacl.Secret.Array
module D = Hacl.Secret.Declassify
module SHA3 = Hacl.Hash.SHA3

/// Keccak-256 of a byte string, on secret bytes as `Spec.SHA3` states everything.
let keccak256_spec (msg: Seq.seq S8.t) : Seq.lseq S8.t 32 = keccak 136 0x01uy msg 32

/// Keccak-256 of `msg`: `out` holds the digest.
fn keccak256 (out: A.array U8.t) (msg: A.array U8.t) (msg_len: SZ.t)
             (#vout0: erased (Seq.seq U8.t)) (#pm: perm) (#vm: erased (Seq.seq U8.t))
requires A.pts_to out vout0 ** A.pts_to msg #pm vm **
         pure (Seq.length vout0 == 32 /\ SZ.v msg_len == Seq.length vm)
ensures exists* (vout: Seq.seq U8.t).
  A.pts_to out vout ** A.pts_to msg #pm vm **
  pure (Seq.length vout == 32 /\ S8.classify_seq vout == keccak256_spec (S8.classify_seq vm))
{
  SA.to_secret out;
  SA.to_secret msg;
  SHA3.keccak_impl (SA.secret out) 32sz (SA.secret msg) msg_len 136sz 0x01uy;
  D.of_secret out;
  D.of_secret msg;
  with vo. assert (A.pts_to out vo);
  ()
}

/// Twenty-four rounds of Keccak-f[1600] on a 25-lane state, in place.
fn keccak_f (st: A.array S64.t) (#vst: erased (Seq.seq S64.t))
requires A.pts_to st vst ** pure (Seq.length vst == 25)
ensures exists* (v: Seq.seq S64.t). A.pts_to st v ** pure (Seq.length vst == 25 /\ v == permute vst)
{
  let z : S64.t = S64.zero;
  let mut b = [| z; 25sz |];
  A.pts_to_len b;
  SHA3.table_lens ();
  let rc_tbl = table SHA3.rc_arr 24sz;
  permute_impl st b rc_tbl;
  drop_table rc_tbl;
  ()
}
