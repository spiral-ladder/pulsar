module LeanVm.KeccakGkr.Data

/// The Keccak GKR's constant tables (`keccakRC`, `keccakRho`, `rmfeEmbed`, `rmfeProject`) as static arrays of words,
/// and reads proved to return the spec's entries. Static arrays follow `LeanVm.Bus.Data` and hacl-pulse's
/// `Hacl.Impl.Table`
/// (https://github.com/FStarLang/hacl-pulse/blob/635c0d27561e05ef0c242db692faef1c09a4c9ab/lib/Hacl.Impl.Table.fst#L44-L69).

#lang-pulse

open Pulse.Lib.Pervasives
open LeanVm.Spec.KeccakGkr

module A = Pulse.Lib.Array
module G = Pulse.Lib.GlobalArray
module SZ = FStar.SizeT
module U32 = FStar.UInt32
module U64 = FStar.UInt64
module Seq = FStar.Seq
module L = FStar.List.Tot

let sl (#t: Type) (l: list t) : Seq.seq t = Seq.seq_of_list l

/// {2 The tables}

let rc_list : list U64.t = [
  0x0000000000000001uL; 0x0000000000008082uL; 0x800000000000808AuL; 0x8000000080008000uL;
  0x000000000000808BuL; 0x0000000080000001uL; 0x8000000080008081uL; 0x8000000000008009uL;
  0x000000000000008AuL; 0x0000000000000088uL; 0x0000000080008009uL; 0x000000008000000AuL;
  0x000000008000808BuL; 0x800000000000008BuL; 0x8000000000008089uL; 0x8000000000008003uL;
  0x8000000000008002uL; 0x8000000000000080uL; 0x000000000000800AuL; 0x800000008000000AuL;
  0x8000000080008081uL; 0x8000000000008080uL; 0x0000000080000001uL; 0x8000000080008008uL]

let rho_list : list U64.t =
  [0uL; 1uL; 62uL; 28uL; 27uL; 36uL; 44uL; 6uL; 55uL; 20uL; 3uL; 10uL; 43uL; 25uL; 39uL; 41uL; 45uL; 15uL; 21uL;
   8uL; 18uL; 2uL; 61uL; 56uL; 14uL]

let embed_list : list U64.t =
  [4244747uL; 8354290uL; 4935178uL; 7500812uL; 5461978uL; 1907870uL; 310894uL; 7885382uL; 621788uL; 1089150uL;
   2036820uL; 2178300uL; 5045448uL; 7821168uL; 1602438uL; 8489494uL]

let project_list : list U64.t =
  [0x1uL; 0x7fffffffffffuL; 0x274e9d3a74e9uL; 0x1d3a74e9d3a7uL; 0x65cb972e5cb9uL; 0x5cb972e5cb97uL; 0x6690aec7cd21uL;
   0x5d8f9a42bb1fuL; 0x73485763e690uL; 0x3750967c6ea1uL; 0x12cf8dd4259fuL; 0x1ba84b3e3750uL; 0xad0c9f715a1uL;
   0x64fb8ad0c9fuL; 0x456864fb8ad0uL; 0x400000000000uL]

let rc_arr : (a: G.static_array U64.t { G.static_array_elems a == sl rc_list }) = G.mk_static_array rc_list
let rho_arr : (a: G.static_array U64.t { G.static_array_elems a == sl rho_list }) = G.mk_static_array rho_list
let embed_arr : (a: G.static_array U64.t { G.static_array_elems a == sl embed_list }) = G.mk_static_array embed_list
let project_arr : (a: G.static_array U64.t { G.static_array_elems a == sl project_list }) =
  G.mk_static_array project_list

/// {2 The tables are the spec's}

/// A word as a natural number.
let vnat (x: U64.t) : nat = U64.v x

let rec index_map_v (l: list U64.t) (i: nat { i < L.length l })
  : Lemma (ensures L.length (L.map vnat l) == L.length l /\ L.index (L.map vnat l) i == U64.v (L.index l i))
          (decreases l)
  = match l with _ :: xs -> if i = 0 then () else index_map_v xs (i - 1)

/// Entry `i` of a word table whose values are `nats`.
let entry_of (l: list U64.t) (nats: list nat) (i: nat)
  : Lemma (requires L.map vnat l == nats /\ i < L.length l)
          (ensures i < Seq.length (sl l) /\ U64.v (Seq.index (sl l) i) == nat_get nats i)
  = index_map_v l i;
    nat_get_index nats i;
    Seq.lemma_seq_of_list_index l i

let rc_vals () : Lemma (L.map vnat rc_list == keccak_rc /\ L.length rc_list == 24) =
  assert_norm (L.map vnat rc_list == keccak_rc /\ L.length rc_list == 24)

let rho_vals () : Lemma (L.map vnat rho_list == keccak_rho /\ L.length rho_list == 25) =
  assert_norm (L.map vnat rho_list == keccak_rho /\ L.length rho_list == 25)

let embed_vals () : Lemma (L.map vnat embed_list == rmfe_embed /\ L.length embed_list == 16) =
  rmfe_values ();
  assert_norm (L.map vnat embed_list == rmfe_embed_list /\ L.length embed_list == 16)

let project_vals () : Lemma (L.map vnat project_list == rmfe_project /\ L.length project_list == 16) =
  rmfe_values ();
  assert_norm (L.map vnat project_list == rmfe_project_list /\ L.length project_list == 16)

/// Every entry below `b`.
let all_lt (l: list nat) (b: nat) : bool = L.for_all (fun (x: nat) -> x < b) l

let rec all_lt_get (l: list nat) (b: nat) (i: nat)
  : Lemma (requires all_lt l b /\ b > 0) (ensures nat_get l i < b) (decreases l)
  = match l with [] -> () | _ :: xs -> if i = 0 then () else all_lt_get xs b (i - 1)

let rho_small (i: nat) : Lemma (nat_get keccak_rho i < 64) =
  assert_norm (all_lt keccak_rho 64);
  all_lt_get keccak_rho 64 i

/// {2 Reads}

inline_for_extraction
fn word_at (a: G.static_array U64.t) (l: erased (list U64.t)) (nats: erased (list nat)) (i: SZ.t)
requires pure (G.static_array_elems a == sl l /\ L.map vnat l == reveal nats /\ SZ.v i < L.length l)
returns r: U64.t
ensures pure (U64.v r == nat_get nats (SZ.v i))
{
  entry_of l nats (SZ.v i);
  let arr = G.array_of_static_array a;
  with p v. assert (A.pts_to arr #p v);
  A.pts_to_len arr;
  let r = A.(arr.(i));
  drop_ (A.pts_to arr #p v);
  r
}

/// `keccakRC[i]`.
fn rc_at (i: SZ.t)
requires pure (SZ.v i < 24)
returns r: U64.t
ensures pure (U64.v r == nat_get keccak_rc (SZ.v i))
{
  rc_vals ();
  word_at rc_arr rc_list keccak_rc i
}

/// `keccakRho[i]`.
fn rho_at (i: SZ.t)
requires pure (SZ.v i < 25)
returns r: U64.t
ensures pure (U64.v r == nat_get keccak_rho (SZ.v i) /\ U64.v r < 64)
{
  rho_vals ();
  rho_small (SZ.v i);
  word_at rho_arr rho_list keccak_rho i
}

/// `rmfeEmbed[i]`.
fn embed_at (i: SZ.t)
requires pure (SZ.v i < 16)
returns r: U64.t
ensures pure (U64.v r == nat_get rmfe_embed (SZ.v i))
{
  embed_vals ();
  word_at embed_arr embed_list rmfe_embed i
}

/// `rmfeProject[i]`.
fn project_at (i: SZ.t)
requires pure (SZ.v i < 16)
returns r: U64.t
ensures pure (U64.v r == nat_get rmfe_project (SZ.v i))
{
  project_vals ();
  word_at project_arr project_list rmfe_project i
}

/// `Nat.testBit` of a word.
inline_for_extraction
let test_bit_u64 (x: U64.t) (k: U32.t { U32.v k < 64 }) : r: bool { r == test_bit (U64.v x) (U32.v k) } =
  FStar.UInt.shift_right_value_lemma #64 (U64.v x) (U32.v k);
  U64.rem (U64.shift_right x k) 2uL = 1uL
