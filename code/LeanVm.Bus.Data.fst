module LeanVm.Bus.Data

/// The generated table set (`LeanVm.Spec.LayoutData`) as static arrays, and reads proved to return the spec's
/// entries (`lu32`, `le`: zero past the end). Static arrays follow hacl-pulse's `Hacl.Impl.Table`
/// (https://github.com/FStarLang/hacl-pulse/blob/635c0d27561e05ef0c242db692faef1c09a4c9ab/lib/Hacl.Impl.Table.fst#L44-L69).

#lang-pulse

open Pulse.Lib.Pervasives
open LeanVm.Field

module A = Pulse.Lib.Array
module G = Pulse.Lib.GlobalArray
module SZ = FStar.SizeT
module U32 = FStar.UInt32
module Seq = FStar.Seq
module LT = FStar.List.Tot
module LD = LeanVm.Spec.LayoutData

let sl (#t: Type) (l: list t) : Seq.seq t = Seq.seq_of_list l

let term_a_arr : (a: G.static_array U32.t { G.static_array_elems a == sl LD.term_a }) = G.mk_static_array LD.term_a
let term_b_arr : (a: G.static_array U32.t { G.static_array_elems a == sl LD.term_b }) = G.mk_static_array LD.term_b
let term_c_arr : (a: G.static_array e { G.static_array_elems a == sl LD.term_c }) = G.mk_static_array LD.term_c
let form_start_arr : (a: G.static_array U32.t { G.static_array_elems a == sl LD.form_start }) =
  G.mk_static_array LD.form_start
let push_owner_arr : (a: G.static_array U32.t { G.static_array_elems a == sl LD.push_owner }) =
  G.mk_static_array LD.push_owner
let push_first_arr : (a: G.static_array U32.t { G.static_array_elems a == sl LD.push_first }) =
  G.mk_static_array LD.push_first
let push_count_arr : (a: G.static_array U32.t { G.static_array_elems a == sl LD.push_count }) =
  G.mk_static_array LD.push_count
let pull_owner_arr : (a: G.static_array U32.t { G.static_array_elems a == sl LD.pull_owner }) =
  G.mk_static_array LD.pull_owner
let pull_first_arr : (a: G.static_array U32.t { G.static_array_elems a == sl LD.pull_first }) =
  G.mk_static_array LD.pull_first
let pull_count_arr : (a: G.static_array U32.t { G.static_array_elems a == sl LD.pull_count }) =
  G.mk_static_array LD.pull_count
let count_owner_arr : (a: G.static_array U32.t { G.static_array_elems a == sl LD.count_owner }) =
  G.mk_static_array LD.count_owner
let count_first_arr : (a: G.static_array U32.t { G.static_array_elems a == sl LD.count_first }) =
  G.mk_static_array LD.count_first
let count_count_arr : (a: G.static_array U32.t { G.static_array_elems a == sl LD.count_count }) =
  G.mk_static_array LD.count_count
let table_width_arr : (a: G.static_array U32.t { G.static_array_elems a == sl LD.table_width }) =
  G.mk_static_array LD.table_width
let padding_arr : (a: G.static_array e { G.static_array_elems a == sl LD.padding }) = G.mk_static_array LD.padding

/// {2 Reads}

inline_for_extraction
fn lu32_at (a: G.static_array U32.t) (l: erased (list U32.t)) (n: SZ.t) (i: SZ.t)
requires pure (G.static_array_elems a == sl l /\ LT.length l == SZ.v n)
returns r: U32.t
ensures pure (U32.v r == LD.lu32 l (SZ.v i))
{
  let arr = G.array_of_static_array a;
  with p v. assert (A.pts_to arr #p v);
  A.pts_to_len arr;
  let r = (if SZ.lt i n then A.(arr.(i)) else 0ul);
  drop_ (A.pts_to arr #p v);
  r
}

inline_for_extraction
fn le_at (a: G.static_array e) (l: erased (list e)) (n: SZ.t) (i: SZ.t)
requires pure (G.static_array_elems a == sl l /\ LT.length l == SZ.v n)
returns r: e
ensures pure (r == LD.le l (SZ.v i))
{
  let arr = G.array_of_static_array a;
  with p v. assert (A.pts_to arr #p v);
  A.pts_to_len arr;
  let r = (if SZ.lt i n then A.(arr.(i)) else zero);
  drop_ (A.pts_to arr #p v);
  r
}

fn term_a (k: SZ.t)
requires emp
returns r: U32.t
ensures pure (U32.v r == LD.lu32 LD.term_a (SZ.v k))
{
  LD.term_a_length ();
  lu32_at term_a_arr LD.term_a 769sz k
}

fn term_b (k: SZ.t)
requires emp
returns r: U32.t
ensures pure (U32.v r == LD.lu32 LD.term_b (SZ.v k))
{
  LD.term_b_length ();
  lu32_at term_b_arr LD.term_b 769sz k
}

fn term_c (k: SZ.t)
requires emp
returns r: e
ensures pure (r == LD.le LD.term_c (SZ.v k))
{
  LD.term_c_length ();
  le_at term_c_arr LD.term_c 769sz k
}

fn form_start (f: SZ.t)
requires emp
returns r: U32.t
ensures pure (U32.v r == LD.fstart (SZ.v f))
{
  LD.form_start_length ();
  lu32_at form_start_arr LD.form_start 594sz f
}

fn owner (side: SZ.t) (b: SZ.t)
requires pure (SZ.v side < 3)
returns r: U32.t
ensures pure (U32.v r == LD.lu32 (LD.owners (SZ.v side)) (SZ.v b))
{
  if (side = 0sz) {
    LD.push_owner_length ();
    lu32_at push_owner_arr LD.push_owner 51sz b
  } else if (side = 1sz) {
    LD.pull_owner_length ();
    lu32_at pull_owner_arr LD.pull_owner 51sz b
  } else {
    LD.count_owner_length ();
    lu32_at count_owner_arr LD.count_owner 45sz b
  }
}

fn first (side: SZ.t) (b: SZ.t)
requires pure (SZ.v side < 3)
returns r: U32.t
ensures pure (U32.v r == LD.lu32 (LD.firsts (SZ.v side)) (SZ.v b))
{
  if (side = 0sz) {
    LD.push_first_length ();
    lu32_at push_first_arr LD.push_first 51sz b
  } else if (side = 1sz) {
    LD.pull_first_length ();
    lu32_at pull_first_arr LD.pull_first 51sz b
  } else {
    LD.count_first_length ();
    lu32_at count_first_arr LD.count_first 45sz b
  }
}

fn count (side: SZ.t) (b: SZ.t)
requires pure (SZ.v side < 3)
returns r: U32.t
ensures pure (U32.v r == LD.lu32 (LD.counts (SZ.v side)) (SZ.v b))
{
  if (side = 0sz) {
    LD.push_count_length ();
    lu32_at push_count_arr LD.push_count 51sz b
  } else if (side = 1sz) {
    LD.pull_count_length ();
    lu32_at pull_count_arr LD.pull_count 51sz b
  } else {
    LD.count_count_length ();
    lu32_at count_count_arr LD.count_count 45sz b
  }
}

fn width (t: SZ.t)
requires emp
returns r: U32.t
ensures pure (U32.v r == LD.width_of (SZ.v t))
{
  LD.table_width_length ();
  lu32_at table_width_arr LD.table_width 6sz t
}

fn padding (k: SZ.t)
requires emp
returns r: e
ensures pure (r == LD.le LD.padding (SZ.v k))
{
  LD.padding_length ();
  le_at padding_arr LD.padding 153sz k
}
