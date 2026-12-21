module LeanVm.Spec.Program

/// The verifier language of the Lean statement (`formal/Statement/LeanVmVerifier.lean`, `VerifierProgram` and
/// `run`): a program reads prover scalars, samples challenges and checks proofs of work, and either returns a value
/// or fails. `run` interprets it against the proof's scalar stream and the sponge.
///
/// A commitment reads a Merkle root as two scalars; a query opens the next phase of openings against a root read
/// earlier (`openPhase`, transcribed in `LeanVm.Spec.Merkle`).

open LeanVm.Field
open LeanVm.Spec.Sponge
open LeanVm.Spec.Merkle

module Seq = FStar.Seq
module U64 = FStar.UInt64

noeq type prog (a: Type) =
  | Ret : a -> prog a
  | Fail : prog a
  /// Read the next prover scalar, absorbed into the sponge.
  | Read : (e -> prog a) -> prog a
  /// Sample a challenge, squeezed from the sponge.
  | Sample : (e -> prog a) -> prog a
  /// Check a proof of work of `bits` bits: the nonce read, absorbed and permuted.
  | Grind : nat -> prog a -> prog a
  /// Read a Merkle root as two scalars, the committed matrix being `2^height` rows of `width` words.
  | Commit : height: nat -> width: nat -> prog a -> prog a
  /// Open rows of the `i`-th commitment at `positions`; continue with the rows.
  | Query : i: nat -> positions: Seq.seq nat -> (Seq.seq (Seq.seq U64.t) -> prog a) -> prog a

let rec bind (#a #b: Type) (p: prog a) (f: a -> prog b) : Tot (prog b) (decreases p) =
  match p with
  | Ret x -> f x
  | Fail -> Fail
  | Read k -> Read (fun x -> bind (k x) f)
  | Sample k -> Sample (fun x -> bind (k x) f)
  | Grind bits k -> Grind bits (bind k f)
  | Commit h w k -> Commit h w (bind k f)
  | Query i ps k -> Query i ps (fun rows -> bind (k rows) f)

/// The interpreter's state: the sponge, the scalars of the stream not yet read, the phases of openings not yet read,
/// and the roots read so far, each with its tree's height and width.
noeq type pstate = {
  sponge: sponge;
  stream: Seq.seq e;
  openings: Seq.seq (Seq.seq opening);
  roots: Seq.seq (digest & nat & nat);
}

/// `powOk`: the low `bits` bits of the proof of work are zero.
let pow_ok (bits: nat) (pow: U64.t) : bool = U64.v pow % pow2 bits = 0

let rec run (#a: Type) (p: prog a) (s: pstate) : Tot (option (a & pstate)) (decreases p) =
  match p with
  | Ret x -> Some (x, s)
  | Fail -> None
  | Read k ->
    if Seq.length s.stream = 0 || Some? s.sponge.ground then None
    else
      let x = Seq.index s.stream 0 in
      run (k x) { s with sponge = absorb s.sponge x ds_observe; stream = Seq.tail s.stream }
  | Sample k ->
    let (c, sp) = squeeze s.sponge in
    run (k c) { s with sponge = sp }
  | Grind bits k ->
    if Seq.length s.stream = 0 || Some? s.sponge.ground then None
    else
      let (pow, sp) = absorb_nonce s.sponge (Seq.index s.stream 0) in
      if pow_ok bits pow then run k { s with sponge = sp; stream = Seq.tail s.stream } else None
  | Commit h w k ->
    if Seq.length s.stream < 2 || Some? s.sponge.ground then None
    else
      let x0 = Seq.index s.stream 0 in
      let x1 = Seq.index s.stream 1 in
      run k { s with sponge = absorb (absorb s.sponge x0 ds_observe) x1 ds_observe;
                     stream = Seq.slice s.stream 2 (Seq.length s.stream);
                     roots = Seq.snoc s.roots (digest_of_halves x0 x1, h, w) }
  | Query i ps k ->
    if i < Seq.length s.roots && Seq.length s.openings > 0 then
      let (root, h, w) = Seq.index s.roots i in
      match open_phase root h w ps (Seq.head s.openings) with
      | Some rows -> run (k rows) { s with openings = Seq.tail s.openings }
      | None -> None
    else None

/// Running a sequence is running its parts in turn.
let rec run_bind (#a #b: Type) (p: prog a) (f: a -> prog b) (s: pstate)
  : Lemma (ensures run (bind p f) s == (match run p s with None -> None | Some (x, s') -> run (f x) s'))
          (decreases p)
  = match p with
    | Ret _ | Fail -> ()
    | Read k ->
      if Seq.length s.stream = 0 || Some? s.sponge.ground then ()
      else let x = Seq.index s.stream 0 in
           run_bind (k x) f { s with sponge = absorb s.sponge x ds_observe; stream = Seq.tail s.stream }
    | Sample k ->
      let (c, sp) = squeeze s.sponge in
      run_bind (k c) f { s with sponge = sp }
    | Grind bits k ->
      if Seq.length s.stream = 0 || Some? s.sponge.ground then ()
      else
        let (pow, sp) = absorb_nonce s.sponge (Seq.index s.stream 0) in
        if pow_ok bits pow then run_bind k f { s with sponge = sp; stream = Seq.tail s.stream } else ()
    | Commit h w k ->
      if Seq.length s.stream < 2 || Some? s.sponge.ground then ()
      else
        let x0 = Seq.index s.stream 0 in
        let x1 = Seq.index s.stream 1 in
        run_bind k f { s with sponge = absorb (absorb s.sponge x0 ds_observe) x1 ds_observe;
                              stream = Seq.slice s.stream 2 (Seq.length s.stream);
                              roots = Seq.snoc s.roots (digest_of_halves x0 x1, h, w) }
    | Query i ps k ->
      if i < Seq.length s.roots && Seq.length s.openings > 0 then
        let (root, h, w) = Seq.index s.roots i in
        match open_phase root h w ps (Seq.head s.openings) with
        | Some rows -> run_bind (k rows) f { s with openings = Seq.tail s.openings }
        | None -> ()
      else ()

/// {2 Derived steps}

let read_scalar : prog e = Read Ret
let sample_challenge : prog e = Sample Ret

/// A grind of zero bits is nothing.
let grind_pow (bits: nat) : prog unit = if bits = 0 then Ret () else Grind bits (Ret ())

let rec read_scalars (n: nat) : Tot (prog (Seq.seq e)) (decreases n) =
  if n = 0 then Ret Seq.empty
  else bind read_scalar (fun x -> bind (read_scalars (n - 1)) (fun xs -> Ret (Seq.cons x xs)))

let require (c: bool) : prog unit = if c then Ret () else Fail

/// {2 Unfolding runs one step at a time}
///
/// What an implementation proves about each step, composed through `run_bind`.

/// Prepend `pre` to a run's result.
let prepend (pre: Seq.seq e) (r: option (Seq.seq e & pstate)) : option (Seq.seq e & pstate) =
  match r with None -> None | Some (xs, s) -> Some (Seq.append pre xs, s)

let read_scalars_step (pre: Seq.seq e) (m: pos) (s: pstate)
  : Lemma (prepend pre (run (read_scalars m) s) ==
           (match run read_scalar s with
            | None -> None
            | Some (x, s1) -> prepend (Seq.snoc pre x) (run (read_scalars (m - 1)) s1)))
  = run_bind read_scalar (fun x -> bind (read_scalars (m - 1)) (fun xs -> Ret (Seq.cons x xs))) s;
    match run read_scalar s with
    | None -> ()
    | Some (x, s1) ->
      run_bind (read_scalars (m - 1)) (fun xs -> Ret (Seq.cons x xs)) s1;
      match run (read_scalars (m - 1)) s1 with
      | None -> ()
      | Some (xs, s2) -> assert (Seq.equal (Seq.append pre (Seq.cons x xs)) (Seq.append (Seq.snoc pre x) xs))

let read_scalars_zero (pre: Seq.seq e) (s: pstate)
  : Lemma (prepend pre (run (read_scalars 0) s) == Some (pre, s))
  = assert (Seq.equal (Seq.append pre Seq.empty) pre)

/// A read: the stream's head, absorbed; it fails on an empty stream or a waiting ground challenge.
let run_read_scalar (s: pstate)
  : Lemma (run read_scalar s ==
           (if Seq.length s.stream = 0 || Some? s.sponge.ground then None
            else Some (Seq.index s.stream 0,
                       { s with sponge = absorb s.sponge (Seq.index s.stream 0) ds_observe; stream = Seq.tail s.stream })))
  = ()

let run_sample (s: pstate)
  : Lemma (run sample_challenge s == Some (fst (squeeze s.sponge), { s with sponge = snd (squeeze s.sponge) }))
  = ()

let run_grind (bits: nat) (s: pstate)
  : Lemma (run (grind_pow bits) s ==
           (if bits = 0 then Some ((), s)
            else if Seq.length s.stream = 0 || Some? s.sponge.ground then None
            else
              let (pow, sp) = absorb_nonce s.sponge (Seq.index s.stream 0) in
              if pow_ok bits pow then Some ((), { s with sponge = sp; stream = Seq.tail s.stream }) else None))
  = ()

/// {2 Reading many scalars, in closed form}

let rec absorb_seq (sp: sponge) (xs: Seq.seq e) : Tot sponge (decreases Seq.length xs) =
  if Seq.length xs = 0 then sp else absorb_seq (absorb sp (Seq.head xs) ds_observe) (Seq.tail xs)

let rec absorb_seq_snoc (sp: sponge) (xs: Seq.seq e) (x: e)
  : Lemma (ensures absorb_seq sp (Seq.snoc xs x) == absorb (absorb_seq sp xs) x ds_observe)
          (decreases Seq.length xs)
  = if Seq.length xs = 0 then assert (Seq.equal (Seq.tail (Seq.snoc xs x)) Seq.empty)
    else begin
      assert (Seq.equal (Seq.tail (Seq.snoc xs x)) (Seq.snoc (Seq.tail xs) x));
      absorb_seq_snoc (absorb sp (Seq.head xs) ds_observe) (Seq.tail xs) x
    end

let absorb_ground (sp: sponge) (x: e) (tag: U64.t) : Lemma ((absorb sp x tag).ground == sp.ground) = ()

let rec absorb_seq_ground (sp: sponge) (xs: Seq.seq e)
  : Lemma (ensures (absorb_seq sp xs).ground == sp.ground) (decreases Seq.length xs)
  = if Seq.length xs = 0 then () else absorb_seq_ground (absorb sp (Seq.head xs) ds_observe) (Seq.tail xs)

/// The state after reading the first `k` scalars of the stream.
let absorbed (s: pstate) (k: nat { k <= Seq.length s.stream }) : pstate =
  { s with sponge = absorb_seq s.sponge (Seq.slice s.stream 0 k); stream = Seq.slice s.stream k (Seq.length s.stream) }

let rec run_read_scalars (n: nat) (s: pstate)
  : Lemma (ensures run (read_scalars n) s ==
                   (if n = 0 then Some (Seq.empty, s)
                    else if None? s.sponge.ground && n <= Seq.length s.stream
                    then Some (Seq.slice s.stream 0 n, absorbed s n)
                    else None))
          (decreases n)
  = if n = 0 then ()
    else begin
      run_bind read_scalar (fun x -> bind (read_scalars (n - 1)) (fun xs -> Ret (Seq.cons x xs))) s;
      if Seq.length s.stream = 0 || Some? s.sponge.ground then ()
      else begin
        let x = Seq.index s.stream 0 in
        let s1 = { s with sponge = absorb s.sponge x ds_observe; stream = Seq.tail s.stream } in
        absorb_ground s.sponge x ds_observe;
        run_bind (read_scalars (n - 1)) (fun xs -> Ret (Seq.cons x xs)) s1;
        run_read_scalars (n - 1) s1;
        if n - 1 = 0 then begin
          assert (Seq.equal (Seq.cons x Seq.empty) (Seq.slice s.stream 0 1));
          assert (Seq.equal (Seq.slice s.stream 0 1) (Seq.create 1 x));
          assert (Seq.equal (Seq.tail (Seq.slice s.stream 0 1)) Seq.empty);
          assert (Seq.equal (Seq.slice s.stream 1 (Seq.length s.stream)) (Seq.tail s.stream))
        end
        else if n <= Seq.length s.stream then begin
          assert (Seq.equal (Seq.cons x (Seq.slice s1.stream 0 (n - 1))) (Seq.slice s.stream 0 n));
          assert (Seq.equal (Seq.tail (Seq.slice s.stream 0 n)) (Seq.slice s1.stream 0 (n - 1)));
          assert (Seq.equal (Seq.slice s1.stream (n - 1) (Seq.length s1.stream))
                            (Seq.slice s.stream n (Seq.length s.stream)))
        end
      end
    end

/// One more scalar read.
let absorbed_step (s: pstate) (k: nat { k < Seq.length s.stream })
  : Lemma (absorbed s (k + 1) ==
           { s with sponge = absorb (absorbed s k).sponge (Seq.index s.stream k) ds_observe;
                    stream = Seq.slice s.stream (k + 1) (Seq.length s.stream) })
  = assert (Seq.equal (Seq.slice s.stream 0 (k + 1)) (Seq.snoc (Seq.slice s.stream 0 k) (Seq.index s.stream k)));
    absorb_seq_snoc s.sponge (Seq.slice s.stream 0 k) (Seq.index s.stream k)

/// {2 Programs that do not touch the openings}

/// No commitment and no query anywhere in the program.
let rec no_merkle (#a: Type) (p: prog a) : Tot prop (decreases p) =
  match p with
  | Ret _ | Fail -> True
  | Read k -> forall (x: e). no_merkle (k x)
  | Sample k -> forall (x: e). no_merkle (k x)
  | Grind _ k -> no_merkle k
  | Commit _ _ _ | Query _ _ _ -> False

/// Such a program leaves the openings and the roots as they were.
let rec run_no_merkle (#a: Type) (p: prog a) (s: pstate)
  : Lemma (requires no_merkle p)
          (ensures (match run p s with
                    | None -> True
                    | Some (_, s') -> s'.openings == s.openings /\ s'.roots == s.roots))
          (decreases p)
  = match p with
    | Ret _ | Fail -> ()
    | Read k ->
      if Seq.length s.stream = 0 || Some? s.sponge.ground then ()
      else let x = Seq.index s.stream 0 in
           run_no_merkle (k x) { s with sponge = absorb s.sponge x ds_observe; stream = Seq.tail s.stream }
    | Sample k ->
      let (c, sp) = squeeze s.sponge in
      run_no_merkle (k c) { s with sponge = sp }
    | Grind bits k ->
      if Seq.length s.stream = 0 || Some? s.sponge.ground then ()
      else
        let (pow, sp) = absorb_nonce s.sponge (Seq.index s.stream 0) in
        if pow_ok bits pow then run_no_merkle k { s with sponge = sp; stream = Seq.tail s.stream } else ()

let rec no_merkle_bind (#a #b: Type) (p: prog a) (f: a -> prog b)
  : Lemma (requires no_merkle p /\ (forall (x: a). no_merkle (f x))) (ensures no_merkle (bind p f)) (decreases p)
  = match p with
    | Ret _ | Fail -> ()
    | Read k ->
      let aux (x: e) : Lemma (no_merkle (bind (k x) f)) = no_merkle_bind (k x) f in
      FStar.Classical.forall_intro aux
    | Sample k ->
      let aux (x: e) : Lemma (no_merkle (bind (k x) f)) = no_merkle_bind (k x) f in
      FStar.Classical.forall_intro aux
    | Grind _ k -> no_merkle_bind k f

let rec no_merkle_read_scalars (n: nat) : Lemma (ensures no_merkle (read_scalars n)) (decreases n) =
  if n = 0 then ()
  else begin
    no_merkle_read_scalars (n - 1);
    let k = fun x -> bind (read_scalars (n - 1)) (fun xs -> Ret (Seq.cons x xs)) in
    let aux (x: e) : Lemma (no_merkle (k x)) = no_merkle_bind (read_scalars (n - 1)) (fun xs -> Ret (Seq.cons x xs)) in
    FStar.Classical.forall_intro aux;
    no_merkle_bind read_scalar k
  end

let no_merkle_grind (bits: nat) : Lemma (no_merkle (grind_pow bits)) = ()
let no_merkle_sample : squash (no_merkle sample_challenge) = ()

/// {2 Commitments}

/// `readCommitment`.
let read_commitment (height width: nat) : prog unit = Commit height width (Ret ())

let run_read_commitment (height width: nat) (s: pstate)
  : Lemma (run (read_commitment height width) s ==
           (if Seq.length s.stream < 2 || Some? s.sponge.ground then None
            else Some ((), { absorbed s 2 with
                             roots = Seq.snoc s.roots (digest_of_halves (Seq.index s.stream 0) (Seq.index s.stream 1),
                                                       height, width) })))
  = if Seq.length s.stream < 2 || Some? s.sponge.ground then ()
    else begin
      let x0 = Seq.index s.stream 0 in
      let x1 = Seq.index s.stream 1 in
      let two = Seq.slice s.stream 0 2 in
      assert (Seq.head two == x0);
      assert (Seq.equal (Seq.tail two) (Seq.create 1 x1));
      assert (Seq.head (Seq.tail two) == x1);
      assert (Seq.equal (Seq.tail (Seq.tail two)) Seq.empty);
      assert (absorb_seq s.sponge two == absorb (absorb s.sponge x0 ds_observe) x1 ds_observe)
    end

/// `queryOpenings`.
let query_openings (i: nat) (positions: Seq.seq nat) : prog (Seq.seq (Seq.seq U64.t)) = Query i positions Ret
