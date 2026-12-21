"""Differential test of the extracted Pulse verifier against the Lean statement's own executable
verifier, `leanvm-verify` (formal/lean_vm/cli/LeanvmVerify.lean). See NOTES-leandiff.md.

Each case is one mutation of a fixture (bytecode.bin, public_input.bin, stream.bin,
merkle_phases.bin, proof.wire). Both verifiers get the same bytecode, public input and wire bytes:
the Lean exe in its wire form (`Proof.fromBytes`, then `verify`), the Pulse verifier through
`lean_diff_pulse` (test/lean_diff_pulse.c, `p_verify`). Cases from three sources:

  * fuzz-verifier.py's fixed list (`structured_cases`) and random draws (`random_case`), imported
    from formal/lean_vm/scripts/fuzz-verifier.py unchanged;
  * `make e2e`'s ten kinds (test/e2e_test.zig), on the wire, as `e2e-0` .. `e2e-9`.

A fuzz case that edits stream.bin or merkle_phases.bin (the structured form) is re-encoded to wire
with `to_bytes`, a transcription of the Lean's `Proof.toBytes` (LeanVM/Wire/Encoding.lean); the Lean
exe also runs on the structured files, and that verdict is logged as `lean_s` (it says whether the
re-encoding kept the Lean verdict, nothing about Pulse). A structured case whose files the Lean's
readers refuse (stream not a multiple of 16 bytes, a phases file `readPhases` does not read whole)
has no wire form: only `lean_s` is run, and it must reject.

One JSON line per case goes to `<out>/cases.jsonl`; a rerun with the same arguments skips the cases
already logged. Cases where Pulse and Lean-wire differ keep their files under `<out>/keep`.

  python3 -I test/lean_diff.py --lean-exe <leanvm-verify> --pulse-exe <lean_diff_pulse> \\
      --fixtures <dir> --out <dir> [--random 100] [--e2e 300] [--seed 1] [--jobs 8] [--only kind,...]
"""

import argparse
import importlib.util
import json
import os
import random
import shutil
import struct
import subprocess
import sys
import tempfile
import threading
import time
import zlib
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

S, M, W = "stream.bin", "merkle_phases.bin", "proof.wire"
B, P = "bytecode.bin", "public_input.bin"


def load_fuzz(scripts: Path):
    spec = importlib.util.spec_from_file_location("fuzz_verifier", scripts / "fuzz-verifier.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


# The Lean's readers and `Proof.toBytes`, transcribed ------------------------------------------------


def u32(v: int) -> bytes:
    return struct.pack("<I", v % 2**32)


def read_phases(b: bytes):
    """`LeanVM.Cli.readPhases` then `readPhasesFile`'s whole-read check: a list of phases, each a list
    of (leafIndex, leaf words, sibling digests as bytes); None where the Lean refuses."""
    at = 0

    def le(size):
        nonlocal at
        if at + size > len(b):
            raise ValueError
        v = int.from_bytes(b[at:at + size], "little")
        at += size
        return v

    try:
        phases = []
        for _ in range(le(4)):
            paths = []
            for _ in range(le(4)):
                index = le(8)
                n = le(4)
                if at + 8 * n > len(b):
                    raise ValueError
                leaf = [le(8) for _ in range(n)]
                h = le(4)
                if at + 32 * h > len(b):
                    raise ValueError
                sib = []
                for _ in range(h):
                    sib.append(b[at:at + 32])
                    at += 32
                paths.append((index, leaf, sib))
            phases.append(paths)
    except ValueError:
        return None
    return phases if at == len(b) else None


def dedup_by_key(key, xs):
    out = []
    for x in xs:
        if not out or key(out[-1]) != key(x):
            out.append(x)
    return out


def phase_to_bytes(paths) -> bytes:
    """`LeanVM.Prover.phaseToBytes`."""
    height = len(paths[0][2]) if paths else 0
    leaf_words = len(paths[0][1]) if paths else 0
    distinct = dedup_by_key(lambda p: p[0], sorted(paths, key=lambda p: p[0]))
    lead = []
    for _, leaf, _ in distinct:
        z = 0
        while z < len(leaf) and leaf[z] == 0:
            z += 1
        lead.append(z)
    zeros = min(lead) if lead else 0
    out = bytearray(u32(len(paths)))
    for p in paths:
        out += u32(p[0])
    out += u32(height) + u32(leaf_words) + u32(max(leaf_words - zeros, 0))
    for _, leaf, _ in distinct:
        for w in leaf[zeros:]:
            out += struct.pack("<Q", w)
    for level in range(height):
        nodes = dedup_by_key(lambda t: t[0], [(p[0] >> level, p[2][level] if level < len(p[2]) else bytes(32))
                                              for p in distinct])
        present = {n for n, _ in nodes}
        for n, sib in nodes:
            if n ^ 1 not in present:
                out += sib
    return bytes(out)


def to_bytes(stream: bytes, phases) -> bytes:
    """`Proof.toBytes` on the stream's bytes (whole scalars) and the read phases."""
    out = bytearray(u32(len(stream) // 16)) + stream + u32(len(phases))
    for paths in phases:
        out += phase_to_bytes(paths)
    return bytes(out)


# make e2e's ten kinds (test/e2e_test.zig), on the wire ------------------------------------------------


def e2e_case(kind: int, data: dict, rng: random.Random):
    wire = data[W]
    slen = int.from_bytes(wire[:4], "little")
    end = 4 + 16 * slen
    flip = lambda f, at, bit: ("flip", f, at, 1 << bit)
    if kind == 0:
        at, bit = rng.randrange(len(wire)), rng.randrange(8)
        return f"wire byte {at} bit {bit}", [flip(W, at, bit)]
    if kind == 1:
        at, bit = 4 + rng.randrange(16 * slen), rng.randrange(8)
        return f"stream byte {at} bit {bit}", [flip(W, at, bit)]
    if kind == 2:
        s = rng.randrange(slen)
        return f"scalar {s} replaced", [("set", W, 4 + 16 * s, rng.randbytes(16))]
    if kind == 3:
        s = rng.randrange(8)
        old = int.from_bytes(wire[4 + 16 * s:12 + 16 * s], "little")
        v = [rng.randrange(40), (old + 1) % 2**64, (old - 1) % 2**64, rng.getrandbits(64)][rng.randrange(4)]
        return f"announced size {s}: {old} -> {v}", [("set", W, 4 + 16 * s, v.to_bytes(8, "little"))]
    if kind == 4:
        n = rng.randrange(len(wire))
        return f"cut to {n} bytes", [("truncate", W, len(wire) - n)]
    if kind == 5:
        n = 1 + rng.randrange(64)
        return f"{n} random bytes appended", [("append", W, rng.randbytes(n))]
    if kind == 6:
        at, bit = end + rng.randrange(len(wire) - end), rng.randrange(8)
        return f"merkle byte {at} bit {bit}", [flip(W, at, bit)]
    if kind == 7:
        at, bit = rng.randrange(32), rng.randrange(8)
        return f"public input byte {at} bit {bit}", [flip(P, at, bit)]
    if kind == 8:
        w, bit = rng.randrange(len(data[B]) // 8), rng.randrange(64)
        return f"bytecode word {w} bit {bit}", [flip(B, 8 * w + bit // 8, bit % 8)]
    if rng.random() < 0.5:
        return "bytecode halved", [("truncate", B, len(data[B]) // 2)]
    return "bytecode doubled with zero words", [("append", B, bytes(len(data[B])))]


# Running ----------------------------------------------------------------------------------------------

RSS_CAP_KB = 2_500_000  # macOS refuses RLIMIT_AS (fuzz-verifier.py's `limit`), so a Lean run is watched instead


def run_lean(exe: Path, paths: list, timeout: int) -> tuple:
    """fuzz-verifier.py's `run_lean` without the address-space limit: the child is stopped when its
    resident size passes RSS_CAP_KB (verdict `memory`) or after `timeout` seconds."""
    start = time.monotonic()
    proc = subprocess.Popen([str(exe), *map(str, paths)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    while True:
        try:
            out, err = proc.communicate(timeout=0.5)
            break
        except subprocess.TimeoutExpired:
            elapsed = time.monotonic() - start
            ps = subprocess.run(["ps", "-o", "rss=", "-p", str(proc.pid)], capture_output=True, text=True).stdout.strip()
            over = ps.isdigit() and int(ps) > RSS_CAP_KB
            if over or elapsed > timeout:
                proc.kill()
                proc.communicate()
                return ("memory", f"rss {ps} kB", elapsed) if over else ("timeout", f"{timeout} s", elapsed)
    elapsed = time.monotonic() - start
    message = (out.strip().splitlines() or [""])[-1]
    if proc.returncode == 0 and message == "verification succeeded":
        return "accept", message, elapsed
    if proc.returncode == 1 and message == "verification failed":
        return "reject", message, elapsed
    return "crash", f"exit {proc.returncode}: {(out + err).strip()[-300:]}", elapsed


class Pulse:
    """One `lean_diff_pulse` process, restarted if it dies; one line in, one verdict out."""

    def __init__(self, exe: Path):
        self.exe, self.lock, self.proc = exe, threading.Lock(), None

    def run(self, paths) -> tuple:
        with self.lock:
            for _ in range(2):
                if self.proc is None or self.proc.poll() is not None:
                    self.proc = subprocess.Popen([str(self.exe)], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                                 text=True, bufsize=1)
                start = time.monotonic()
                try:
                    self.proc.stdin.write("\t".join(map(str, paths)) + "\n")
                    self.proc.stdin.flush()
                    line = self.proc.stdout.readline().strip()
                except BrokenPipeError:
                    line = ""
                if line:
                    return line, time.monotonic() - start
                code = self.proc.wait()
                self.proc = None
                return f"crash exit {code}", time.monotonic() - start
        return "crash", 0.0


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--lean-exe", type=Path, required=True)
    ap.add_argument("--pulse-exe", type=Path, required=True)
    ap.add_argument("--fixtures", type=Path, required=True)
    ap.add_argument("--scripts", type=Path, help="formal/lean_vm/scripts (default: next to the Lean exe)")
    ap.add_argument("--out", type=Path, required=True)
    ap.add_argument("--random", type=int, default=100, help="fuzz-verifier random cases per fixture")
    ap.add_argument("--e2e", type=int, default=300, help="make e2e cases per fixture, the ten kinds in turn")
    ap.add_argument("--fixed", type=int, default=10**9, help="at most this many of the fixed fuzz cases per fixture")
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--jobs", type=int, default=8)
    ap.add_argument("--timeout", type=int, default=900)
    ap.add_argument("--plan", action="store_true", help="print the case counts and exit")
    ap.add_argument("only", nargs="*")
    a = ap.parse_args()
    scripts = a.scripts or a.lean_exe.resolve().parents[3] / "scripts"
    fz = load_fuzz(scripts)
    a.out.mkdir(parents=True, exist_ok=True)
    log_path = a.out / "cases.jsonl"
    done = set()
    if log_path.exists():
        for line in log_path.read_text().splitlines():
            r = json.loads(line)
            done.add((r["fixture"], r["source"], r["index"]))
    work = Path(tempfile.mkdtemp(prefix="lean-diff-", dir=a.out))
    names = a.only or sorted(p.name for p in a.fixtures.iterdir() if p.is_dir())

    cases = []
    for name in names:
        d = a.fixtures / name
        data = {f: (d / f).read_bytes() for f in (B, P, S, M, W)}
        sizes = {f: len(v) for f, v in data.items()}
        honest_phases = read_phases(data[M])
        if to_bytes(data[S], honest_phases) != data[W]:
            sys.exit(f"{name}: to_bytes of the structured proof is not proof.wire")
        events = fz.instrument(a.lean_exe, d)
        events["phases"] = fz.parse_phases(data[M])
        events["wire"] = fz.parse_wire(data[W])
        rng = random.Random(a.seed * 1_000_003 + zlib.crc32(name.encode()))
        fixed = fz.structured_cases(events, sizes, data, rng)[:a.fixed]
        gen = [("fuzz", c[0], c[1], c[2]) for c in fixed]
        n = 0
        while n < a.random:
            c = fz.random_case(events, sizes, data, rng)
            if any(v != data[f] for f, v in fz.apply(data, c[2]).items()):
                gen.append(("fuzz", c[0], c[1], c[2]))
                n += 1
        erng = random.Random(a.seed * 7_000_003 + zlib.crc32(name.encode()))
        for i in range(a.e2e):
            label, edits = e2e_case(i % 10, data, erng)
            gen.append(("e2e", f"e2e-{i % 10}", label, edits))
        for index, (source, kind, label, edits) in enumerate(gen):
            if (name, source, index) not in done:
                cases.append(dict(fixture=name, dir=d, data=data, source=source, index=index, kind=kind,
                                  label=label, edits=edits))
    # Interleaved across fixtures and kinds, so a run stopped early still covers all of them.
    cases.sort(key=lambda c: zlib.crc32(f"{a.seed} {c['fixture']} {c['source']} {c['index']}".encode()))
    print(f"{len(cases)} cases to run ({len(done)} logged already)", file=sys.stderr)
    if a.plan:
        print(Counter(c["kind"] for c in cases))
        shutil.rmtree(work)
        return

    pulse = Pulse(a.pulse_exe)
    log_lock = threading.Lock()
    log = log_path.open("a")
    progress = Counter()
    t0 = time.monotonic()

    def job(c):
        data, d = c["data"], c["dir"]
        mutated = fz.apply(data, c["edits"])
        cdir = work / c["fixture"] / f"{c['source']}-{c['index']}"
        cdir.mkdir(parents=True)

        def path(f, content=None):
            if content is None and f not in mutated:
                return d / f
            (cdir / f).write_bytes(mutated[f] if content is None else content)
            return cdir / f

        wire_form = c["source"] == "e2e" or any(e[1] == W for e in c["edits"])
        rec = dict(fixture=c["fixture"], source=c["source"], index=c["index"], kind=c["kind"], label=c["label"],
                   edits=[fz.describe(e) for e in c["edits"]])
        bc, pub = path(B), path(P)
        wire = None
        if wire_form:
            wire = path(W)
        else:
            files = {f: mutated.get(f, data[f]) for f in (S, M)}
            rec["lean_s"], _, rec["lean_s_time"] = run_lean(a.lean_exe, [bc, pub, path(S), path(M)],
                                                                a.timeout)
            phases = read_phases(files[M])
            if len(files[S]) % 16 == 0 and phases is not None:
                wire = path(W, to_bytes(files[S], phases))
                rec["reencoded"] = True
        if wire is not None:
            rec["honest_wire"] = Path(wire).read_bytes() == data[W]
            rec["lean"], rec["lean_msg"], rec["lean_time"] = run_lean(a.lean_exe, [bc, pub, wire], a.timeout)
            rec["pulse"], rec["pulse_time"] = pulse.run([bc, pub, wire])
            lean_ok, pulse_ok = rec["lean"] == "accept", rec["pulse"] == "accept"
            rec["agree"] = lean_ok == pulse_ok
            if rec["pulse"].startswith("input"):
                rec["agree"] = not lean_ok  # the Lean's decodeWords / decodeDigest refuse these too
        else:
            rec["agree"] = rec["lean_s"] != "accept"
        if not rec["agree"]:
            keep = a.out / "keep" / c["fixture"] / f"{c['source']}-{c['index']}"
            keep.mkdir(parents=True, exist_ok=True)
            for f in cdir.iterdir():
                shutil.copy(f, keep / f.name)
            (keep / "case.json").write_text(json.dumps(rec, indent=1))
        shutil.rmtree(cdir)
        with log_lock:
            log.write(json.dumps(rec) + "\n")
            log.flush()
            progress["n"] += 1
            progress["dis"] += not rec["agree"]
            if progress["n"] % 50 == 0 or not rec["agree"]:
                el = time.monotonic() - t0
                print(f"[{progress['n']}/{len(cases)}] {el:.0f} s, {progress['dis']} disagreements; "
                      f"{c['fixture']} {c['kind']} {c['label']}: lean {rec.get('lean')} pulse {rec.get('pulse')} "
                      f"lean_s {rec.get('lean_s')}", file=sys.stderr, flush=True)

    with ThreadPoolExecutor(a.jobs) as pool:
        for f in [pool.submit(job, c) for c in cases]:
            f.result()
    log.close()
    shutil.rmtree(work, ignore_errors=True)
    print(f"done: {progress['n']} cases, {progress['dis']} disagreements, {time.monotonic() - t0:.0f} s",
          file=sys.stderr)


if __name__ == "__main__":
    main()
