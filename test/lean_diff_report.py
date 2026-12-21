"""The tables of NOTES-leandiff.md from lean_diff.py's cases.jsonl.

  python3 -I test/lean_diff_report.py <out>/cases.jsonl
"""

import json
import statistics
import sys
from collections import Counter, defaultdict

rows = [json.loads(line) for line in open(sys.argv[1])]
order = ["honest", "phase", "root", "nonce", "opening", "position", "shape", "rows", "public", "bytecode", "length",
         "wire", "random-flip", "random-bytes", "random-run", "random-scalar", "random-swap", "random-leaf",
         "random-sibling", "random-position", "random-wire"] + [f"e2e-{k}" for k in range(10)]
t = defaultdict(Counter)
for r in rows:
    c = t[r["kind"]]
    c["cases"] += 1
    if "pulse" not in r:
        c["no wire form"] += 1
        c["lean_s accepts"] += r["lean_s"] == "accept"
        continue
    lean, pulse = r["lean"] == "accept", r["pulse"] == "accept"
    if r["pulse"].startswith("input"):
        c["not passable"] += 1
    if not r["agree"]:
        c["disagree"] += 1
    elif lean:
        c["both accept"] += 1
        if r["honest_wire"] and not any(e.split()[1] in ("bytecode.bin", "public_input.bin") for e in r["edits"]):
            c["accept, wire unchanged"] += 1
    else:
        c["both reject"] += 1
    if "lean_s" in r:
        c["lean_s != lean"] += (r["lean_s"] == "accept") != lean
    c["lean other"] += r["lean"] in ("crash", "timeout", "memory")
    c["pulse crash"] += r["pulse"].startswith("crash")
cols = ["cases", "both accept", "accept, wire unchanged", "both reject", "disagree", "not passable", "no wire form",
        "lean_s accepts", "lean_s != lean", "lean other", "pulse crash"]
print("| Kind | " + " | ".join(cols) + " |")
print("| --- | " + " | ".join("---:" for _ in cols) + " |")
tot = Counter()
for k in order + sorted(set(t) - set(order)):
    if k in t:
        tot.update(t[k])
        print(f"| {k} | " + " | ".join(f"{t[k][c]:,}" for c in cols) + " |")
print("| all | " + " | ".join(f"{tot[c]:,}" for c in cols) + " |")
lt = [r["lean_time"] for r in rows if "lean_time" in r]
ls = [r["lean_s_time"] for r in rows if "lean_s_time" in r]
pt = [r["pulse_time"] for r in rows if "pulse_time" in r]
for name, xs in (("Lean wire", lt), ("Lean structured", ls), ("Pulse (incl. file reads)", pt)):
    if xs:
        xs.sort()
        print(f"{name}: {len(xs):,} runs, median {statistics.median(xs):.3f} s, p99 {xs[int(0.99 * len(xs))]:.3f} s, "
              f"max {xs[-1]:.3f} s")
print("fixtures:", dict(sorted(Counter(r["fixture"] for r in rows).items())))
for r in rows:
    if not r["agree"]:
        print("DISAGREE", json.dumps(r))
