#!/usr/bin/env python3
"""R3b Isla driver: batches of B cases (default 50), P parallel, per-batch timeout T s.
A failing batch (nonzero, timeout, protocol error) is bisected 50 -> 10 -> 1; a failing single case is
reported as isla-timeout / isla-failed (classed partial, never match).
Usage: run_isla_all.py CASES.txt WORKDIR OUT.jsonl [B P T]"""
import sys, os, json, subprocess, concurrent.futures as cf
from pathlib import Path
HERE = Path(__file__).resolve().parent
cases_file, work, out = Path(sys.argv[1]), Path(sys.argv[2]).resolve(), Path(sys.argv[3])
B, P, T = (int(x) for x in (sys.argv[4:7] if len(sys.argv) > 6 else (50, 4, 120)))
lines = [l for l in cases_file.read_text().splitlines() if l.strip()]
work.mkdir(parents=True, exist_ok=True)
def run(chunk, tag):
    d = work / tag; d.mkdir(exist_ok=True); cf_ = d / "cases.txt"; cf_.write_text("\n".join(chunk) + "\n")
    try:
        r = subprocess.run(["nice", "-n", "19", "python3", str(HERE / "isla_batch.py"), str(cf_), str(d / "w")],
                           capture_output=True, text=True, timeout=T)
        rows = [json.loads(l) for l in r.stdout.splitlines() if l.startswith("{")]
        if r.returncode == 0 and len(rows) == len(chunk) and all("id" in x for x in rows): return rows, None
        return None, (rows[0].get("fatal") if rows else f"rc={r.returncode}")
    except subprocess.TimeoutExpired:
        return None, "timeout"
def solve(chunk, tag):
    rows, err = run(chunk, tag)
    if rows is not None: return rows
    if len(chunk) == 1:
        return [{"id": chunk[0].split()[0], "outcome": "isla-timeout" if err == "timeout" else "isla-failed", "why": err}]
    step = 10 if len(chunk) > 10 else 1
    res = []
    for i in range(0, len(chunk), step): res += solve(chunk[i:i + step], f"{tag}_{i}")
    return res
chunks = [lines[i:i + B] for i in range(0, len(lines), B)]
results = []
with cf.ThreadPoolExecutor(P) as ex:
    for rows in ex.map(lambda a: solve(a[1], f"b{a[0]:03d}"), enumerate(chunks)): results += rows
with out.open("w") as f:
    for r in results: f.write(json.dumps(r) + "\n")
import collections
print(json.dumps(collections.Counter(r["outcome"] for r in results)))
