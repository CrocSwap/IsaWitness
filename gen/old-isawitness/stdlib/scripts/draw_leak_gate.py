#!/usr/bin/env python3
"""DRAW-LEAK gate: no new oracle draw may reach an observable event payload field.

Runs tools/census/DrawLeakScan.lean (unless --no-run), aggregates it with tools/census/draw_leak_summary.py and
compares the named-field groups (emitter, drawn type, field path) with scripts/draw-leak-allow.tsv.
  FAIL  a named-field group not in the allowlist (a new leak)
  WARN  a collapsed group (the analysis lost the field; triage, not a failure)
  STALE an allowlist row the scan no longer produces (remove it)
Exit status 1 on any FAIL. Run from stdlib/.
"""
import argparse
import csv
from hashlib import sha256
import json
import os
import subprocess
import sys
from pathlib import Path

ALLOW = Path("scripts/draw-leak-allow.tsv")
SUMMARY = Path("census/draw-leak-summary.tsv")
SCAN = Path("census/draw-leak-scan.tsv")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--no-run", action="store_true")
    parser.add_argument("--scan", type=Path, default=Path(os.environ.get("DRAW_LEAK_OUT", SCAN)))
    parser.add_argument("--summary", type=Path, default=SUMMARY)
    parser.add_argument("--progress-log", type=Path)
    parser.add_argument("--verdict", type=Path)
    args = parser.parse_args()
    if not args.no_run:
        env = {**os.environ, "DRAW_LEAK_OUT": str(args.scan)}
        if args.progress_log is not None:
            env["DRAW_LEAK_LOG"] = str(args.progress_log)
        result = subprocess.run(["lake", "env", "lean", "-j1", "-M12288", "tools/census/DrawLeakScan.lean"],
                                env=env, capture_output=True, text=True)
        if result.returncode != 0:
            print("draw-leak: scan failed\n" + result.stdout[-2000:] + result.stderr[-2000:])
            return 1
    subprocess.run([sys.executable, "-B", "tools/census/draw_leak_summary.py", "--scan", args.scan,
                    "--summary", args.summary], check=True)
    with args.summary.open() as stream:
        rows = list(csv.DictReader(stream, delimiter="\t"))
    with ALLOW.open() as stream:
        allow = {(row["emitter"], row["drawn"], row["field_path"]): row["reason"]
                 for row in csv.DictReader(stream, delimiter="\t")}
    seen = set()
    fails = 0
    collapsed = 0
    for r in rows:
        k = (r["emitter"], r["drawn"], r["field_path"])
        if r["precision"] == "collapsed":
            collapsed += 1
            print(f"WARN  collapsed {k[0]} {k[1]} ({r['n_fns']} fns, e.g. {r['example_fn']})")
            continue
        seen.add(k)
        if k not in allow:
            fails += 1
            print(f"FAIL  {k[0]} payload field {k[2]} carries an oracle draw ({k[1]}), "
                  f"{r['n_fns']} fns, e.g. {r['example_fn']}")
    for k in sorted(set(allow) - seen):
        print(f"STALE {k}")
    print(f"draw-leak: {'FAIL' if fails else 'PASS'} ({len(seen)} named-field groups, {fails} new)")
    if args.verdict is not None:
        args.verdict.write_text(json.dumps({
            "status": "FAIL" if fails else "PASS", "named_groups": len(seen),
            "collapsed_groups": collapsed, "new_groups": fails,
            "scan_sha256": sha256(args.scan.read_bytes()).hexdigest(),
            "summary_sha256": sha256(args.summary.read_bytes()).hexdigest(),
        }, indent=2) + "\n")
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main())
