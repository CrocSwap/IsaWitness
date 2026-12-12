#!/usr/bin/env python3
"""Aggregate census/draw-leak-scan.tsv into census/draw-leak-summary.tsv:
one row per (emitter, drawn type, field path): number of producing functions, an example, and whether the
path is precise (a named field) or collapsed (the analysis lost the field: an over-approximation)."""
import argparse
import csv
from collections import defaultdict
from pathlib import Path
def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scan", type=Path, default=Path("census/draw-leak-scan.tsv"))
    parser.add_argument("--summary", type=Path, default=Path("census/draw-leak-summary.tsv"))
    options = parser.parse_args()
    rows = list(csv.DictReader(options.scan.open(), delimiter="\t"))
    g = defaultdict(set)
    un = [r["fn"] for r in rows if r["emitter"] == "UNANALYZED"]
    for r in rows:
        if r["emitter"] == "UNANALYZED": continue
        k = (r["emitter"].split(".")[-1], r["draw"].split(".")[-1].replace("undefined_", ""), r["field_path"])
        g[k].add(r["fn"].split(".")[-1])
    with options.summary.open("w") as f:
        f.write("emitter\tdrawn\tfield_path\tprecision\tn_fns\texample_fn\n")
        for (em, d, p), fns in sorted(g.items(), key=lambda kv: (kv[0][0], -len(kv[1]), kv[0][1], kv[0][2])):
            f.write(f"{em}\t{d}\t{p or '-'}\t{'field' if p else 'collapsed'}\t{len(fns)}\t{sorted(fns)[0]}\n")
    prec = sum(1 for k in g if k[2]); print("groups", len(g), "precise", prec, "collapsed", len(g) - prec, "unanalyzed", len(un))


if __name__ == "__main__":
    main()
