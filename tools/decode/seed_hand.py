#!/usr/bin/env python3
"""Copy Decode's hand-written modules (every IsaWitness/ModelIface/Decode file that is not an active
gen/GENERATORS.tsv row of COMMAND) from REPO to OUT, so generators run into a fresh RW_GEN_OUT can read them.
Generated files are never copied. Usage: seed_hand.py REPO OUT COMMAND"""
import csv, shutil, sys
from pathlib import Path
repo, out, command = Path(sys.argv[1]), Path(sys.argv[2]), sys.argv[3]
gen = set()
with open(repo / "gen/GENERATORS.tsv") as f:
    for row in csv.reader(f, delimiter="\t"):
        if len(row) >= 5 and row[4] == "active" and row[3] == command:
            gen.add(row[0])
n = 0
for p in sorted((repo / "IsaWitness/ModelIface/Decode").rglob("*.lean")):
    rel = p.relative_to(repo).as_posix()
    if rel in gen:
        continue
    q = out / rel; q.parent.mkdir(parents=True, exist_ok=True); shutil.copyfile(p, q); n += 1
print(f"seed_hand: {n} hand-written files copied, {len(gen)} generated paths left to the generators")
