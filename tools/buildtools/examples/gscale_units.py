#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Calibration input: G-at-scale replay timings (burn-5 / surge-program-a) -> unit TSV and batch TSV.

    gscale_units.py G_SCALE_DIR UNITS.tsv BATCHES.tsv [--res res/all.tsv] [--override res/reglem15.tsv]
                    [--writes writes-8784.tsv]

UNITS.tsv: unit, seconds (replay, in-function), core (from res/*.driver.log), steps (script length: one rule index per line),
           steps2k = steps^2/1000 (straight-line runs cost superlinearly), writes (|writes| of the summary)
BATCHES.tsv: batch, process user seconds, core, units (comma-separated); a batch is one lean process = one module.
--override: fn, ms_before, ms_after (e.g. the per-register-lemma reruns of the tail); the after time replaces the
unit's time, and batches containing an overridden unit are dropped (their process time is pre-change).
"""
import argparse, os
ap = argparse.ArgumentParser()
ap.add_argument("dir"); ap.add_argument("units"); ap.add_argument("batches")
ap.add_argument("--res", default="res/sysexc.tsv"); ap.add_argument("--runs")
ap.add_argument("--override"); ap.add_argument("--writes")
ap.add_argument("--override-core", type=int, help="core the --override times were measured on (required with it)")
a = ap.parse_args()
d = a.dir
if a.override and a.override_core is None:
    raise SystemExit("--override needs --override-core (D574)")
OVERRIDE_CORE = a.override_core
import re
core_of = {}                           # batch -> core, from the driver logs (D574: tag every timing with its core)
for fn in os.listdir(os.path.join(d, "res")):
    if fn.endswith(".driver.log"):
        for ln in open(os.path.join(d, "res", fn)):
            m = re.search(r" (\S+) core(\d+)\b", ln)
            if m:
                core_of[m.group(1)] = int(m.group(2))
rows, batches, ucore = {}, {}, {}
for ln in open(os.path.join(d, a.res)):
    c = ln.rstrip("\n").split("\t")
    if len(c) >= 7 and c[2] == "replay" and c[3] == "ok":
        rows[c[0]] = float(c[4]) / 1000.0
        batches.setdefault(c[6], []).append(c[0])
        ucore[c[0]] = core_of[c[6]]
over = {}
if a.override:
    for ln in open(os.path.join(d, a.override)):
        c = ln.rstrip("\n").split("\t")
        if len(c) >= 3 and c[0] in rows:
            over[c[0]] = float(c[2]) / 1000.0
rows.update(over)
writes = {}
if a.writes:
    for ln in list(open(os.path.join(d, a.writes)))[1:]:
        c = ln.split("\t")
        writes[c[0]] = int(c[1])
steps = {}
for fn in rows:
    p = os.path.join(d, "scripts", "IsaWitness.Std.SummaryAuto.ok." + fn)
    if os.path.exists(p):
        steps[fn] = sum(1 for l in open(p) if l.strip())
with open(a.units, "w") as f:
    f.write("unit\tseconds\tcore\tsteps\tsteps2k" + ("\twrites" if writes else "") + "\n")
    for fn, s in rows.items():
        if fn in steps:
            core = OVERRIDE_CORE if fn in over else ucore[fn]
            f.write(f"{fn}\t{s}\t{core}\t{steps[fn]}\t{steps[fn] ** 2 / 1000.0}" + (f"\t{writes.get(fn, 0)}" if writes else "") + "\n")
runs = a.runs or a.res.replace(".tsv", ".runs.tsv")
nb = 0
with open(a.batches, "w") as f:
    f.write("batch\tuser_s\tcore\tunits\n")
    for ln in open(os.path.join(d, runs)):
        c = ln.rstrip("\n").split("\t")
        if len(c) >= 9 and c[1] == "replay" and c[0] in batches and not any(u in over for u in batches[c[0]]):
            f.write(f"{c[0]}\t{c[8]}\t{core_of[c[0]]}\t{','.join(batches[c[0]])}\n"); nb += 1
print(len(rows), "replay units;", len(steps), "with scripts;", len(over), "overridden;", nb, "batches kept")
