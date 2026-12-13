#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Example: a synthetic G-shaped manifest (assume-guarantee ok.f per function, then a shallow link pass) to exercise
split, merge and the critical-path guard. Not Lean that compiles: costs come from the model, which reads text only.

    synth_g.py OUT.json [N_FUNCS] [SEED]
"""
import json, random, sys
out = sys.argv[1]; n = int(sys.argv[2]) if len(sys.argv) > 2 else 2000; rng = random.Random(int(sys.argv[3]) if len(sys.argv) > 3 else 1)
units = []
for i in range(n):
    steps = max(1, int(rng.lognormvariate(2.5, 1.0)))            # proof steps per function: heavy tail
    body = "\n".join("  exact step_rule_%d h%d" % (k % 7, k) for k in range(steps))
    units.append({"id": f"ok{i}", "text": f"theorem ok_{i} : RespectsP sig_{i} (f_{i}) := by\n{body}\n",
                  "imports": ["ArmModelIface.F.Summary", "ArmModelIface.G.Data"], "deps": [], "group": f"band{i % 5}"})
# link pass: one link unit per 50 functions, then a root link over them (the plan's critical path)
links = []
for j in range(0, n, 50):
    lid = f"link{j // 50}"
    body = "\n".join(f"  ok_{k} _" for k in range(j, min(n, j + 50)))
    units.append({"id": lid, "text": f"theorem {lid} : AllOk {j} := by\n  exact ⟨\n{body}⟩\n", "imports": [],
                  "deps": [f"ok{k}" for k in range(j, min(n, j + 50))]})
    links.append(lid)
units.append({"id": "root", "text": "theorem main : AllRootSpecs := by\n" + "\n".join(f"  exact {l}" for l in links) + "\n",
              "imports": [], "deps": links})
json.dump({"family": None, "prefix": "Synth.G", "max_s": 30, "small_s": 5, "units": units,
           "ready": {"ArmModelIface.F.Summary": 15.0, "ArmModelIface.G.Data": 30.0}}, open(out, "w"), indent=1)
print(f"{len(units)} units -> {out}")
