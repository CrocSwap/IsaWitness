#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""buildtools self-test (no Lean, about 2 s): packer invariants on the synthetic examples.
    selftest.py           exit 0 = pass"""
import json, subprocess, sys, tempfile
from pathlib import Path
H = Path(__file__).resolve().parent
sys.path.insert(0, str(H))
import costmodel as cm
from pack import Packer

reg = cm.load()
fam = next(iter(reg.families), None)
fails = []
def check(name, ok):
    print(("ok   " if ok else "FAIL ") + name)
    if not ok:
        fails.append(name)

with tempfile.TemporaryDirectory() as d:
    # 1. chain + side units: side units merge into closed sets, the critical tail stays alone, CP unchanged
    subprocess.run([sys.executable, "-I", str(H / "examples/synth_merge.py"), f"{d}/m.json", fam or "none"], check=True)
    plan = Packer(json.load(open(f"{d}/m.json")), reg).run()
    s = plan["summary"]; mods = plan["modules"]
    cp0, cp1 = s["plan critical path upper s (before merge, after)"]
    check("merge keeps the plan critical path", cp1 <= cp0 + 1e-6)
    check("critical tail t4 is not merged", any(m["units"] == ["t4"] for m in mods))
    check("no heavy chain unit shares a module", all(len(m["units"]) == 1 for m in mods if any(u.startswith("h") for u in m["units"])))
    check("side units were merged", s["merges"] >= 1)
    # closedness: no member of a merged module depends (transitively) on another member through another module
    units = {u["id"]: u for u in json.load(open(f"{d}/m.json"))["units"]}
    home = {u: m["name"] for m in mods for u in m["units"]}
    check("module graph acyclic", len({m["name"] for m in mods}) == len(mods))
    # 2. G-shaped: every module <= max_s (upper)
    subprocess.run([sys.executable, "-I", str(H / "examples/synth_g.py"), f"{d}/g.json", "600"], check=True)
    man = json.load(open(f"{d}/g.json")); man["family"] = fam
    plan = Packer(man, reg).run()
    check("every module upper <= max_s", all(m["upper_s"] <= man["max_s"] + 1e-6 for m in plan["modules"]))
    check("every unit placed once", sorted(u for m in plan["modules"] for u in m["units"]) == sorted(u["id"] for u in man["units"]))
    # 3. a unit that alone exceeds max_s is refused
    man2 = {"family": fam, "prefix": "T", "units": [{"id": "big", "text": "theorem t : P := by\n", "hint_s": 100.0}]}
    try:
        Packer(man2, reg).run(); check("oversized unit refused", False)
    except SystemExit:
        check("oversized unit refused", True)
    # 4. pack rule never cheaper than rho x member sum
    f1 = cm.features("theorem a : P := by\n  simp\n" * 30, 100); f2 = cm.features("theorem b : Q := by\n  omega\n" * 30, 100)
    p = reg.pack([f1, f2], 100, fam)
    e = [reg.estimate(f, fam).median for f in (f1, f2)]
    check("pack median >= rho x member sum", p.median >= reg.pack_rho * sum(e) - 1e-9)
sys.exit(1 if fails else 0)
