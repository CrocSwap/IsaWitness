#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Example/validation: turn existing modules of a tree into a pack.py manifest (one unit per module body).

    repack_old.py TREE PREFIX FAMILY OUT.json MODULE ...

Each module's body (after its imports) is one unit, wrapped in `section ... end`; imports among the given modules
become unit deps, the rest stay external imports. Used to re-run recipe G (prof-P4b MergeI10) through the packer.
"""
import json, os, re, sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import costmodel as cm

tree, prefix, family, out, mods = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4], sys.argv[5:]
IMP = re.compile(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.']+)\s*$")
units = []
for m in mods:
    L = open(os.path.join(tree, m.replace(".", "/") + ".lean")).read().split("\n")
    imps, start = [], 0
    for i, l in enumerate(L):
        mm = IMP.match(l)
        if mm:
            imps.append(mm.group(1)); start = i + 1
        if l.startswith("@[expose] public section"):
            start = i + 1
            break
    body = "\n".join(L[start:])
    units.append({"id": m, "text": f"-- ===== {m}\nsection\n{body}\nend\n",
                  "imports": [i for i in imps if i not in mods], "deps": [i for i in imps if i in mods]})
man = {"family": family, "prefix": prefix, "header": "module\n", "preamble": "\n@[expose] public section\n",
       "max_s": 30, "small_s": 30, "units": units}
Path(out).write_text(json.dumps(man, indent=1))
print(f"{len(units)} units -> {out}")
