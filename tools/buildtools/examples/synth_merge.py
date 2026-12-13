#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Example: a heavy chain h0..h4 (the critical path) and tiny side units t_i that each need h_i. The t_i are
mutually independent, so {t_i} can form closed merge sets; t_4 ends the critical path and must stay alone.

    synth_merge.py OUT.json FAMILY
"""
import json, sys
units = []
for i in range(5):
    units.append({"id": f"h{i}", "text": f"theorem h{i} : P{i} := by\n" + "  simp [rule]\n" * 120, "imports": ["X.Base"], "hint_s": 4.0,
                  "deps": [f"h{i-1}"] if i else []})
    units.append({"id": f"t{i}", "text": f"theorem t{i} : Q{i} := by\n  exact h{i}\n", "imports": [], "deps": [f"h{i}"]})
json.dump({"family": sys.argv[2], "prefix": "Synth.M", "max_s": 30, "small_s": 5, "units": units}, open(sys.argv[1], "w"), indent=1)
