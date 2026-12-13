"""Build the D618 amendment: the signed L2Sat with SatValid replaced and RefConfigR1 imported.
Usage: mkAmend.py SIGNED_L2SAT SATVALID_TXT OUT REFMOD"""
import re, sys
s = open(sys.argv[1]).read(); new = open(sys.argv[2]).read().rstrip() + "\n"
i = s.index("/-- NEW (D601): decidable, data-only consistency"); j = s.index("/-- CHANGED (signed `gb10_cycle_satisfiable`")
s = s[:i] + new + "\n" + s[j:]
s = s.replace("public import CycleDraft.L2\n", f"public import CycleDraft.L2\npublic import {sys.argv[4]}\n", 1)
open(sys.argv[3], "w").write(s)
