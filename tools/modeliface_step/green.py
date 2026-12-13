"""Green subset for a land: modules that compiled for real (not stubbed), whose Step deps are all green.
Everything else is git-rm'd on a land branch. Usage: green.py PROBE_OUT MODS_FILE > rm-list"""
import sys, os
sys.path.insert(0, "tools/modeliface_step"); import probe as P
O, want = sys.argv[1], [l.strip() for l in open(sys.argv[2]) if l.strip()]
files = P.step_files(".")
ok = {l.split("\t")[0] for l in open(O + "/times.tsv") if l.split("\t")[1] == "0"}
deps = {m: [d for d in P.imports(files[m]) if d in files] for m in files}
import re
def c6ok(path):
    for l in open(path):
        l = l.rstrip("\n")
        if len(l) > 100 and not (re.fullmatch(r"\s*[\w.'«»]+", l) and len(l.strip()) + 8 > 100): return False
    return True
ok = {m for m in ok if c6ok(files[m])}
green = {}
def g(m):
    if m in green: return green[m]
    green[m] = False
    green[m] = m in ok and all(g(d) for d in deps.get(m, []))
    return green[m]
for m in want:
    if m in files and not g(m): print(files[m])
print(sum(1 for m in want if m in files and g(m)), "green of", len(want), file=sys.stderr)
