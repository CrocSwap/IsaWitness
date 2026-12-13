#!/usr/bin/env python3
"""Unknown names in probe logs -> (name, v10 module declaring it, within the failing module's v10 import closure).
Usage: names_from_logs.py PROBE_OUT V10 > names.tsv"""
import os, re, sys, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gen_step_port as G, cut_decls as C
O, V = sys.argv[1], sys.argv[2]
pm = G.tsv("IsaWitness/ModelIface/Step/PORTMAP.tsv")
v10_of = {r[1]: r[0] for r in pm if r[1] != "-"}
decls = {}
def decl_names(m):
    if m not in decls:
        p = G.mod_path(V, m)
        decls[m] = set()
        if os.path.exists(p):
            for l in open(p):
                d = C.DECL.match(l)
                if d: decls[m].add(d.group(3).split(".")[-1])
                s = re.match(r'^(?:(?:local|scoped)\s+)?(?:macro|syntax)\s+"([^"]+)"', l)
                if s: decls[m].add(s.group(1))
    return decls[m]
rows = set()
for f in os.listdir(O + "/logs"):
    if f.endswith(".stub.log"): continue
    mod = f[:-4]; v = v10_of.get(mod)
    if not v: continue
    log = open(O + "/logs/" + f).read()
    names = set(re.findall(r"Unknown (?:identifier|constant) `([^`]+)`", log))
    names |= {"quiet_tac"} if "unknown tactic" in log and "quiet_tac" in open(G.mod_path(V, v)).read() else set()
    if not names: continue
    clo = C.closure(V, C.v10_imports(V, v)) | {v}   # the root sees all its own imports
    for n in names:
        short = n.split(".")[-1]
        hits = [m for m in clo if m != v and short in decl_names(m)]
        for h in hits[:2]: rows.add((n, h))
print("name\tv10_module")
for n, h in sorted(rows): print(f"{n}\t{h}")
