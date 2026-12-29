import os, sys, time
sys.path.insert(0, "chk/tools/checks")
import rwcheck as R
t0 = time.time()
REPO, WT = map(os.path.expanduser, ("~/fleet/repos/IsaWitness", "~/fleet/rw/IsaWitness-rewrite"))
ns_text = R.show(REPO, "main", "NAMESPACES.tsv") + "IsaWitness.Std.MemModel.Bridge\tmemmodel-bridge\tmodel-interface\t.\n"
tree = R.Tree(REPO, "main", R.Namespaces(ns_text))
c4, c5, _ = R.stored_times(WT)
def run(label, extra):
    tr = tree; mods0 = dict(tr.modules); imp0 = dict(tr.imports)
    t4, t5 = dict(c4), dict(c5)
    for m, (deps, t) in extra.items():
        tr.modules[m] = ("x", "x"); tr.imports[m] = {(d, False) for d in deps}; t4[m] = t; t5[m] = t
    v = {"C4 module-time": [], "C5 cold-budget": []}
    f = R.budget_checks(tr, t4, v, t5)
    tr.modules, tr.imports = mods0, imp0
    print("==", label)
    for k, val in f.items():
        if any(s in k for s in ("total", "critical", "simulated", "slowest", "over 60", "upper")): print("  ", k, ":", val)
    for k, val in v.items():
        if val: print("  VIOL", k, val[:3])
B = "IsaWitness.Std.MemModel.Bridge."
LAND = 1.51
rows = [l.rstrip("\n").split("\t") for l in open("dc_state.tsv") if l.split("\t")[3] == "OK"]
p0 = {B+"Closure": (["ArmFull"], 5*LAND), B+"MemReify": ([B+"Closure"], 5*LAND),
      B+"ReadLogged": ([B+"MemReify"], 5*LAND), B+"Direct": ([B+"ReadLogged"], 5*LAND)}
chain = {}
for r in rows:
    k = int(r[0]); m = B + f"DCone.D{k:03d}"
    chain[m] = ([B+"Direct"] + ([B+f"DCone.D{k-1:03d}"] if k else []), float(r[4])*LAND)
last = B + f"DCone.D{len(rows)-1:03d}"
run("main as is", {})
run("main + P0 + R0 full cone (25-module chain, measured x1.51)",
    dict(p0, **chain, **{B+"Export.Core": ([last], 3*LAND)}))
tot = sum(t for _, t in chain.values())
print("R0 chain land-scale total", round(tot), "A725-s; max module",
      round(max(t for _, t in chain.values()), 1), "; chain CP incl P0", round(tot + 20*LAND))
