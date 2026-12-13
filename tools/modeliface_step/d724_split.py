#!/usr/bin/env python3
"""D724: drive CitedKinds.lean in rounds from d722-step-cited.tsv; defs (and every Step def a cited statement or def
needs, transitively) -> Step.Interface.Ready; theorems -> the Step [F] facts class. Writes d724-split.tsv."""
import subprocess, sys, os, re, collections
P = sys.argv[1]; LEAN = sys.argv[2]; SCRIPT = f"{P}/rf/CitedKinds.lean"
AUX = re.compile(r"^(match_\d+|_sparseCasesOn_\d+|eq_\d+|eq_def|proof_\d+|_unfold|induct|else_eq|brecOn|below|casesOn|recOn|rec|noConfusion|noConfusionType|sizeOf_spec|inj|injEq|ctorIdx)$")
want = {}                                 # name -> module
for l in list(open(f"{P}/d722-step-cited.tsv"))[1:]:
    n, m, _ = l.rstrip("\n").split("\t"); want[n] = m
kind, uses, done = {}, collections.defaultdict(set), set()
outside = collections.defaultdict(set)    # Ready member -> {(module, constant)} outside the Step scope
todo = dict(want)
rnd = 0
while todo:
    rnd += 1
    mods = sorted(set(todo.values()))
    open("/tmp/l62_ckmods.txt", "w").write("\n".join(mods) + "\n")
    open("/tmp/l62_ckwant.txt", "w").write("\n".join(todo) + "\n")
    r = subprocess.run(["bash", "-c", f"ulimit -t 50; LEAN_NUM_THREADS=1 taskset -c 10 {LEAN} --run {SCRIPT}"],
                       capture_output=True, text=True)
    print(f"round {rnd}: {len(todo)} names in {len(mods)} modules rc={r.returncode}", file=sys.stderr)
    if r.returncode: sys.exit(r.stderr[-2000:])
    done |= set(todo); todo = {}
    for l in r.stdout.split("\n"):
        f = l.split("\t")
        if f[0] == "K": kind[f[1]] = (f[2], f[3]); cur = f[1]
        elif f[0] == "O": outside[cur].add((f[1], f[2]))
        elif f[0] == "U":
            root = ".".join(x for x in f[2].split(".") if not AUX.match(x)) if any(AUX.match(x) for x in f[2].split(".")) else f[2]
            uses[f[1]].add(root)
            if root not in done and root not in todo and root != f[1]: todo[root] = f[3]
# only defs-like dependencies need carrying; theorem deps of defs are rare (proof terms inside defs) -> report
rows = []
for n, (m, k) in sorted(kind.items(), key=lambda x: (x[1][0], x[0])):
    side = "facts-class" if k == "thm" else "ready"
    why = "cited" if n in want else "statement-dep"
    rows.append((m, n, k, side, why))
with open(f"{P}/d724-split.tsv", "w") as o:
    o.write("v10_module\tdecl\tkind\tside\twhy\n")
    for r in rows: o.write("\t".join(r) + "\n")
# closure for Step.Interface.Ready imports (cut_decls --iface-needs): outside modules used by Ready members
with open(f"{P}/d724-ready-closure.tsv", "w") as o:
    seen = set()
    for n, (m, k) in kind.items():
        if k == "thm" and n in want: continue
        for mm, c in outside[n]:
            if (mm, c) not in seen: seen.add((mm, c)); o.write(f"{mm}\t{c}\n")
c = collections.Counter((r[3], r[4]) for r in rows)
for k, v in sorted(c.items()): print(k, v)
miss = [n for n in want if n not in kind]
print("cited but not found:", len(miss), miss[:5])
