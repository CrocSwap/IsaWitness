#!/usr/bin/env python3
"""D722 per-module cut list: from d722-edges.tsv (rf/FormsCut.lean over the Step-scope modules downstream of Forms
data) classify each declaration as form (uses an IsaWitness.Std.Forms.* constant, directly or through another form
declaration) or generic. Writes d722-cut.tsv (module, decl, side, reason) and d722-modules.tsv (module, kind, counts)."""
import re, sys, collections
P = sys.argv[1]
AUX = re.compile(r"^(match_\d+|_sparseCasesOn_\d+|eq_\d+|eq_def|proof_\d+|_unfold|induct|else_eq|_cstage\d*|"
                 r"brecOn|below|casesOn|recOn|rec|noConfusion|noConfusionType|mk|sizeOf_spec|inj|injEq|ctorIdx|_proof_\d+)$")
mod_of, uses, forms = {}, collections.defaultdict(set), {}
for l in open(f"{P}/d722-edges.tsv"):
    f = l.rstrip("\n").split("\t")
    if f[0] == "D": mod_of[f[2]] = f[1]
    elif f[0] == "E": uses[f[1]].add(f[2])
    elif f[0] == "F": forms.setdefault(f[1], f[2])
rev = collections.defaultdict(set)
for a, bs in uses.items():
    for b in bs: rev[b].add(a)
reason = dict(forms)
work = list(forms)
while work:
    b = work.pop()
    for a in rev[b]:
        if a not in reason: reason[a] = b; work.append(a)
direct = set(open("/tmp/l62_direct.txt").read().split())
src = lambda n: not any(AUX.match(x) for x in n.split("."))
cnt = collections.defaultdict(lambda: [0, 0])
with open(f"{P}/d722-cut.tsv", "w") as o:
    o.write("v10_module\tdecl\tside\treason\n")
    for d, m in sorted(mod_of.items(), key=lambda x: (x[1], x[0])):
        if not src(d): continue
        side = "form" if d in reason else "generic"
        cnt[m][side == "form"] += 1
        o.write(f"{m}\t{d}\t{side}\t{reason.get(d, '')}\n")
kinds = collections.Counter()
with open(f"{P}/d722-modules.tsv", "w") as o:
    o.write("v10_module\tdirect\tkind\tgeneric\tform\n")
    for m, (g, f) in sorted(cnt.items()):
        k = "all-form" if g == 0 else "generic" if f == 0 else "mixed"
        kinds[(m in direct, k)] += 1
        o.write(f"{m}\t{'direct' if m in direct else 'downstream'}\t{k}\t{g}\t{f}\n")
for k, v in sorted(kinds.items()): print(("direct" if k[0] else "downstream"), k[1], v)
print("decls:", sum(sum(v) for v in cnt.values()), "form:", sum(v[1] for v in cnt.values()))
# generic Step declarations that per-form declarations cite: Forms private must reach them (a Step export/interface)
need = collections.Counter()
for a in reason:
    if a in forms and not src(a): pass
    for b in uses.get(a, ()):
        if b not in reason and src(b): need[b] += 1
with open(f"{P}/d722-step-cited.tsv", "w") as o:
    o.write("decl\tv10_module\tcited_by_form_decls\n")
    for b, n in need.most_common(): o.write(f"{b}\t{mod_of.get(b, '?')}\t{n}\n")
print("generic decls cited by per-form decls:", len(need), "in", len({mod_of.get(b) for b in need}), "modules")
