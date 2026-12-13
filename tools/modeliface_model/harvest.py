#!/usr/bin/env python3
"""Harvest the model names used by the owners' [F] drafts (D606) into tools/modeliface_model/names.txt.

Not a C11 generator (its inputs are branches, not the tree): the harvested list is committed and is an
input of gen_model.py, which is C11-active. Re-run before each ModelIface land:
  harvest.py [--extra=<names file>]... <repo> <base> <branch>... > tools/modeliface_model/names.txt
Drafts = every .lean file a branch changes relative to <base> under IsaWitness/ (outside ModelIface) or
instances/; private drafts count too, since their names become [F] text when they are split.
Output: one fully qualified model name per line, sorted; header comment lists the branches and shas.
"""
import re, subprocess, sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from gen_model import model_names, TARGETS, tokens_of  # noqa: E402

args = sys.argv[1:]
extra = []
while args and args[0].startswith("--extra="):
    extra.append(args.pop(0)[8:])
repo, base, branches = Path(args[0]), args[1], args[2:]
names = model_names(repo)
roots = sorted({s for s, _ in TARGETS} | {"Sail", "ArmFull"}, key=len, reverse=True)


def git(*a):
    return subprocess.run(["git", "-C", str(repo), *a], stdout=subprocess.PIPE, text=True, check=True).stdout


found, head = set(), []
for b in branches:
    sha = git("rev-parse", "--short=11", b).strip()
    files = [f for f in git("diff", "--name-only", f"{base}...{b}").split("\n")
             if f.endswith(".lean") and f.startswith(("IsaWitness/", "instances/"))
             and not f.startswith("IsaWitness/ModelIface/")]
    files = [f for f in files if git("cat-file", "-t", f"{b}:{f}").strip() == "blob"] if files else []
    n0 = len(found)
    for f in files:
        toks = tokens_of(git("show", f"{b}:{f}"))
        for pre in ("IsaWitness.ModelIface.Core.Model.", "IsaWitness.ModelIface.Model.", "ModelIface.Model.",
                    "Core.Model.", "Model."):          # spellings through the re-export (launch-1 C9 note)
            toks |= {t[len(pre):] for t in toks if t.startswith(pre)}
        for t in toks:
            for src in roots:
                if t.startswith(src + ".") and t in names:
                    found.add(t)
                elif src + "." + t in names:
                    found.add(src + "." + t)
    head.append(f"# {b} {sha}: {len(files)} [F] files, +{len(found) - n0} names")
for e in extra:
    n0 = len(found)
    found |= {l.split("\t")[0].strip() for l in open(e) if l.split("\t")[0].strip() in names}
    head.append(f"# extra {Path(e).name}: +{len(found) - n0} names")
print("\n".join(head + sorted(found)))
