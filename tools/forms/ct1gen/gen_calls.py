"""ct-1: generate Forms.<Fam>.Calls<k> (per-form `calls_ok` by `ck_walk`) from the landed
Forms.<Fam>.Raises<k> modules (same form chunks). Usage: gen_calls.py <worktree> [--skip FAMILY,...]"""
import glob
import os
import re
import sys

W = sys.argv[1]
skip = set()
if "--skip" in sys.argv:
    skip = set(sys.argv[sys.argv.index("--skip") + 1].split(","))
made = []
for p in sorted(glob.glob(os.path.join(W, "IsaWitness/Forms/*/Raises*.lean"))):
    fam = p.split("/")[-2]
    if fam in skip or fam == "Table":
        continue
    s = open(p).read()
    forms = re.findall(r"theorem (\S+)\.raiseKinds_ok :", s)
    if not forms:
        continue
    table = re.search(r"public import (IsaWitness\.Forms\.\S+\.Table\d*)\n", s).group(1)
    k = os.path.basename(p)[len("Raises"):-len(".lean")]
    out = ["module", f"public import {table}", "public import IsaWitness.Forms.Kit.Calls.Table", "",
           f"/-! Call-kind facts (`calls_ok`) of the forms in `{table}`",
           "(gen_calls.py; cycle-design S3 V2). -/", "", "set_option autoImplicit false",
           "namespace IsaWitness.Forms.Impl", "open IsaWitness.Std", "public section", ""]
    for f in forms:
        sig = f"    {f}.data.AllProgs (·.Calls {f}.data.calls) := by"
        if len(sig) <= 100:
            out += [f"theorem {f}.calls_ok :", sig, "  ck_walk", ""]
        else:
            out += [f"theorem {f}.calls_ok :", f"    {f}.data.AllProgs",
                    f"      (·.Calls {f}.data.calls) := by", "  ck_walk", ""]
    out += ["end", "end IsaWitness.Forms.Impl", ""]
    q = os.path.join(os.path.dirname(p), f"Calls{k}.lean")
    open(q, "w").write("\n".join(out))
    made.append(q[len(W) + 1:-5].replace("/", "."))
print("\n".join(made))
