"""ct-1: generate Forms.<Fam>.SeeFree<k>: per-form `raiseKinds_seeFree` (the `hk` of Cycle
`CensusSee.form_seeFree`) for every form whose raiseKinds avoid `.see`, by `decide`, in the same
chunks as Forms.<Fam>.Raises<k>. Usage: gen_seefree.py <worktree> <KINDS.tsv>"""
import glob
import os
import re
import sys

W, K = sys.argv[1], sys.argv[2]
kinds = {}
for line in open(K):
    f, _, ks = line.rstrip("\n").partition("\t")
    kinds[f] = ks
made, skipped = [], []
for p in sorted(glob.glob(os.path.join(W, "IsaWitness/Forms/*/Raises*.lean"))):
    s = open(p).read()
    forms = re.findall(r"theorem (\S+)\.raiseKinds_ok :", s)
    keep = []
    for f in forms:
        if f not in kinds:
            raise SystemExit(f"no KINDS row for {f}")
        if "see" in kinds[f].split(","):
            skipped.append(f)
        else:
            keep.append(f)
    if not keep:
        continue
    table = re.search(r"public import (IsaWitness\.Forms\.\S+\.Table\d*)\n", s).group(1)
    k = os.path.basename(p)[len("Raises"):-len(".lean")]
    out = ["module", f"public import {table}", "",
           f"/-! See-free raise kinds of the forms in `{table}` (gen_seefree.py): the `hk` premise of",
           "Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).",
           "-/", "", "set_option autoImplicit false", "namespace IsaWitness.Forms.Impl", "open IsaWitness.Std", ""]
    for f in keep:
        out += [f"theorem {f}.raiseKinds_seeFree :",
                f"    ∀ k ∈ {f}.data.raiseKinds,",
                "      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by",
                "  decide", ""]
    out += ["end IsaWitness.Forms.Impl", ""]
    q = os.path.join(os.path.dirname(p), f"SeeFree{k}.lean")
    open(q, "w").write("\n".join(out))
    made.append(q[len(W) + 1:-5].replace("/", "."))
print("\n".join(made))
print("skipped (raise .see):", len(skipped), file=sys.stderr)
