"""ct-1: generate Forms.<Fam>.Frames<k> (per-form `framesOk` by `fk_walk`) from the landed
Forms.<Fam>.Raises<k> modules (same form chunks). Usage: gen_frames.py <worktree> [--skip FAMILY,...]"""
import glob
import os
import re
import sys

W = sys.argv[1]
skip = set()
if "--skip" in sys.argv:
    skip = set(sys.argv[sys.argv.index("--skip") + 1].split(","))

fam_frames = {}
for dp in sorted(glob.glob(os.path.join(W, "IsaWitness/Forms/*/Data*.lean"))):
    fam = dp.split("/")[-2]
    if fam == "Common":
        continue
    ns = []
    lines = open(dp).read().splitlines()
    for i, line in enumerate(lines):
        m = re.match(r"^namespace (\S+)", line)
        if m:
            ns.append(m.group(1))
        if re.match(r"^end (\S+)", line) and ns:
            ns.pop()
        m2 = re.match(r"^theorem (\S+)", line)
        if m2:
            chunk = " ".join(lines[i:i+3])
            if "Frames " in chunk or ".Frames " in chunk:
                full = ".".join(ns + [m2.group(1)])
                if full.startswith("IsaWitness.Forms.Impl."):
                    full = full[len("IsaWitness.Forms.Impl."):]
                fam_frames.setdefault(fam, []).append(full)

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
    out = ["module", f"public import {table}", "public import IsaWitness.Forms.Kit.Frames.Table", "",
           f"/-! Frame-preservation facts (`framesOk`) of the forms in `{table}`",
           "(gen_frames.py; cycle-design S3 V2). -/", "", "set_option autoImplicit false",
           "namespace IsaWitness.Forms.Impl", "open IsaWitness.Std", "public section", ""]
    for fl in fam_frames.get(fam, []):
        out.append(f"fk_frame {fl}")
    if fam_frames.get(fam):
        out.append("")
    for f in forms:
        sig = f"    {f}.data.AllProgs (·.FramesOK) := by"
        if len(sig) <= 100:
            out += [f"theorem {f}.framesOk :", sig, "  fk_walk", ""]
        else:
            out += [f"theorem {f}.framesOk :", f"    {f}.data.AllProgs",
                    "      (·.FramesOK) := by", "  fk_walk", ""]
    out += ["end", "end IsaWitness.Forms.Impl", ""]
    q = os.path.join(os.path.dirname(p), f"Frames{k}.lean")
    open(q, "w").write("\n".join(out))
    made.append(q[len(W) + 1:-5].replace("/", "."))
print("\n".join(made))
