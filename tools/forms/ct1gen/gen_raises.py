#!/usr/bin/env python3
"""ct-1 (D660/D686/D706): per-form raise facts for the private Valid layer. For every Table module of the
Forms tree, emit IsaWitness/Forms/<Fam>/Raises<k>.lean (<= 12 forms each) proving, by a bare `rk_walk`
over Forms.Kit.Raises.Table:
  <form>.raiseKinds_ok : <form>.data.AllProgs (·.Raises <form>.data.raiseKinds)
  <form>.raises_ok     : <form>.data.raises = false → <form>.data.AllProgs (·.NoRaise)   (raises := false forms)
The FormValid assembly (Forms.<Fam>.Valid) cites these by name. Usage: gen_raises.py ROOT"""
import glob, os, re, sys
root = sys.argv[1]; CH = 12; nf = nr = 0; mods = []
for p in sorted(glob.glob(f"{root}/IsaWitness/Forms/*/Table*.lean")):
    mod = os.path.relpath(p, root)[:-5].replace("/", ".")
    fam = mod.split(".")[2]; tno = mod.split(".")[3][len("Table"):]
    txt = open(p).read()
    forms = []
    for blk in re.split(r"\n(?=(?:variable [^\n]*\n)?def )", txt):
        m = re.search(r"^def (\S+)\.data : FormData", blk, re.M)
        if m: forms.append((m.group(1), bool(re.search(r"^\s*raises := false", blk, re.M))))
    for i in range(0, len(forms), CH):
        chunk = forms[i:i + CH]; k = f"{tno}_{i // CH}" if len(forms) > CH else tno
        out = f"IsaWitness.Forms.{fam}.Raises{k}"
        L = ["module", f"public import {mod}", "public import IsaWitness.Forms.Kit.Raises.Table", "",
             f"/-! Raise facts of the forms in `{mod}`", "(gen_raises.py; D660/D706). -/", "",
             "set_option autoImplicit false", "namespace IsaWitness.Forms.Impl", "open IsaWitness.Std", "public section", ""]
        for nm, noraise in chunk:
            L += [f"theorem {nm}.raiseKinds_ok :", f"    {nm}.data.AllProgs", f"      (·.Raises {nm}.data.raiseKinds) := by",
                  "  rk_walk", ""]
            nf += 1
            if noraise:
                L += [f"theorem {nm}.raises_ok :", f"    {nm}.data.raises = false →", f"      {nm}.data.AllProgs (·.NoRaise) := by",
                      "  rk_walk", ""]
                nr += 1
        L += ["end", "end IsaWitness.Forms.Impl", ""]
        path = os.path.join(root, *out.split(".")) + ".lean"
        long = [l for l in L if len(l) > 100]
        if long: raise SystemExit(f"C6: {out}: {long[0]}")
        open(path, "w").write("\n".join(L)); mods.append(out)
print(f"forms {nf} raises_ok {nr} modules {len(mods)}")
