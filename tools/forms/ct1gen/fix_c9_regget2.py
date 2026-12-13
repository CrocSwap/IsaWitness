#!/usr/bin/env python3
"""ct-1 (C9, D755): map the remaining model names in simp/rw/unfold lists onto modsys's RegGet2 rfl equations.
Usage: fix_c9_regget2.py REGGET2.lean FILE..."""
import re, sys
T = set(re.findall(r"^theorem (\w+)", open(sys.argv[1]).read(), re.M))
FULL = "IsaWitness.Forms.Impl.regMap_set_set_same"


def rep(m):
    q = m.group(1)
    if q.startswith("Register."):
        x = q[len("Register."):]
        if x.endswith("_set") and x in T:
            return f"RegGet.{x}"
        if f"{x}_get" in T:
            return f"RegGet.{x}_get, RegGet.{x}_set"
    if q.startswith("Regs.ref_"):
        b = q[len("Regs."):]
        if f"{b}_get" in T:
            return f"RegGet.{b}_get, RegGet.{b}_set"
    if q == "RegMap.set_set_same":
        return FULL
    d = q.replace(".", "_") + "_def"
    if d in T:
        return f"RegGet.{d}"
    return m.group(0)


IMP = "public import IsaWitness.ModelIface.Core.Interface.RegGet2"
for p in sys.argv[2:]:
    s = open(p).read()
    s0 = s
    s = re.sub(r"Model\.((?:Register|Regs|RegMap|BitVec|PreSail|SailReal)\.\w+|IsZero)(?=\s*[,\]])", rep, s)
    if s == s0:
        continue
    if IMP not in s:
        s = re.sub(r"(public import IsaWitness\.ModelIface\.Core\.Interface\.Model\n)", r"\1" + IMP + "\n", s, count=1)
    out = []
    for ln in s.split("\n"):  # C6: re-break lines the two-name expansion made too long
        while len(ln) > 100 and ", " in ln[:100]:
            cut = ln[:100].rfind(", ") + 1
            ind = len(ln) - len(ln.lstrip())
            out.append(ln[:cut])
            ln = " " * (ind if ln.lstrip().startswith(("RegGet", "Model")) else ind + 4) + ln[cut:].lstrip()
        out.append(ln)
    open(p, "w").write("\n".join(out))
    print(p)
