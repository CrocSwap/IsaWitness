#!/usr/bin/env python3
"""ct-1 (C9, SPRINT-90): in Forms Data sources, replace model register getters named in simp/rw/unfold lists by
modsys's RegGet rfl equations (RegGet.<g>_get) and drop Model.Regs.ref_BitVec_64. Only list entries (token followed
by ',' or ']') change. Adds the RegGet import where needed. Usage: fix_c9_regget.py REGGET.lean FILE..."""
import re, sys
G = set(re.findall(r"theorem (\w+)_get\b", open(sys.argv[1]).read()))
IMP = "public import IsaWitness.ModelIface.Core.Interface.RegGet"
tot = 0
for p in [a for a in sys.argv[2:] if not a.startswith('--')]:
    s = open(p).read(); n0 = s
    s, a = re.subn(r"Model\.Register\.(\w+?)(_get)?(?=\s*[,\]])",
                   lambda m: f"RegGet.{m.group(1)}_get" if m.group(1) in G else m.group(0), s)
    if "--drop-ref" in sys.argv:   # only once every getter in the file has an equation (RegGet2)
        s = re.sub(r"Model\.Regs\.ref_BitVec_64,\s*", "", s)
        s = re.sub(r",\s*Model\.Regs\.ref_BitVec_64(?=\s*\])", "", s)
    if s != n0:
        if IMP not in s:
            s = re.sub(r"(public import IsaWitness\.ModelIface\.Core\.Interface\.Model\n)", r"\1" + IMP + "\n", s, count=1)
        open(p, "w").write(s); c = len(re.findall(r"RegGet\.\w+_get", s)); tot += c
        print(p, c)
print("total", tot)
