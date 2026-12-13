"""D592: replace `open` of Sail/ArmFull namespaces by `open IsaWitness.ModelIface.Model` (bodies stay as signed).
--check reverses it for compile checks against v10cold (where the re-export namespace does not exist).
Usage: reopen.py [--check] FILE.lean..."""
import re, sys
MODEL = ("Sail", "ArmFull")
check = sys.argv[1] == "--check"
for fn in sys.argv[1 + check:]:
    out = []
    for l in open(fn).read().split("\n"):
        m = re.match(r"^open (.*)$", l)
        if not check and m and "(" not in m.group(1) and "hiding" not in m.group(1):
            ns = m.group(1).split(); mod = [n for n in ns if n.split(".")[0] in MODEL]
            rest = [n for n in ns if n.split(".")[0] not in MODEL]
            if mod: out.append("open IsaWitness.ModelIface.Model")
            if rest: out.append("open " + " ".join(rest))
            continue
        if check and l == "open IsaWitness.ModelIface.Model":
            out.append("open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions"); continue
        out.append(l)
    open(fn, "w").write("\n".join(out))
