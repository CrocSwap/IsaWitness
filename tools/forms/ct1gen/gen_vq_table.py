#!/usr/bin/env python3
"""ct-1 (D869): generate IsaWitness/Forms/Table/ViewQuiet.lean dispatching per-form viewQuiet_ok
over Export.data. Usage: gen_vq_table.py ROOT"""
import glob
import os
import re
import sys

root = sys.argv[1]
F = os.path.join(root, "IsaWitness", "Forms")
form_src = open(os.path.join(root, "IsaWitness/Base/Interface/Form.lean")).read()
body = form_src[form_src.index("inductive Form where"):]
ctors = []
for line in body.split("\n")[1:]:
    m = re.match(r"  \| (\S+)\s*$", line)
    if not m:
        break
    ctors.append(m.group(1).strip("«»"))

tbl = {}
for p in glob.glob(f"{F}/*/Table*.lean"):
    for d in re.findall(r"^def (\S+)\.data : FormData", open(p).read(), re.M):
        tbl[d] = p

rhs = {}
for p in glob.glob(f"{F}/*/Data*.lean"):
    for m in re.finditer(r"^abbrev (\S+) :\s*\n?\s*Form :=\s*\n?\s*(\S+)", open(p).read(), re.M):
        rhs[m.group(1)] = m.group(2)


def ctor(n, seen=()):
    r = rhs.get(n)
    if r is None or n in seen:
        raise SystemExit(f"cannot resolve {n}")
    return (r[len("Form."):] if r.startswith("Form.") else ctor(r, seen + (n,))).strip("«»")


data_of = {}
for d in tbl:
    c = ctor(d + ".form")
    data_of[c] = d

vq = set()
for p in glob.glob(f"{F}/*/ViewQuiet*.lean"):
    if "/Kit/" in p or "/Table/" in p or "/Export/" in p:
        continue
    vq |= set(re.findall(r"theorem (\S+)\.viewQuiet_ok :", open(p).read()))
missing = [d for d in data_of.values() if d not in vq]
if missing:
    raise SystemExit(f"no viewQuiet_ok for {missing[:3]}")

vmods = sorted({os.path.relpath(p, root)[:-5].replace("/", ".")
                for p in glob.glob(f"{F}/*/ViewQuiet*.lean")
                if "/Kit/" not in p and "/Table/" not in p and "/Export/" not in p})


def q(c):
    return c if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", c) else f"«{c}»"


def wrap(head, tail):
    one = f"{head} => {tail}"
    if len(one) <= 100:
        return [one]
    if len(head) <= 100:
        return [head, f"    => {tail}"]
    c, _, rest = head.partition(", ")
    return [c, f"      , {rest}", f"    => {tail}"]


L = ["module", "public import IsaWitness.Forms.Table.Data",
     "public import IsaWitness.Cycle.Interface.S3.Calls"] + [f"public import {m}" for m in vmods] + [
    "", "/-! Dispatch of the per-form view-quiet facts over `Export.data` (gen_vq_table.py, D869). -/",
    "", "public section", "set_option autoImplicit false", "namespace IsaWitness.Forms",
    "open IsaWitness.Std IsaWitness.Std.Cycle.Proof IsaWitness.Forms.Impl", "",
    "open Form in",
    "theorem Export.viewQuiet_ok : ∀ (f : Form) (d : FormData f), Export.data f = some d →",
    "    d.AllProgs (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm)"]
for c in ctors:
    L += wrap(f"  | {q(c)}, _, h",
              f"by cases h; exact {data_of[c]}.viewQuiet_ok" if c in data_of else "nomatch h")
L += ["", "end IsaWitness.Forms", "end", ""]
open(f"{F}/Table/ViewQuiet.lean", "w").write("\n".join(L))
long = [l for l in L if len(l) > 100]
if long:
    raise SystemExit(f"C6: {long[0]}")
print(f"Table.ViewQuiet generated: {len(data_of)} forms, {len(vmods)} modules")
