"""Map every inventory form to the FormWitness constant and module that defines it.

Run from stdlib/. Reads forms.tsv (form -> step theorem) and scans IsaWitness/Std/Forms/**/*.lean
for `def witness`/`theorem witness` declarations with their namespaces. Writes JSON to argv[1].
"""
import json
import pathlib
import re
import sys

decl_re = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+)?(?:noncomputable\s+)?(?:def|abbrev|theorem)\s+([\w.«»']+)\s*(?::\s*FormWitness\b[^\n]*)?")
witness_type_re = re.compile(r":\s*(?:Std\.)?(?:IsaWitness\.Std\.)?FormWitness\b")

defs = {}  # fully qualified name -> module
for path in pathlib.Path("IsaWitness/Std/Forms").rglob("*.lean"):
    module = ".".join(path.with_suffix("").parts)
    stack = []
    for line in path.read_text().splitlines():
        m = re.match(r"^\s*namespace\s+([\w.«»]+)", line)
        if m:
            stack.append(m.group(1))
            continue
        m = re.match(r"^\s*end\s+([\w.«»]+)\s*$", line)
        if m and stack and stack[-1] == m.group(1):
            stack.pop()
            continue
        m = decl_re.match(line)
        if m and witness_type_re.search(line):
            name = m.group(1)
            fq = ".".join(stack + [name]) if not name.startswith("IsaWitness.") else name
            defs[fq] = module

rows = []
missing = []
for line in open("forms.tsv").read().splitlines()[1:]:
    cols = line.split("\t")
    form, thm, status = cols[0], cols[1], cols[2]
    ctor = form[len("decode_"):] if form.startswith("decode_") else form
    ns = thm.rsplit(".", 1)[0]
    cand = ns + (".fullWitness" if thm.endswith(".fullStep") else ".witness")
    if cand in defs:
        rows.append({"ctor": ctor, "witness": cand, "module": defs[cand], "status": status})
    else:
        missing.append({"ctor": ctor, "theorem": thm, "status": status})

json.dump({"rows": rows, "missing": missing}, open(sys.argv[1], "w"), indent=1)
print(len(rows), "mapped;", len(missing), "missing")
for m in missing[:20]:
    print("MISSING", m)
