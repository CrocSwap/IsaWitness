#!/usr/bin/env python3
"""split_forms.py FILE OUTER_NS [--common]: split a multi-form Forms module into one module per top-level form
namespace (<Mod>/<Form>.lean). With --common, everything inside OUTER_NS before the first form namespace goes to
<Mod>/Common.lean, which every part imports with `import all` (so its private helpers stay private). <Mod>.lean
becomes an umbrella publicly importing the parts; importers are unchanged."""
import os, re, sys
path, outer_ns = sys.argv[1], sys.argv[2]; common = "--common" in sys.argv
s = open(path).read(); L = s.split("\n")
mod_dir = path[:-5]; os.makedirs(mod_dir, exist_ok=True)
rel = path[path.index("IsaWitness/"):-5].replace("/", ".")
o = L.index(f"namespace {outer_ns}"); head, body = L[:o], L[o + 1:]
end = max(i for i, l in enumerate(body) if l == f"end {outer_ns}")
pre, blocks, cur, name = [], [], [], None
for l in body[:end]:
    m = re.match(r"^namespace (\w+)$", l)
    if name is None and m:
        if common and not blocks and not cur and m.group(1) == path.rsplit("/", 1)[1][:-5]:
            name, cur = "__common_ns__", [l]; continue
        name, cur = m.group(1), [l]; continue
    if name is None:
        if l.strip() and not common: raise SystemExit(f"text outside a form block: {l!r}")
        pre.append(l); continue
    cur.append(l)
    real = path.rsplit("/", 1)[1][:-5] if name == "__common_ns__" else name
    if l == f"end {real}":
        if name == "__common_ns__": pre.extend(cur)
        else: blocks.append((name, cur))
        name, cur = None, []
assert name is None, name
imports = [l for l in head if l.startswith(("import ", "public import "))]
rest = [l for l in head if not l.startswith(("import ", "public import ", "module"))][3:]
lic = head[:3]
names = [n for n, _ in blocks]
def emit(fn, extra_imports, inner):
    out = lic + ["module"] + imports + extra_imports + rest + [f"namespace {outer_ns}"] + inner + ["", f"end {outer_ns}", ""]
    open(os.path.join(mod_dir, fn), "w").write("\n".join(out))
ci = []
if common and any(x.strip() for x in pre):
    emit("Common.lean", [], pre); ci = [f"import all {rel}.Common"]
for n, b in blocks:
    text = "\n".join(b)
    deps = [f"public import {rel}.{o2}" for o2 in names if o2 != n and re.search(rf"(?<![\w.]){o2}\.", text)]
    # `open` is file-local: replay the prefix's top-level opens in every part (after Common is imported)
    opens = [l for l in pre if l.startswith("open ")] if ci else []
    emit(n + ".lean", (([f"public import {rel}.Common"] + ci) if ci else []) + deps, opens + b)
umb = lic + ["module"] + ([f"public import {rel}.Common"] if ci else []) + [f"public import {rel}.{n}" for n in names] + \
      ["", "/-! One module per form (generated split, gen/split_forms.py); this umbrella keeps importers unchanged. -/", ""]
open(path, "w").write("\n".join(umb))
print(f"{rel}: {len(names)} form modules" + (" + Common" if ci else ""))
