"""Split the syntax/macro/elab blocks of a Core.P module into Core.Tools.Helpers.<P path>.Tactic.

usage: split.py SRC_ROOT OUT_ROOT P_PATH [HELPER_IMPORT ...]
P_PATH like Kit/LoadStore/Writeback. Writes OUT_ROOT/IsaWitness/ModelIface/Core/Tools/Helpers/
<P_PATH>/Tactic.lean (blocks verbatim, the source's open lines and namespace kept) and
OUT_ROOT/IsaWitness/ModelIface/Core/P/<P_PATH>.lean (blocks removed, the helper imported).
"""
import os, re, sys, pathlib
src_root, out_root, ppath = pathlib.Path(sys.argv[1]), pathlib.Path(sys.argv[2]), sys.argv[3]
extra = sys.argv[4:]
P = "IsaWitness/ModelIface/Core/P/" + ppath + ".lean"
L = (src_root / P).read_text().split("\n")
DECL = re.compile(r"^(syntax|macro|elab|macro_rules|elab_rules|meta def|meta partial def)\b")
def block_ranges(L):
    out = []; i = 0; n = len(L)
    while i < n:
        if DECL.match(L[i]):
            a = i
            # attach a preceding docstring and `open ... in` lines
            while a > 0 and (re.match(r"^open .* in$", L[a-1]) or L[a-1].rstrip().endswith("-/")):
                if L[a-1].rstrip().endswith("-/"):
                    b = a - 1
                    while not L[b].lstrip().startswith("/--"): b -= 1
                    a = b
                else:
                    a -= 1
            k = i + 1
            while k < n and (L[k][:1].isspace() or (L[k] == "" and k + 1 < n and L[k+1][:1].isspace())):
                k += 1
            out.append((a, k)); i = k
        else:
            i += 1
    return out
R = block_ranges(L)
EXTRA = [x for x in os.environ.get("SPLIT_EXTRA", "").split(",") if x]
for nm in EXTRA:
    i = next(j for j, l in enumerate(L) if re.match(r"^theorem " + re.escape(nm) + r"\b", l))
    k = i + 1
    while k < len(L) and L[k][:1].isspace(): k += 1
    if i > 0 and L[i-1].rstrip().endswith("-/"):
        i -= 1
        while not L[i].lstrip().startswith("/--"): i -= 1
    R.append((i, k))
R.sort()
if not R: sys.exit(f"{ppath}: no blocks")
ns = [l for l in L if l.startswith("namespace ")]
opens = [l for l in L if re.match(r"^open ", l) and not l.endswith(" in")]
helper_mod = "IsaWitness.ModelIface.Core.Tools.Helpers." + ppath.replace("/", ".") + ".Tactic"
body = []
for a, b in R:
    blk = L[a:b]
    # the quoted lemma names live in Core.P, which this module may not import: with hygiene off they
    # resolve where the tactic is used (the D665 contract), instead of failing as `name✝`.
    blk = ["set_option hygiene false in"] + blk
    body += blk
    if body and body[-1] != "": body.append("")
hdr = ["module", "-- Core.Tools [T] (D665): the tactic syntax of Core.P " + ppath.replace("/", ".") +
       ", moved", "-- verbatim. Its lemma names resolve where the tactic is used (no Core.P import)."]
hdr += ["public import " + m for m in extra] + ["public meta import Lean", "", "public section"]
hdr += [""] + ns[:1] + [""]
tail = ["end " + ns[0].split(" ", 1)[1]] if ns else []
out_h = out_root / ("IsaWitness/ModelIface/Core/Tools/Helpers/" + ppath + "/Tactic.lean")
out_h.parent.mkdir(parents=True, exist_ok=True)
out_h.write_text("\n".join(hdr + body + tail + ["end", ""]))
keep = []; idx = 0
cut = set()
for a, b in R: cut.update(range(a, b))
keep = [l for j, l in enumerate(L) if j not in cut]
# import the helper after the last import line
last = max(j for j, l in enumerate(keep) if re.match(r"^(public )?(meta )?import ", l))
keep.insert(last + 1, "public import " + helper_mod)
out_p = out_root / P
out_p.parent.mkdir(parents=True, exist_ok=True)
out_p.write_text("\n".join(keep))
tsv = out_root / "tactic-split.tsv"
if not tsv.exists():
    tsv.write_text("p_module\thelper_module\tfirst_line\toccurrence\tlines\n")
pmod = "IsaWitness.ModelIface.Core.P." + ppath.replace("/", ".")
with tsv.open("a") as fh:
    for a, b in R:
        occ = sum(1 for j in range(a + 1) if L[j] == L[a])
        fh.write(f"{pmod}\t{helper_mod}\t{L[a]}\t{occ}\t{b - a}\n")
print(f"{ppath}: {len(R)} blocks, {len(cut)} lines -> {helper_mod}")
