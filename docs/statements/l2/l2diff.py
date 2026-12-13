"""l2diff.py SETDIR GEN1 GEN2 OUT.md: the L2 re-sign package diff (D601/D604). Each signed L2 item (refset
l2-gb10.lean.txt + signed-restored.lean.txt) against its generic replacement (cycle-design's files), as a
TOKEN diff (comments dropped, whitespace ignored), so re-wrapping is not noise. NEW items are listed whole."""
import difflib, re, sys
st, g1, g2, out = sys.argv[1:5]
def strip(t): return re.sub(r"--[^\n]*", "", re.sub(r"/-.*?-/", "", t, flags=re.S))
HDR = re.compile(r"^(?:@\[[^\]]*\]\s*)*(?:(?:public|noncomputable|protected)\s+)*(theorem|def|structure|abbrev|inductive)\s+(\S+)", re.M)
def items(path):
    t = open(path).read(); ms = list(HDR.finditer(t)); d = {}
    for k, m in enumerate(ms):
        end = ms[k + 1].start() if k + 1 < len(ms) else len(t)
        body = t[m.start():end]
        # cut trailing doc comment of the next item and `end`/namespace lines
        body = re.split(r"\n/--|\nend |\nnamespace ", body)[0]
        d[m.group(2)] = body
    return d
S = {**items(st + "/l2-gb10.lean.txt"), **items(st + "/signed-restored.lean.txt")}
G = {**items(g1), **items(g2)}
tok = lambda s: re.findall(r"«[^»]*»|[A-Za-z_][A-Za-z0-9_.'!?]*|\d+#?\d*|\S", strip(s))
PAIRS = [("GB10ChipPart", "CycleChipPart"), ("gb10_chipPart_full", "chipPart_full_stmt"),
         ("gb10_chipPart", "chipPart_stmt"), ("gb10_cfg", "cfg_stmt"), ("gb10_userReadyCycle", "userReadyCycle_stmt"),
         ("gb10_cycle", "cycle_stmt"),
         ("gb10_cycle_satisfiable", "cycle_satisfiable_stmt"), ("gb10_cycle_satisfiable_mapped", "cycle_satisfiable_mapped_stmt"),
         ("KeptCondition", "KeptCondition"), ("keptConditions", "keptConditions"), ("KeptCondition.Holds", "KeptCondition.Holds"),
         ("gb10_negativeControl", "negativeControl_stmt")]
NEW = ["CycleChipValidFull", "CycleChipValid", "SatChoices", "SatValid"]
o = ["# L2 re-sign package (D601/D604): signed GB10 L2 statements → generic over `ChipProfile`, over S3 V2", "",
     "Token diff, comments dropped, whitespace ignored. `-` = signed text only, `+` = new text only.", ""]
for s, g in PAIRS:
    a, b = tok(S[s]), tok(G[g]); sm = difflib.SequenceMatcher(None, a, b, autojunk=False)
    ops = [op for op in sm.get_opcodes() if op[0] != "equal"]
    o.append(f"## `{s}` → `{g}`: " + ("IDENTICAL (tokens)" if not ops else f"{len(ops)} change(s)"))
    if ops:
        o.append("```diff")
        for tag, i1, i2, j1, j2 in ops:
            ctx = " ".join(a[max(0, i1 - 4):i1])
            if i2 > i1: o.append(f"- …{ctx} [" + " ".join(a[i1:i2]) + "]")
            if j2 > j1: o.append(f"+ …{ctx} [" + " ".join(b[j1:j2]) + "]")
        o.append("```")
    o.append("")
def fields(body):
    body = strip(body); body = body.split(" where", 1)[1] if " where" in body else ""
    return {m.group(1): " ".join(m.group(2).split()) for m in re.finditer(r"^  (\w+) :(.*?)(?=^  \w+ :|\Z)", body, re.M | re.S)}
fs = {**fields(S["S3RunHypsBase"]), **fields(S["S3RunHyps"])}; fv = fields(G["S3RunHypsV2"])
o.append("## `S3RunHypsBase` + `S3RunHyps` (signed, V1) → `S3RunHypsV2`: by field")
o.append(f"Signed fields {len(fs)}, V2 fields {len(fv)}. Same name and same text (whitespace ignored): "
         f"{sum(1 for k in fs if k in fv and fs[k] == fv[k])}.")
o.append("- removed: " + (", ".join(f"`{k}`" for k in fs if k not in fv) or "none"))
o.append("- added: " + (", ".join(f"`{k}`" for k in fv if k not in fs) or "none"))
o.append("- same name, different text: " + (", ".join(f"`{k}`" for k in fs if k in fv and fs[k] != fv[k]) or "none"))
o.append("")
dropped = []

o.append("## NEW items (not in the signed text), whole\n")
for n in NEW:
    o += ["```lean", G[n].rstrip(), "```", ""]
open(out, "w").write("\n".join(o))
print(out, len(o), "lines")
