#!/usr/bin/env python3
"""ct-1: per form, (1) every non-Forms kit program (a constant whose type ends in Prog) reachable from its case
programs through Forms-local definitions, all branches followed; (2) whether its calls list contains a
CheckedKinds kind (lane-c's ca_of_calls covers forms without one). Heuristic over the probe's printed text."""
import re, sys, collections
import gen_forms_data_lib as G
D, I, S, F = G.load("ext6_all.out")
P = "IsaWitness.Std."
CHECKED = set("""systemAccessTrap fpAccessTrap takeException alignmentAbort read readP write writeP writePO atomic atomicRCW
tagRead tagWrite load64B store64B store64BRet setExclusive exclusivePass gcsPush gcsPop debug failDsbTransaction profile query
sys sysInstr128 userSys""".split())
KINDS = set()
for n, x in G.IND.items():
    if G.pub(n).endswith(".CallKind"): pass
by_short = collections.defaultdict(list)
for n in D: by_short[G.pub(n).rsplit(".", 1)[-1]].append(n)
def resolve(tok, ctx):
    tok = tok.lstrip(".")
    for c in (tok if tok.startswith(P) else P + tok,):
        if c in D: return c
    # relative to the context namespace
    ns = G.pub(ctx).rsplit(".", 1)[0]
    while ns:
        c = ns + "." + tok
        if c in D: return c
        ns = ns.rsplit(".", 1)[0] if "." in ns else ""
    return None
def returns_prog(n):
    ty = D[n]["ty"].replace("\n", " ").strip()
    return bool(re.search(r"(^|→\s*|\s)(IsaWitness\.Std\.)?(Prog|[\w.]*ExecSpec\s+\S+|List\s+(IsaWitness\.Std\.)?Case)\s*$", ty))
def walk(expr, ctx, seen, kits, depth=0):
    for tok in set(re.findall(r"(?<![\w'])[A-Za-z_][\w.']*", expr)):
        c = resolve(tok, ctx)
        if not c or c in seen: continue
        seen.add(c)
        rel = G.pub(c)[len(P):]
        if rel.startswith("Forms."):
            if depth < 12: walk(D[c]["val"], c, seen, kits, depth + 1)
        elif returns_prog(c):
            kits.add(rel)
def kinds_of(expr, ctx, seen, depth=0):
    out = set(re.findall(r"(?:CallKind)?\.([a-z]\w*)\b", expr)) & (CHECKED | {"defect"} | set())
    allk = set(re.findall(r"(?:CallKind\.|\[|, |:: )\.?([a-z]\w*)", expr))
    for tok in set(re.findall(r"(?<![\w'])[A-Za-z_][\w.']*", expr)):
        c = resolve(tok, ctx)
        if c and c not in seen and depth < 10:
            seen.add(c); out |= kinds_of(D[c]["val"], c, seen, depth + 1)
    return out
old = {l.split("\t")[0]: l.rstrip("\n").split("\t") for l in open("form_kit_heads.tsv")}
rows = ["form\tcase_wrapper\theads\tkit_programs_all_branches\tchecked\tchecked_kinds\tcalls_expr"]
nchk = 0; kitcount = collections.Counter(); nokit = 0
for s_, a in S:
    if len(a) < 12: continue
    form = s_.rsplit(".", 1)[0]; rel = G.pub(form)[len(P):]
    kits = set(); walk(a[6], form + ".x", set(), kits)
    e = F.get(form); calls = e[4] if e and len(e) > 4 else ""
    ks = kinds_of(calls, form + ".x", set()) if calls else set()
    chk = sorted(ks & CHECKED)
    if chk: nchk += 1
    for k in kits: kitcount[k] += 1
    if not kits: nokit += 1
    o = old.get(rel, [rel, "?", "?"])
    rows.append(f"{rel}\t{o[1]}\t{o[2]}\t{','.join(sorted(kits))}\t{'yes' if chk else 'no'}\t{','.join(chk)}\t{calls[:120].replace(chr(10),' ')}")
open("form_kit_heads2.tsv", "w").write("\n".join(rows) + "\n")
print(f"{len(rows)-1} forms; checked {nchk}; no kit program reached {nokit}; distinct kit programs {len(kitcount)}", file=sys.stderr)
for k, c in kitcount.most_common(25): print(c, k, file=sys.stderr)
