#!/usr/bin/env python3
"""ct-1: per form, the head kit program(s) its case programs reduce to (after the form's own wrappers).
Heuristic unfolding over the probe's printed values: from the cases expression take the ExecSpec argument, read
its `prog` field, and unfold Forms-local definitions until the head is a kit/Base program (non-Forms) or a
Prog constructor. Output: form, case wrapper, head(s), unfold chain."""
import re, sys, collections
import gen_forms_data_lib as G
D, I, S, F = G.load("ext6_all.out")
P = "IsaWitness.Std."
full = lambda s: s if s.startswith(P) or s.startswith("_private") else P + s
CTOR = re.compile(r"^(?:Prog\.)?(setRegs|call|test|raise|bump|bumps|choose|done|seq|thenProg)$")
def strip_binders(t):
    t = t.strip()
    while True:
        m = re.match(r"^fun\b[^=]*?=>\s*", t)
        if not m: return t
        t = t[m.end():].strip()
def head_of(t):
    t = strip_binders(t).lstrip("(").strip()
    t = re.sub(r"^(?:BtiStep\.bumps|\.bump\s+\d+\s*<\|)\s*", "", t)
    m = re.match(r"\.?([A-Za-z_][\w.']*)", t)
    return m.group(1) if m else None
def field(val, name):
    m = re.search(rf"\b{name}\s*:=\s*", val)
    if not m: return None
    i, depth = m.end(), 0
    for j in range(i, len(val)):
        c = val[j]
        if c in "([{⟨": depth += 1
        elif c in ")]}⟩":
            if depth == 0: return val[i:j]
            depth -= 1
        elif c == "," and depth == 0: return val[i:j]
    return val[i:]
def resolve(h, ctx):
    for c in (full(h), P + ctx.rsplit(".", 1)[0][len(P):] + "." + h if ctx.startswith(P) else None):
        if c and c in D: return c
    return None
def heads_of(expr, ctx, chain, depth=0):
    h = head_of(expr)
    if not h: return {"?"}
    if CTOR.match(h.split(".")[-1]) and (h.startswith(".") or h.startswith("Prog.") or "." not in h): return {"Prog." + h.split(".")[-1]}
    c = resolve(h, ctx)
    if not c: return {h}
    if not G.pub(c)[len(P):].startswith("Forms.") or depth > 8: return {G.pub(c)}
    chain.append(G.pub(c)[len(P):])
    v = D[c]["val"]
    pf = field(v, "prog")
    return heads_of(pf if pf is not None else v, c, chain, depth + 1)
out = ["form\tcase_wrapper\theads\tchain"]
cnt = collections.Counter()
for s_, a in S:
    if len(a) < 12: continue
    form = s_.rsplit(".", 1)[0]; cs = a[6]
    wrap = head_of(cs) or "?"
    m = re.match(r"\s*[\w.]+\s+(\((?:[^()]|\([^()]*\))*\)|[\w.]+)", cs)
    spec = m.group(1).strip("()") if m else cs
    chain = []
    hs = heads_of(spec, form + ".x", chain)
    hs = {(f"local:{chain[-1]}" if chain else f"local:{G.pub(form)[len(P):]}")
          if (h in ("match", "if", "have", "?", "Case.prog", "mode.elim") or not ("." in h or h.startswith("Prog."))) else h
          for h in hs}
    for h in hs: cnt[h] += 1
    out.append(f"{G.pub(form)[len(P):]}\t{wrap}\t{','.join(sorted(hs))}\t{' > '.join(chain)}")
open("form_kit_heads.tsv", "w").write("\n".join(out) + "\n")
print(len(out) - 1, "forms;", len(cnt), "distinct heads", file=sys.stderr)
for h, c in cnt.most_common(40): print(c, h, file=sys.stderr)
