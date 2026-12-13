#!/usr/bin/env python3
"""S7c composition generator: for every decode clause of every segment, a lemma that it raises when
its guard passes (ArmEnds), and per segment the lemma that all its clauses do.

Usage: gen_arms.py SRC_ROOT OUT_ROOT
  SRC_ROOT holds IsaWitness/ModelIface/Decode/**, IsaWitness/Base/Interface/{Form,Classify}.lean and
  the raise-rows.tsv / real.txt of gen_raise.py, next to this script.
Writes OUT_ROOT/IsaWitness/ModelIface/Decode/Raise/Arms/<Family>/<Seg>.lean and OUT_ROOT/arms.tsv.
Clauses that need a hand proof (reserved-cube forms, non-plain actions, unmatched rows) are referred
to as `special_<see>` and listed in OUT_ROOT/special.tsv."""
import os, re, sys

SRC, OUT = sys.argv[1], sys.argv[2]
D = f"{SRC}/IsaWitness/ModelIface/Decode"
NS = "IsaWitness.ModelIface.Decode.Raise"

# --- tables -------------------------------------------------------------------------------------
NI = open(f"{D}/Interface/NonInventory.lean").read()
guards = {g: (None if v.strip() == "none" else re.findall(r"\.(FEAT_\w+)", v))
          for g, v in re.findall(r"def (guard\d+) : Option \(List Feature\) := (.*)", NI)}
ROOT = re.compile(r'⟨\(?((?:"\w+"\s*(?:\+\+\s*)?)+)\)?,\s*(0x[0-9A-Fa-f]+)#32,\s*(0x[0-9A-Fa-f]+)#32,'
                  r'\s*(-?\d+),\s*(none|some\s+-?\d+),\s*\[([^\]]*)\],\s*(guard\d+|none)⟩', re.S)
noninv = {}
for cname, body in re.findall(r"def (nonInventoryRoots\d+) : List NonInvRoot := \[(.*?)\n\]", NI, re.S):
    c = int(cname[len("nonInventoryRoots"):])
    for p, (nm, m, v, see, fl, res, g) in enumerate(ROOT.findall(body)):
        noninv[int(see)] = dict(name="".join(re.findall(r'"(\w+)"', nm)), mask=int(m, 16), value=int(v, 16),
                                chunk=c, pos=p, guard=g, feats=guards.get(g) if g != "none" else None,
                                reserved=res.strip())
NCHUNK = 1 + max(r["chunk"] for r in noninv.values())

FT = open(f"{SRC}/IsaWitness/Base/Interface/Form.lean").read()
CL = open(f"{SRC}/IsaWitness/Base/Interface/Classify.lean").read()
allforms = re.findall(r"\.«?([\w]+)»?", CL[CL.index("def allForms"):CL.index("def matchesForm")])
FCASE = re.compile(r'\| \.?«?([\w]+)»?\s*=>\s*⟨(.*?)⟩\n', re.S)
forms = {}
for ctor, row in FCASE.findall(FT[FT.index("def Form.rowOf"):FT.index("def Form.name")]):
    m = re.search(r',\s*(0x[0-9A-Fa-f]+)#32,\s*(0x[0-9A-Fa-f]+)#32,\s*(-?\d+),\s*(none|some\s+-?\d+),\s*\[([^\]]*)\],',
                  row, re.S)
    forms[int(m[3])] = dict(name="decode_" + ctor, ctor=ctor, mask=int(m[1], 16), value=int(m[2], 16),
                            reserved=m[5].strip(), idx=allforms.index(ctor) if ctor in allforms else None)
print("forms parsed", len(forms))

raise_mod = {}
HERE = os.path.dirname(os.path.abspath(__file__))
for l in open(os.path.join(HERE, "raise-rows.tsv")).read().splitlines()[1:]:
    mod, th, dec, see, g = l.split("\t")
    raise_mod[int(see)] = mod
REAL = set(open(os.path.join(HERE, "real.txt")).read().split())

# --- guard parsing and pattern ------------------------------------------------------------------
def parse_guard(t):
    t = t.strip()
    if t.startswith("(") and t.endswith(")") and balanced(t[1:-1]):
        return parse_guard(t[1:-1])
    m = re.fullmatch(r"\.slice (\d+) (\d+) (\d+)#(\d+)", t)
    if m:
        return ("slice", int(m[1]), int(m[2]), int(m[3]))
    for kw in ("both", "either"):
        if t.startswith(f".{kw} "):
            a, rest = take_group(t[len(kw) + 2:])
            b, rest = take_group(rest)
            return (kw, parse_guard(a), parse_guard(b))
    if t.startswith(".invert "):
        a, _ = take_group(t[len(".invert "):])
        return ("invert", parse_guard(a))
    raise ValueError(t)


def balanced(t):
    d = 0
    for ch in t:
        d += {"(": 1, ")": -1}.get(ch, 0)
        if d < 0:
            return False
    return d == 0


def take_group(t):
    """First parenthesized group (or bare token) of t and the rest."""
    t = t.strip()
    if not t.startswith("("):
        i = t.find(" ")
        return (t, "") if i < 0 else (t[:i], t[i:])
    d = 0
    for i, ch in enumerate(t):
        d += {"(": 1, ")": -1}.get(ch, 0)
        if d == 0:
            return t[1:i], t[i + 1:]
    raise ValueError(t)


def pos(g):
    k = g[0]
    if k == "slice":
        _, lo, w, tag = g
        return ((((1 << w) - 1) << lo) & 0xFFFFFFFF, (tag << lo) & 0xFFFFFFFF)
    if k == "both":
        a, b = pos(g[1]), pos(g[2])
        return (a[0] | b[0], a[1] | b[1])
    return (0, 0)


# --- segment sources ----------------------------------------------------------------------------
def list_items(src, header):
    """Top-level comma-separated items of the list literal after `header`."""
    i = src.index(header)
    i = src.index(":=", i) + 2
    i = src.index("[", i)
    d, items, cur = 0, [], ""
    for ch in src[i + 1:]:
        if ch in "([⟨":
            d += 1
        elif ch in ")]⟩":
            if d == 0:
                break
            d -= 1
        if ch == "," and d == 0:
            items.append(cur.strip()); cur = ""
        else:
            cur += ch
    if cur.strip():
        items.append(cur.strip())
    return items


SEGS = []  # (family, module path, namespace)
for fam, sub in (("Simd", "Interface/SimdSegments"), ("Ldst", "Interface/LdstSegments")):
    for f in sorted(os.listdir(f"{D}/{sub}")):
        SEGS.append((fam, f"{sub}/{f}", f[:-5]))
for g in ("Reserved", "DataProcImm", "BranchExcSys", "DataProcReg", "SVE", "SME"):
    for f in sorted(os.listdir(f"{D}/Groups/{g}")):
        SEGS.append((g, f"Groups/{g}/{f}", f[:-5]))


def wrap_text(text, indent, width=100):
    lead = len(text) - len(text.lstrip(" "))
    text = text.lstrip(" ").replace("decide +kernel", "decide\u00a0+kernel")
    words, lines, cur = text.split(" "), [], " " * lead
    for wd in words:
        cand = (cur + " " + wd) if cur.strip() else (cur + wd)
        if len(cand) > width and cur.strip():
            lines.append(cur); cur = " " * indent + wd
        else:
            cur = cand
    lines.append(cur)
    return "\n".join(lines).replace("\u00a0", " ")


def mempath(c, p):
    """Membership of nonInventoryRoots{c}[p] in ((c0 ++ c1) ++ ...) ++ cLast (left-nested)."""
    t = f"List.getElem_mem (l := nonInventoryRoots{c}) (n := {p}) (by decide)"
    if c > 0:
        t = f"List.mem_append.2 (Or.inr ({t}))"
    for _ in range(c + 1, NCHUNK):
        t = f"List.mem_append.2 (Or.inl ({t}))"
    return t


def offs(n):
    if n == 1:
        return ["off"]
    out = []
    for j in range(n):
        out.append("off" + ".2" * j + (".1" if j < n - 1 else ""))
    return out


specials, tsv = [], ["family\tsegment\tsee\tkind"]
os.makedirs(f"{OUT}/IsaWitness/ModelIface/Decode/Raise/Arms", exist_ok=True)
for fam, path, seg in SEGS:
    src = open(f"{D}/{path}").read()
    segns = re.search(r"^namespace (\S+)", src, re.M).group(1)
    segmod = "IsaWitness.ModelIface.Decode." + path[:-5].replace("/", ".")
    real_seg = re.search(r"def actions \{real", src) is not None
    routes = list_items(src, "def routes")
    actions = list_items(src, "def actions")
    assert len(routes) == len(actions), path
    arms, need = [], set()
    for rt, act in zip(routes, actions):
        m = re.fullmatch(r"⟨(.*), (-?\d+)⟩", rt, re.S)
        gtxt, see = " ".join(m[1].split()), int(m[2])
        act = " ".join(act.split())
        if act.startswith("(") and act.endswith(")") and balanced(act[1:-1]):
            act = act[1:-1].strip()
        g = parse_guard(gtxt)
        M, V = pos(g)
        name = f"arm_{see}"
        realb = "{real : Type} [SailReal real] "
        head = (wrap_text(f"theorem {name} {realb}(pc : Int) (w : BitVec 32) (s : State) (c : Ctx w s) :", 4)
                + "\n"
                + wrap_text(f"    ArmEnds w s ⟨⟨{gtxt}, {see}⟩, {act}⟩ := by", 6))
        pat = wrap_text(f"  have pat := pat_of ({gtxt}) 0x{M:08X}#32 0x{V:08X}#32 (by decide +kernel) "
                        f"(by decide +kernel) test", 4)
        call = re.match(r"(decode_\w+)((?: .*)?)$", act)
        kind = None
        if see in noninv:
            r = noninv[see]
            plain = call and call[1] == r["name"] and (M, V) == (r["mask"], r["value"]) and not r["reserved"]
            if r["feats"] is None and (M, V) == (r["mask"], r["value"]) and not r["reserved"]:
                kind = "noninv-none"
                body = [pat,
                        f"  have off := disabled_of_scope c.scope nonInventoryRoots{r['chunk']}[{r['pos']}]\n"
                        + wrap_text(f"    ({mempath(r['chunk'], r['pos'])}) pat rfl", 6),
                        f"  simp [NonInvRoot.enabled, show nonInventoryRoots{r['chunk']}[{r['pos']}].guard = none "
                        f"from rfl] at off"]
            elif not plain or see not in raise_mod:
                kind = "special"
            else:
                kind = "noninv"
                need.add(raise_mod[see])
                args = call[2].strip()
                rr = "(real := real) " if r["name"] in REAL else ""
                gl = r["guard"]
                body = [pat,
                        f"  have off := disabled_of_scope c.scope nonInventoryRoots{r['chunk']}[{r['pos']}]\n"
                        + wrap_text(f"    ({mempath(r['chunk'], r['pos'])}) pat rfl", 6),
                        wrap_text(f"  simp only [NonInvRoot.enabled, show nonInventoryRoots{r['chunk']}[{r['pos']}]"
                                  f".guard = {gl} from rfl, {gl}, List.any_cons, List.any_nil, Bool.or_false, "
                                  f"Bool.or_eq_false_iff] at off", 4),
                        wrap_text(f"  exact raise_{see} {rr}_ (c.ready.see {see}) "
                                  f"{' '.join(offs(len(r['feats'])))} {args}", 4)]
        elif see in forms:
            f = forms[see]
            plain = (M, V) == (f["mask"], f["value"]) and not f["reserved"] and f["idx"] is not None
            if not plain:
                kind = "special"
            else:
                kind = "form"
                body = [pat,
                        wrap_text(f"  exact (form_contra c.none IsaWitness.Std.Form.«{f['ctor']}» "
                                  f"(List.mem_of_getElem? (i := {f['idx']}) (by rfl)) pat rfl).elim", 4)]
        else:
            kind = "special"
        tsv.append(f"{fam}\t{seg}\t{see}\t{kind}")
        if kind == "special":
            specials.append((fam, seg, see, gtxt, act))
            arms.append((name, None, act))
            continue
        arms.append((name, head + "\n  intro test\n" + "\n".join(body) + "\n", act))
    # module text
    imports = [f"public import {NS}.Ctx", f"public import {segmod}"] + \
              [f"public import {NS}.{m}" for m in sorted(need)]
    if any(a[1] is None for a in arms):
        imports.append(f"public import {NS}.Special")
    out = ["module"] + imports + ["",
           f"/-! S7c: every clause of `{segns}`",
           "ends when its guard passes. Generated by tools/decode/raise/gen_arms.py. -/",
           "open Sail ArmFull ArmFull.Functions",
           "open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.ModelIface.Decode.SimdRouting",
           "open IsaWitness.ModelIface.Decode",
           "set_option linter.unusedVariables false",
           "set_option maxRecDepth 100000", "",
           f"namespace {NS}.Arms.{fam}.{seg}", "", open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "facts_vars.lean")).read()]
    for name, text, act in arms:
        if text:
            out.append(text)
    rr = "(real := real) " if real_seg else ""
    refs = []
    for name, text, act in arms:
        see = name[len("arm_"):]
        refs.append(f"{name} (real := real) pc w s c" if text else f"special_{see} (real := real) pc w s c")
    out.append("/-- Every clause of the segment ends when its guard passes. -/")
    out.append(f"public theorem good {{real : Type}} [SailReal real] (pc : Int) (w : BitVec 32) (s : State)\n"
               + wrap_text(f"    (c : Ctx w s) : ∀ a ∈ {segns}.entries {rr}pc w, ArmEnds w s a := by", 6))
    out.append(wrap_text(f"  unfold {segns}.entries {segns}.routes {segns}.actions", 4))
    out.append("  simp only [List.zipWith, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,\n"
               "    and_true, forall_const]")
    if len(refs) == 1:
        out.append(wrap_text(f"  exact ({refs[0]})", 4))
    else:
        out.append(wrap_text("  exact ⟨" + ", ".join(f"({x})" for x in refs) + "⟩", 4))
    out.append("")
    out.append(f"end {NS}.Arms.{fam}.{seg}")
    os.makedirs(f"{OUT}/IsaWitness/ModelIface/Decode/Raise/Arms/{fam}", exist_ok=True)
    open(f"{OUT}/IsaWitness/ModelIface/Decode/Raise/Arms/{fam}/{seg}.lean", "w").write("\n".join(out) + "\n")

open(f"{OUT}/arms.tsv", "w").write("\n".join(tsv) + "\n")
open(f"{OUT}/special.tsv", "w").write("family\tsegment\tsee\tguard\taction\n" +
                                      "\n".join("\t".join(map(str, s)) for s in specials) + "\n")
kinds = {}
for l in tsv[1:]:
    kinds[l.split("\t")[3]] = kinds.get(l.split("\t")[3], 0) + 1
print("segments", len(SEGS), "clauses", len(tsv) - 1, kinds)
