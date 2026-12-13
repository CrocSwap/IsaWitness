#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Generate IsaWitness/Std/Base/Inventory/Defs.lean from the pinned model.

Fresh-tree port (D266) of the archived stdlib/tools/gen_inventory.py: the model sources are model/ArmFull, the
inventory and its approved additions are tools/instruction-inventory.json and tools/inventory-additions.tsv, and
`Form.witness_ok` lives in IsaWitness/Std/Base/Inventory.lean (not generated). The generated header comment is
kept byte-identical to the pinned output.

Inputs (all inside the package): .model/instruction-inventory.json (which decode roots are forms) and the model
sources .model/ArmFull (everything else). The model's A64 decoder is read directly:
  - the top-level dispatch `__DecodeA64` (an if-chain over opcode bit fields selecting a group function; a
    group's words are those matching its test and no earlier test);
  - every group function and its `__segN` continuations, flattened in call order into one clause chain.
    A clause is `if GUARD && SEE < k then { writeReg SEE k; ...; decode_X ... }`; GUARD is a Boolean combination
    of opcode bit-field comparisons (`==`, `!=`, `&&`, `||`, `!`).
All clauses count, not only inventory forms, and every guard is used in full (no guard is dropped).

Guards are evaluated to sets of cubes (mask, value). For a form with clause index k in group G:
  - mask / value: the smallest cube containing the words the form's own clause accepts (G and its guard);
  - seeIndex: k;
  - seeFloor: the least SEE value s (an earlier clause index, or none for no bound) at which some word decodes
    to the form: it matches the form's clause and no earlier clause of the chain still active at s
    (index > s);
  - reserved: cubes inside the pattern that the form never decodes at SEE in [floor, k): the part of the
    pattern outside the form's own clause, and the active earlier clauses (index > floor);
  - witness: a word of the pattern outside every reserved cube (checked in Lean by `Form.witness_ok`).
And the closed list of the model's draw generators `undefined_T (l : ChoiceLabel) (_ : Unit) : SailM T`.
"""
import json, re, glob, os, sys

import argparse
from pathlib import Path

from module_header import module_source as lean_module_source

from ledger import inventory_additions  # tools/ledger.py (archived stdlib/scripts/ledger.py)

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("root", nargs="?", default=".")
parser.add_argument("--decoder-index", action="store_true", help="emit the ordered decoder clauses as JSON")
parser.add_argument("--verify", action="store_true", help="compare generated source without writing")
args = parser.parse_args()
root = args.root
model = os.path.join(root, "model")
forms = json.load(open(os.path.join(root, "tools", "instruction-inventory.json")))["forms"]
src = "".join(open(f).read() for f in sorted(glob.glob(os.path.join(model, "ArmFull", "**", "*.lean"), recursive=True)))
FULL = 0xFFFFFFFF

# ---------------------------------------------------------------- cube sets
def cube_and(a, b):
    (ma, va), (mb, vb) = a, b
    if (va ^ vb) & ma & mb:
        return None
    return (ma | mb, va | vb)

def subsumed(a, b):  # every word of a is in b
    (ma, va), (mb, vb) = a, b
    return (ma & mb) == mb and (va & mb) == vb

def simplify(cs):
    cs = list(dict.fromkeys(cs))
    out = []
    for i, c in enumerate(cs):
        if any(j != i and subsumed(c, d) and (not subsumed(d, c) or j < i) for j, d in enumerate(cs)):
            continue
        out.append(c)
    return out

class CS:
    def __init__(self, cubes):
        self.c = simplify(cubes)
    def __and__(self, o):
        return CS([r for a in self.c for b in o.c if (r := cube_and(a, b)) is not None])
    def __or__(self, o):
        return CS(self.c + o.c)
    def __invert__(self):
        acc = CS([(0, 0)])
        for (m, v) in self.c:
            pieces, fixed = [], 0
            for b in range(32):
                if m >> b & 1:
                    bit = 1 << b
                    pieces.append((fixed | bit, (v & fixed) | (~v & bit)))
                    fixed |= bit
            acc = acc & CS(pieces)
        return acc

def cs_field(hi, lo, op, lit):
    m = ((1 << (hi - lo + 1)) - 1) << lo
    c = CS([(m, (lit << lo) & m)])
    return c if op == "==" else ~c

def lit_val(t):
    return int(t[2:], 2) if t.startswith("0b") else int(t, 16) if t.startswith("0x") else int(t)

VAR = r"(?:__opcode|v__0|opcode|x_1)"
ATOM = re.compile(r"\(\(Sail\.BitVec\.castWidth \(m := (\d+)\) \(Sail\.BitVec\.extractLsb " + VAR +
                  r" (\d+) (\d+)\)\) (==|!=) \((0x[0-9A-Fa-f]+|0b[01]+|\d+)#(\d+) : \(BitVec \d+\)\)\)")
WHOLE = re.compile(r"\(" + VAR + r" (==|!=) (?:\((0x[0-9A-Fa-f]+|0b[01]+|\d+)#32 : \(BitVec 32\)\)|(0x[0-9A-Fa-f]+|0b[01]+|\d+)#32)\)")

LETSLICE = re.compile(r"\(let (b__\d+) := \(BitVec\.slice __opcode (\d+) (\d+)\) ")
IFTF = re.compile(r"\(if (.*?) then true else false : Bool\)")

def normalise(text):
    while (m := LETSLICE.search(text)):
        v, lo = m.group(1), int(m.group(2))
        text = text[:m.start()] + "(" + text[m.end():]
        text = re.sub(r"extractLsb " + v + r" (\d+) (\d+)",
                      lambda a: f"extractLsb __opcode {int(a.group(1)) + lo} {int(a.group(2)) + lo}", text)
    return IFTF.sub(lambda m: "(" + m.group(1) + ")", text)

def eval_guard(text):
    text = normalise(text)
    atoms = []
    def at(m):
        w, hi, lo, op, lit, lw = m.groups()
        assert int(w) == int(hi) - int(lo) + 1 == int(lw), m.group(0)
        atoms.append(cs_field(int(hi), int(lo), op, lit_val(lit)))
        return f" A[{len(atoms) - 1}] "
    def wh(m):
        op, lit, lit2 = m.groups()
        lit = lit or lit2
        atoms.append(cs_field(31, 0, op, lit_val(lit)))
        return f" A[{len(atoms) - 1}] "
    t = ATOM.sub(at, text)
    t = WHOLE.sub(wh, t)
    t = t.replace(": Bool", "").replace("&&", "&").replace("||", "|")
    t = re.sub(r"!\s*(?=[(A])", "~", t)
    if re.sub(r"A\[\d+\]|[()&|~\s]", "", t):
        sys.exit("unparsed guard: " + text[:300])
    return eval(t, {"A": atoms})

# ---------------------------------------------------------------- decoder
defs = {}
for m in re.finditer(r"^(?:noncomputable )?def (__DecodeA64\w*) \((?:pc|x_0) : Int\) \((?:__opcode|opcode|x_1) : \(BitVec 32\)\) : "
                     r"SailM (?:Unit|Bool) := do\n(.*?)(?=^\S|\Z)", src, re.S | re.M):
    defs[m.group(1)] = re.sub(r"\s+", " ", m.group(2))
SITE = re.compile(r"let (w__\d+) ← \(\( do if (.*?) then \(do (?:if (.*?) then \(do )?let (w__\d+) ← \(\( do readReg SEE \) "
                  r": SailM Int \) \(pure \(\(\(\4 <b (-?\d+)\) : Bool\)\)\)\)(?: else \(pure false\)\))? else \(pure false\) \) "
                  r": SailM Bool \) if \(\1 : Bool\) then \(do writeReg SEE \5 ")
SEG = re.compile(r"\((__DecodeA64_\w+__seg\d+) pc __opcode\)")
ROOT = re.compile(r"\((decode_\w+) ")

def chain(name):
    """The clauses of a group function in chain order, with segment calls expanded."""
    body = defs[name]
    items = [(m.start(), "site", m) for m in SITE.finditer(body)] + [(m.start(), "seg", m) for m in SEG.finditer(body)]
    out = []
    for pos, kind, m in sorted(items, key=lambda x: x[0]):
        if kind == "seg":
            out += chain(m.group(1))
        else:
            k = int(m.group(5))
            r = ROOT.search(body, m.end())
            nxt = body.find("writeReg SEE", m.end())
            rt = r.group(1) if r and (nxt < 0 or r.start() < nxt) else None
            out.append((k, m.group(2) if m.group(3) is None else f"(({m.group(2)}) && ({m.group(3)}))", rt))
    return out

top = defs["__DecodeA64"]
gcalls = [(m.start(), m.group(1)) for m in re.finditer(r"\((__DecodeA64_\w+) pc opcode\)", top)]
gtests = [(m.group(1), m.group(2)) for m in re.finditer(r"if (.*?) then \(do \((__DecodeA64_\w+) pc opcode\)\)", top)]
assert len(gtests) == len(gcalls) - 1, (len(gtests), len(gcalls))
group_cs, seen_cs = {}, CS([])
for test, g in gtests:
    t = eval_guard(test)
    group_cs[g] = t & ~seen_cs
    seen_cs = seen_cs | t
group_cs[gcalls[-1][1]] = ~seen_cs

clauses = {}  # group -> [(k, guard CS, root)]
site_of = {}
nsites = 0
for g in group_cs:
    if g not in defs:
        continue
    cl = chain(g)
    ks = [k for k, _, _ in cl]
    assert ks == sorted(ks) and len(set(ks)) == len(ks), "clause indices not increasing along " + g
    clauses[g] = [(k, eval_guard(t) & group_cs[g], r) for k, t, r in cl]
    for i, (k, _, r) in enumerate(cl):
        nsites += 1
        if r:
            assert r not in site_of, "root at two sites: " + r
            site_of[r] = (g, i)

base_names = [form["decode_root"] for form in forms]
additions_path = Path(root) / "tools" / "inventory-additions.tsv"
additions = inventory_additions(additions_path if additions_path.exists() else None, base_names)
if additions:
    expected = sorted(r for _, _, r in clauses["__DecodeA64_DataProcFPSIMD"]
                      if "_aarch64_instrs_float_" in r and r not in base_names)
    cntd = "decode_CNTD_R_S__"
    if [root for root in additions if root != cntd] != expected:
        sys.exit("scalar FP additions differ from the pinned decoder family")
    if cntd in additions and (cntd not in site_of or site_of[cntd][0] != "__DecodeA64_SVE"):
        sys.exit("CNTD addition is absent from the pinned SVE decoder")

if args.decoder_index:
    print(json.dumps({
        "forms": base_names + additions,
        "groups": [
            {"name": name, "clauses": [(index, root, guard.c) for index, guard, root in sites]}
            for name, sites in clauses.items()
        ],
    }, separators=(",", ":")))
    sys.exit(0)


def enclosing(cs):
    m, v = cs.c[0]
    for (m2, v2) in cs.c[1:]:
        m = m & m2 & ~(v ^ v2)
        v &= m
    return (m, v)

def find_point(e, cubes):
    """A word of cube e in none of `cubes`, or None."""
    cubes = [c for c in cubes if cube_and(e, c) is not None]
    if not cubes:
        return e[1]
    for c in cubes:
        if subsumed(e, c):
            return None
    free = ~e[0] & FULL
    for c in cubes:
        b = c[0] & free
        if b:
            bit = b & -b
            break
    for val in (0, bit):
        p = find_point((e[0] | bit, e[1] | val), cubes)
        if p is not None:
            return p
    return None

def ident(s):
    return "«" + s + "»"

names = base_names + additions
cname = {r: ident(r[len("decode_"):] if r.startswith("decode_") else r) for r in names}
pat, see, floor, reserved, witness = {}, {}, {}, {}, {}
inv_pat = {e["decode_root"]: (int(e["encoding"]["mask"], 16), int(e["encoding"]["value"], 16)) for e in forms}
for f in names:
    if f not in site_of:
        sys.exit("no decode clause for " + f)
    g, i = site_of[f]
    k, own, _ = clauses[g][i]
    if not own.c:
        sys.exit("empty clause for " + f)
    e = enclosing(own)
    outside = [c for c in (CS([e]) & ~own).c]
    earlier = []
    for (j, cj, _) in clauses[g][:i]:
        cs = [r for c in cj.c if (r := cube_and(e, c)) is not None]
        if cs:
            earlier.append((j, cs))
    fl = None
    for s in [None] + sorted({j for j, _ in earlier}):
        act = outside + [c for j, cs in earlier if s is None or j > s for c in cs]
        w = find_point(e, act)
        if w is not None:
            fl = s
            break
    else:
        sys.exit("form never decodes: " + f)
    act = simplify(outside + [c for j, cs in earlier if fl is None or j > fl for c in cs])
    w = find_point(e, act)
    pat[f], see[f], floor[f], reserved[f], witness[f] = e, k, fl, act, w

SAIL_TYPES = {"Access_variety", "Access_strength", "Explicit_access_kind"}
def qual(t):
    if t.startswith("(BitVec"):
        return t
    return ("_root_.Sail.ConcurrencyInterfaceV1." if t in SAIL_TYPES else "_root_.ArmFull.") + t

gens = []
for m in re.finditer(r"^(?:noncomputable )?def undefined_(\w+) \(ℓ : ChoiceLabel\) \(_ : Unit\) : SailM (.+?) :=", src, re.M):
    gens.append((m.group(1), m.group(2)))

def h32(x):
    return f"0x{x:08X}#32"

o = []
o.append("""/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
-- GENERATED by tools/gen_inventory.py from the model's A64 decoder and .model/instruction-inventory.json. Do not edit.
import ArmFull

/-! # The form inventory and the model's draw generators (generated)

`Form` enumerates the inventory's A64 decode roots. Each form's encoding pattern, decode clause index, retry
floor, reserved cubes and a witness word are computed from the model's decoder clauses (all clauses of the
form's group and every guard) and are definitional here, so no form specification chooses them. `ModelGen`
enumerates the model's draw generators `undefined_T`; `ModelGen.run` is the generator itself. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std
set_option maxRecDepth 8192
""")
o.append("/-- The model's draw generators `undefined_T : ChoiceLabel → Unit → SailM T`. -/")
o.append("inductive ModelGen where\n" + "\n".join(f"  | {ident(n)}" for n, _ in gens))
o.append("/-- The value type of a generator. -/\ndef ModelGen.ty : ModelGen → Type\n" + "\n".join(f"  | .{ident(n)} => {qual(t)}" for n, t in gens))
o.append("/-- The generator: the model's own `undefined_T`. -/\nnoncomputable def ModelGen.run : (g : ModelGen) → ChoiceLabel → SailM g.ty\n" + "\n".join(f"  | .{ident(n)}, l => undefined_{n} l ()" for n, _ in gens))
o.append(f"/-- The A64 forms of the inventory ({len(names)} decode roots). -/")
o.append("inductive Form where\n" + "\n".join(f"  | {cname[r]}" for r in names))
o.append("/-- The model decode function of the form. -/\ndef Form.name : Form → String\n" + "\n".join(f"  | .{cname[r]} => \"{r}\"" for r in names))
o.append("/-- The pattern: the smallest cube containing the words the form's decode clause accepts. -/\ndef Form.mask : Form → BitVec 32\n" + "\n".join(f"  | .{cname[r]} => {h32(pat[r][0])}" for r in names))
o.append("def Form.value : Form → BitVec 32\n" + "\n".join(f"  | .{cname[r]} => {h32(pat[r][1])}" for r in names))
o.append("/-- The decode clause index: the model decodes the form when SEE is below it. -/\ndef Form.seeIndex : Form → Int\n" + "\n".join(f"  | .{cname[r]} => {see[r]}" for r in names))
o.append("/-- The least SEE value at which some word decodes to the form, when earlier clauses of its chain must be\nskipped by the SEE retry for that (`none`: no bound). -/\ndef Form.seeFloor : Form → Option Int\n" + "\n".join(f"  | .{cname[r]} => {'none' if floor[r] is None else f'some {floor[r]}'}" for r in names))
o.append("/-- Cubes `(mask, value)` inside the pattern whose words do not decode to the form at SEE in `[floor, seeIndex)`:\nthe pattern words outside the form's own clause guard, and the earlier clauses (any decode root) still active. -/\ndef Form.reserved : Form → List (BitVec 32 × BitVec 32)\n" + "\n".join(f"  | .{cname[r]} => [{', '.join(f'({h32(m)}, {h32(v)})' for m, v in reserved[r])}]" for r in names))
o.append("/-- A word of the pattern outside every reserved cube. -/\ndef Form.witness : Form → BitVec 32\n" + "\n".join(f"  | .{cname[r]} => {h32(witness[r])}" for r in names))
o.append("""/-- The witness check, as a Boolean. -/
def Form.witnessOk (f : Form) : Bool :=
  (f.witness &&& f.mask == f.value) && f.reserved.all fun c => f.witness &&& c.1 != c.2""")
o.append("end IsaWitness.Std\n")
out = os.path.join(root, "IsaWitness", "Std", "Base", "Inventory", "Defs.lean")
generated = "\n\n".join(o)
generated = lean_module_source(generated)
if args.verify:
    if Path(out).read_text() != generated:
        sys.exit("generated inventory source differs from the pinned decoder and approved additions")
else:
    Path(out).write_text(generated)
diff = [r for r in base_names if pat[r] != inv_pat[r]]
if diff:
    sys.exit("base form patterns differ from the pinned inventory: " + ", ".join(diff))
print(f"forms={len(names)} gens={len(gens)} clauses={nsites} floors={sum(1 for v in floor.values() if v is not None)} "
      f"reserved={sum(len(v) for v in reserved.values())} maxreserved={max(len(v) for v in reserved.values())} "
      f"pattern_diffs={len(diff)}")
for r in diff:
    print(f"  pattern {r}: inventory {inv_pat[r][0]:08X}/{inv_pat[r][1]:08X} -> model {pat[r][0]:08X}/{pat[r][1]:08X}")
