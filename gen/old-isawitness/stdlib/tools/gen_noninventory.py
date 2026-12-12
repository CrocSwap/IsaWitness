#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Generate IsaWitness/Std/Cycle/NonInventory.lean: the model's A64 decode roots outside the form inventory.

Every A64 decode clause of the pinned model whose root is not an inventory form (`Std.Inventory.Form`) gets an
entry. Pattern, retry floor and reserved cubes are computed exactly as `tools/gen_inventory.py` computes them for
forms: this script runs that generator in `--verify` mode and reuses its clause chains, cube sets and
`enclosing`/`find_point`/`simplify`. The feature guard of a root is the set of features its decode function
tests (`HaveX ()`, which the model defines as `IsFeatureImplemented FEAT_X`, or `IsFeatureImplemented FEAT_X`
directly) before its first `Error_Undefined` throw; `none` when the decode function throws no `Error_Undefined`
behind a feature test (the root is decoded on every chip).
"""
import os, re, runpy, sys, json, hashlib, argparse
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("root", nargs="?", default=".")
parser.add_argument("--verify", action="store_true")
parser.add_argument("--stats", action="store_true")
args = parser.parse_args()
root = os.path.abspath(args.root)
tools = os.path.join(root, "tools")
sys.path.insert(0, tools)
saved = sys.argv, os.getcwd()
sys.argv = ["gen_inventory.py", root, "--verify"]
os.chdir(tools)
G = runpy.run_path(os.path.join(tools, "gen_inventory.py"), run_name="gen_inventory_reuse")
sys.argv, _ = saved
os.chdir(saved[1])

clauses, site_of, defs, src = G["clauses"], G["site_of"], G["defs"], G["src"]
enclosing, find_point, simplify, cube_and, CS = G["enclosing"], G["find_point"], G["simplify"], G["cube_and"], G["CS"]
forms = set(G["names"])
ident, h32 = G["ident"], G["h32"]

decs = {}
for m in re.finditer(r"^def (decode_\w+) .*?:= do\n(.*?)(?=^\S|\Z)", src, re.S | re.M):
    decs[m.group(1)] = re.sub(r"\s+", " ", m.group(2))

have = {}
for m in re.finditer(r"^def (Have\w+) \(_ : Unit\) : SailM Bool := do\s*\(IsFeatureImplemented (FEAT_\w+)\)", src, re.M):
    have[m.group(1)] = m.group(2)

def guard_of(rootname):
    body = decs.get(rootname)
    if body is None:
        sys.exit("no decode function " + rootname)
    cut = body.find("Error_Undefined")
    if cut < 0:
        return None
    pre = body[:cut]
    feats = []
    for m in re.finditer(r"\((Have\w+) \(\)\)|IsFeatureImplemented (FEAT_\w+)", pre):
        if m.group(1):
            if m.group(1) not in have:
                sys.exit(f"{rootname}: {m.group(1)} is not a single-feature test")
            f = have[m.group(1)]
        else:
            f = m.group(2)
        if f not in feats:
            feats.append(f)
    return feats or None

order = []
for g in clauses:
    for i, (k, own, r) in enumerate(clauses[g]):
        if r and r not in forms:
            order.append((g, i, r))
pat, see, floor, reserved, guard = {}, {}, {}, {}, {}
for g, i, f in order:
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
    fl, found = None, False
    for s in [None] + sorted({j for j, _ in earlier}):
        act = outside + [c for j, cs in earlier if s is None or j > s for c in cs]
        if find_point(e, act) is not None:
            fl, found = s, True
            break
    if not found:
        fl = "never"
        act = []
    else:
        act = simplify(outside + [c for j, cs in earlier if fl is None or j > fl for c in cs])
    pat[f], see[f], floor[f], reserved[f], guard[f] = e, k, fl, act, guard_of(f)

never = [f for f in pat if floor[f] == "never"]
if args.stats:
    import collections
    print("roots", len(order), "never-decoded", len(never), "unguarded", sum(1 for f in pat if guard[f] is None))
    c = collections.Counter(tuple(guard[f]) if guard[f] else None for f in pat)
    for k, v in c.most_common(40):
        print(v, k)
    print("max reserved", max(len(v) for v in reserved.values()), "total reserved", sum(len(v) for v in reserved.values()))
    print("unguarded roots:")
    for f in pat:
        if guard[f] is None: print("  ", f)
    sys.exit(0)

# ---------------------------------------------------------------- emit Lean
def lean_guard(g):
    return "none" if g is None else "some [" + ", ".join("." + f for f in g) + "]"

def lean_floor(f):
    return "none" if f is None else f"some {f}"

entries = []
for g, i, f in order:
    m, v = pat[f]
    res = ", ".join(f"({h32(a)}, {h32(b)})" for a, b in reserved[f])
    entries.append(f'  ⟨"{f}", {h32(m)}, {h32(v)}, {see[f]}, {lean_floor(floor[f])}, [{res}], {lean_guard(guard[f])}⟩')

CHUNK = 100
chunks = [entries[i:i + CHUNK] for i in range(0, len(entries), CHUNK)]
o = []
o.append("""/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
-- GENERATED by tools/gen_noninventory.py from the model's A64 decoder and Std.Inventory. Do not edit.
module
public import IsaWitness.Std.Inventory
public import IsaWitness.Std.Features

@[expose] public section

/-! # The model's A64 decode roots outside the form inventory (generated)

Every A64 decode clause of the pinned model whose decode root is not a `Form`. Pattern (`mask`/`value`), clause
index, retry floor and reserved cubes are computed by the inventory method (`tools/gen_inventory.py`). `guard` is
the set of features the root's decode function tests before its first `Error_Undefined` throw (`none`: no such
test, so the root decodes on every chip). `OutsideInventoryEnabled r w` holds when `w` lies in such a root's
pattern outside its reserved cubes and one of the root's guard features is implemented in `r` (or it has none). -/

open Sail ArmFull
namespace IsaWitness.Std.Cycle
set_option maxRecDepth 8192

/-- One decode root of the model outside the inventory. -/
structure NonInvRoot where
  name : String
  mask : BitVec 32
  value : BitVec 32
  seeIndex : Int
  seeFloor : Option Int
  reserved : List (BitVec 32 × BitVec 32)
  guard : Option (List Feature)
""")
for n, ch in enumerate(chunks):
    o.append(f"/-- Non-inventory decode roots, chunk {n}. -/\ndef nonInventoryRoots{n} : List NonInvRoot := [\n" + ",\n".join(ch) + "\n]")
o.append(f"/-- The {len(entries)} A64 decode roots of the model outside the inventory, in decoder order. -/\n"
         "def nonInventoryRoots : List NonInvRoot :=\n  " + " ++\n  ".join(f"nonInventoryRoots{n}" for n in range(len(chunks))))
o.append("""/-- `w` lies in the root's pattern and outside its reserved cubes. -/
def NonInvRoot.matches (x : NonInvRoot) (w : BitVec 32) : Bool :=
  (w &&& x.mask == x.value) && x.reserved.all fun c => w &&& c.1 != c.2

/-- The root's decode guard can pass in `r`: it has no feature test, or one of its features is implemented. -/
def NonInvRoot.enabled (x : NonInvRoot) (r : Regs) : Bool :=
  match x.guard with
  | none => true
  | some fs => fs.any fun f => featureAt r f

/-- `w` is a word of a non-inventory decode root whose decode guard can pass in `r`. -/
def OutsideInventoryEnabled (r : Regs) (w : BitVec 32) : Bool :=
  nonInventoryRoots.any fun x => x.matches w && x.enabled r

end IsaWitness.Std.Cycle
""")
generated = G["lean_module_source"]("\n\n".join(o)) if False else "\n\n".join(o)
out = os.path.join(root, "IsaWitness", "Std", "Cycle", "NonInventory.lean")
manifest = os.path.join(root, "IsaWitness", "Std", "Cycle", "NonInventory.sha256")
def sha(b): return hashlib.sha256(b).hexdigest()
model_files = sorted(Path(root, ".model", "ArmFull").rglob("*.lean"))
model_sha = hashlib.sha256(b"".join(p.read_bytes() for p in model_files)).hexdigest()
inv_sha = sha(Path(root, "IsaWitness", "Std", "Inventory.lean").read_bytes())
man = (f"# GENERATED by tools/gen_noninventory.py. Do not edit.\n"
       f"{sha(generated.encode())}  IsaWitness/Std/Cycle/NonInventory.lean\n"
       f"{sha(Path(__file__).read_bytes())}  tools/gen_noninventory.py\n"
       f"{sha(Path(tools, 'gen_inventory.py').read_bytes())}  tools/gen_inventory.py\n"
       f"{inv_sha}  IsaWitness/Std/Inventory.lean\n"
       f"{model_sha}  .model/ArmFull (concatenated, sorted paths)\n"
       f"# roots={len(entries)} unguarded={sum(1 for f in pat if guard[f] is None)}\n"
       "# Unguarded roots (decode on every chip): pending inventory addition (Doug 2026-12-09).\n"
       + "".join(f"#   pending inventory addition: {f}\n" for f in pat if guard[f] is None))
if args.verify:
    if Path(out).read_text() != generated or Path(manifest).read_text() != man:
        sys.exit("generated non-inventory table differs from the pinned decoder")
    print("verified")
else:
    Path(out).write_text(generated)
    Path(manifest).write_text(man)
    print(f"roots={len(entries)} chunks={len(chunks)} unguarded={sum(1 for f in pat if guard[f] is None)}")
