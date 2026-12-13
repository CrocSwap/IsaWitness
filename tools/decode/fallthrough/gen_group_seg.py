#!/usr/bin/env python3
"""Scratch probe (D776): one route module (routes + actions + entries + exactSegment) for any decoder group
segment, in the SIMD pattern. Usage (from tools/decode): gen_group_seg.py GROUP INDEX|-  OUTROOT"""
import re, sys
from pathlib import Path
sys.path.insert(0, ".")
import gen_simd_routes as simd
import gen_ldst_routes as ldst
from gen_all_routes import guard, model_defs, TOP

START = re.compile(simd.START_ARM)


def balanced(body, start):
    """The text from `start` up to the `)` closing the `(do writeReg SEE k ...` block opened before it."""
    depth = 1
    for i in range(start, len(body)):
        depth += {"(": 1, ")": -1}.get(body[i], 0)
        if depth == 0:
            return body[start:i]
    raise AssertionError("unbalanced arm")


def action_source(source):
    """ldst.action_source without its `decode_` shape check: the unsegmented groups' arms test
    CONSTRAINED UNPREDICTABLE conditions before the decode call."""
    fields = []
    while match := simd.FIELD.match(source):
        fields.append((match.group(1), match.group(2)))
        source = source[match.end():]
    assert source.count("(") == source.count(")"), source
    for name, expression in reversed(fields):
        source = re.sub(r"(?<![A-Za-z0-9_.'])" + re.escape(name) + r"(?![A-Za-z0-9_'])",
                        lambda _: expression, source)
    source = re.sub(r"\(\(Error_", "((.Error_", source)
    source = re.sub(r"\(BitVec\.slice __opcode (\d+) (\d+)\)", r"(fld w \1 \2)", source)
    source = re.sub(r"(?<![A-Za-z0-9_])__opcode(?![A-Za-z0-9_])", "w", source)
    return "      " + source


def arms(path, name, terminal):
    body = ldst.flatten_nested(simd.segment_body(path, name))
    out = []
    for m in START.finditer(body):
        inner = balanced(body, m.end()).strip()
        if not terminal:
            assert inner.endswith("(pure false)"), (name, inner[-80:])
            inner = inner[: -len("(pure false)")].strip()
        out.append((int(m.group(4)), guard(m.group(2)), action_source(inner)))
    registers = [int(k) for k in re.findall(r"writeReg SEE (-?\d+)", body)]
    assert registers == [see for see, _, _ in out], name
    return body, out

def main():
    g, k, out = sys.argv[1], sys.argv[2], Path(sys.argv[3])
    defs = model_defs()
    segs = sorted(int(n.rsplit("__seg", 1)[1]) for n in defs if n.startswith(f"__DecodeA64_{g}__seg"))
    if k == "-":
        name, terminal, ns = f"__DecodeA64_{g}", True, "Whole"
    else:
        name, terminal, ns = f"__DecodeA64_{g}__seg{k}", int(k) == segs[-1], f"S{int(k):02}"
    path = defs[name]
    header = " ".join(path.read_text().split()).split(f"def {name} ", 1)[1][:80]
    # The model takes `real` only when the body uses it (section variable); argv[4] = "noreal" drops the
    # model's (real := real) argument. actions/entries always carry the instance (unused is harmless).
    noreal = len(sys.argv) > 4 and sys.argv[4] == "noreal"
    real = "" if noreal else "{real : Type} [Sail.SailReal real] "
    realarg = "" if noreal else " (real := real)"
    modelarg = realarg
    body, rows = arms(path, name, terminal)
    mode = "runTerminal" if terminal else "runSegment"
    fallback = ", terminalFallback" if terminal else ""
    cases = ",\n".join(f"    ⟨{gd}, {see}⟩" for see, gd, _ in rows)
    actions = ",\n".join(f"    {a.strip()}" for _, _, a in rows)
    src = f"""/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.SimdRouting

@[expose] public section

/-! Scratch probe: {g} segment {k} as a route table (D776). -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode.SimdRouting
set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.Groups.{g}.{ns}

def routes : List Route :=
  [
{cases}
  ]

noncomputable def actions {real}(pc : Int) (w : BitVec 32) : List (SailM Unit) :=
  [
{actions}
  ]

noncomputable def entries {real}(pc : Int) (word : BitVec 32) : List Arm :=
  routes.zipWith (fun r a => ⟨r, a⟩) (actions{realarg} pc word)

theorem entries_routes {real}(pc : Int) (word : BitVec 32) :
    (entries{realarg} pc word).map Arm.route = routes := by
  rfl

theorem exactSegment {real}(pc : Int) (word : BitVec 32) :
    {name}{modelarg} pc word = {mode} word (entries{realarg} pc word) := by
  unfold {name} entries routes actions
  simp (config := {{decide := true}}) only [List.zipWith, {mode}{fallback}, fld, Guard.test,
    Sail.BitVec.extractLsb, BitVec.extractLsb, Sail.BitVec.castWidth_eq, Nat.reduceSub, Nat.reduceAdd,
    singletonSlice, BitVec.extractLsb'_eq_self, Bool.and_assoc, Bool.or_assoc] <;> rfl

end IsaWitness.ModelIface.Decode.Groups.{g}.{ns}
"""
    dest = out / f"IsaWitness/ModelIface/Decode/Groups/{g}/{ns}.lean"
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_text(src)
    print(dest, len(rows), "rows", "model-real" if modelarg else "model-noreal", mode)

main()
