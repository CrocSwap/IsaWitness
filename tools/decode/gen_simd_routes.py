#!/usr/bin/env python3
# Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.

"""Extract and prove the frozen SIMD decoder segments as ordered route tables."""
from argparse import ArgumentParser
import re

from decode_paths import HEADER, STD
from simd_segments import segment_paths

from module_header import module_source as lean_module_source


START_ARM = (
    r"let (w__\d+) ← \(\( do if (.*?) then \(do let (w__\d+) ← \(\( do readReg SEE \) : SailM Int \) "
    r"\(pure \(\(\(\3 <b (\d+)\) : Bool\)\)\)\) else \(pure false\) \) : SailM Bool \) "
    r"if \(\1 : Bool\) then \(do writeReg SEE \4 "
)
ARM = re.compile(START_ARM + r"(.*?) \(pure false\)\) else")
SLICE = re.compile(
    r"\(\(Sail\.BitVec\.castWidth \(m := (\d+)\) \(Sail\.BitVec\.extractLsb __opcode (\d+) (\d+)\)\) "
    r"== \((0[xX][\da-fA-F]+|0b[01]+|\d+)#(\d+) : \(BitVec \d+\)\)\)"
)
BIT = re.compile(
    r"\(\(BitVec\.setWidth 1 \(BitVec\.join1 \[\(BitVec\.access __opcode (\d+)\)\]\)\) "
    r"== \(([01])#1 : \(BitVec 1\)\)\)"
)
FIELD = re.compile(r"let (\w+) := (\(BitVec\.slice __opcode \d+ \d+\)) ")


def guard_ast(source):
    literals = []

    def atom(low, width, value):
        expression = f".slice {low} {width} {value}#{width}"
        index = len(literals)
        literals.append(expression)
        return f"@{index}"

    def slice_atom(match):
        width, hi, lo = map(int, match.groups()[:3])
        assert hi - lo + 1 == width == int(match.group(5))
        return atom(lo, width, int(match.group(4), 0))

    def bit_atom(match):
        return atom(int(match.group(1)), 1, int(match.group(2)))

    reduced = BIT.sub(bit_atom, SLICE.sub(slice_atom, source))
    reduced = re.sub(r": Bool|\s", "", reduced)
    tokens = re.findall(r"@\d+|&&|\|\||[!()]", reduced)
    assert "".join(tokens) == reduced, (source, reduced)
    cursor = 0

    def parse_atom():
        nonlocal cursor
        token = tokens[cursor]
        cursor += 1
        if token == "!":
            return f".invert ({parse_atom()})"
        if token == "(":
            expression = parse_until(0)
            assert tokens[cursor] == ")"
            cursor += 1
            return expression
        assert token.startswith("@")
        return literals[int(token[1:])]

    def parse_until(minimum):
        nonlocal cursor
        precedence = {"||": (1, "either"), "&&": (2, "both")}
        lhs = parse_atom()
        while cursor < len(tokens) and tokens[cursor] in precedence:
            level, constructor = precedence[tokens[cursor]]
            if level < minimum:
                break
            cursor += 1
            rhs = parse_until(level + 1)
            lhs = f".{constructor} ({lhs}) ({rhs})"
        return lhs

    expression = parse_until(0)
    assert cursor == len(tokens)
    return expression


def action_source(source):
    """The decoder call with the field lets inlined (zeta: definitionally the model text; the exactness
    proof still closes by rfl), so the foundational route data stays small (C3)."""
    fields = []
    while match := FIELD.match(source):
        fields.append((match.group(1), match.group(2)))
        source = source[match.end():]
    assert "decode_" in source and source.count("(") == source.count(")"), source
    for name, expression in reversed(fields):
        source = re.sub(r"(?<![A-Za-z0-9_.'])" + re.escape(name) + r"(?![A-Za-z0-9_'])",
                        lambda _: expression, source)
    source = re.sub(r"\(\(Error_", "((.Error_", source)
    source = re.sub(r"\(BitVec\.slice __opcode (\d+) (\d+)\)", r"(fld w \1 \2)", source)
    source = re.sub(r"(?<![A-Za-z0-9_])__opcode(?![A-Za-z0-9_])", "w", source)
    return "      " + source


def segment_body(path, name):
    flat = " ".join(path.read_text().split())
    body = flat.split(f"def {name} ", 1)[1].split(" def ", 1)[0]
    return body.removesuffix(" noncomputable")  # the rewrite model marks decoder defs noncomputable (D604)


def arms(path, name, *, terminal=False):
    body = segment_body(path, name)
    pattern = re.compile(START_ARM + r"(.*?)\) else") if terminal else ARM
    matched = list(pattern.finditer(body))
    registers = [int(k) for k in re.findall(r"writeReg SEE (\d+)", body)]
    assert registers == [int(row.group(4)) for row in matched], name
    assert len(set(registers)) == len(registers), name
    return [(int(row.group(4)), guard_ast(row.group(2)), action_source(row.group(5))) for row in matched]


def module_source(index, path, name):
    rows = arms(path, name, terminal=index == 15)
    cases = ",\n".join(f"    ⟨{guard}, {see}⟩" for see, guard, _ in rows)
    actions = ",\n".join(f"    {action.strip()}" for _, _, action in rows)
    namespace = f"S{index:02}"
    real = " (real := real)" if index not in {10, 11, 12, 13, 15} else ""
    mode = "runTerminal" if index == 15 else "runSegment"
    fallback = ", terminalFallback" if index == 15 else ""
    return f"""{HEADER}
import IsaWitness.ModelIface.Decode.SimdRouting

/-! Frozen SIMD segment {index}. Generated by `tools/gen_simd_routes.py`. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode.SimdRouting
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.SimdSegments.{namespace}

def routes : List Route :=
  [
{cases}
  ]

noncomputable def actions {{real : Type}} [Sail.SailReal real] (pc : Int) (w : BitVec 32) :
    List (SailM Unit) :=
  [
{actions}
  ]

noncomputable def entries {{real : Type}} [Sail.SailReal real] (pc : Int) (word : BitVec 32) : List Arm :=
  routes.zipWith (fun r a => ⟨r, a⟩) (actions (real := real) pc word)

theorem entries_routes {{real : Type}} [Sail.SailReal real] (pc : Int) (word : BitVec 32) :
    (entries (real := real) pc word).map Arm.route = routes := by
  rfl

theorem exactSegment {{real : Type}} [Sail.SailReal real] (pc : Int) (word : BitVec 32) :
    {name}{real} pc word = {mode} word (entries (real := real) pc word) := by
  unfold {name} entries routes actions
  simp (config := {{decide := true}}) only [List.zipWith, {mode}{fallback}, fld, Guard.test, Sail.BitVec.extractLsb, BitVec.extractLsb,
    Sail.BitVec.castWidth_eq, Nat.reduceSub, Nat.reduceAdd, singletonSlice, Bool.and_assoc,
    Bool.or_assoc] <;> rfl

end IsaWitness.ModelIface.Decode.SimdSegments.{namespace}
"""




def catalog_source():
    aliases = tuple(f"S{i:02}" for i in range(16))
    imports = "\n".join(f"import IsaWitness.ModelIface.Decode.SimdSegments.{name}" for name in aliases)
    route_list = ",\n   ".join(f"{name}.routes" for name in aliases)
    entry_list = ",\n   ".join(f"{name}.entries (real := real) pc word" for name in aliases)
    proofs = ", ".join(f"{name}.exactSegment" for name in aliases[:-1])
    return f"""{HEADER}
{imports}

/-! Ordered archive of the reusable SIMD segments. Generated by `tools/gen_simd_routes.py`. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode.SimdRouting
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

namespace IsaWitness.ModelIface.Decode.SimdSegments

def catalog : List (List Route) :=
  [{route_list}]

noncomputable def blocks {{real : Type}} [Sail.SailReal real] (pc : Int) (word : BitVec 32) :
    List (List Arm) :=
  [{entry_list}]

theorem blocks_routes {{real : Type}} [Sail.SailReal real] (pc : Int) (word : BitVec 32) :
    (blocks (real := real) pc word).map (List.map Arm.route) = catalog := by
  rfl

theorem catalogModel {{real : Type}} [Sail.SailReal real] (pc : Int) (word : BitVec 32) :
    __DecodeA64_DataProcFPSIMD (real := real) pc word =
      runSegments terminalFallback
        ((blocks (real := real) pc word).map (runSegment word)) := by
  rw [decodeSegments, S15.exactSegment, runTerminal_eq, runSegments_snoc]
  simp only [{proofs}, blocks, List.map_cons, List.map_nil, List.cons_append, List.nil_append]

theorem decodeCertifiedWith {{real : Type}} [Sail.SailReal real]
    (pc : Int) {{word mask value : BitVec 32}} (s : State)
    (index : Nat) (inside : index < (blocks (real := real) pc word).length)
    (floor : Option Int) (target : Int) (arm : Arm) (pinned : word &&& mask = value)
    (top : word &&& topMask = topMask) (lower : FromFloor floor (Register.SEE.get s.regs))
    (ready : Register.SEE.get s.regs < target)
    (excluded : List Guard) (rejects : Rejects word excluded)
    (certificate : certifiedSegment catalog index mask value floor target excluded = true)
    (winner : (blocks (real := real) pc word)[index].find? (fun row => row.route.see == target) = some arm) :
    (__DecodeA64 (real := real) pc word) s =
      arm.execute {{ s with regs := Register.SEE.set arm.route.see s.regs }} := by
  rw [decodeTop pc word top, catalogModel]
  apply findCertifiedSegment _ index inside _ s floor target arm pinned lower ready excluded rejects _ winner
  simpa only [blocks_routes] using certificate

theorem decodeCertified {{real : Type}} [Sail.SailReal real]
    (pc : Int) {{word mask value : BitVec 32}} (s : State)
    (index : Nat) (inside : index < (blocks (real := real) pc word).length)
    (floor : Option Int) (target : Int) (arm : Arm) (pinned : word &&& mask = value)
    (top : word &&& topMask = topMask) (lower : FromFloor floor (Register.SEE.get s.regs))
    (ready : Register.SEE.get s.regs < target)
    (certificate : certifiedSegment catalog index mask value floor target = true)
    (winner : (blocks (real := real) pc word)[index].find? (fun row => row.route.see == target) = some arm) :
    (__DecodeA64 (real := real) pc word) s =
      arm.execute {{ s with regs := Register.SEE.set arm.route.see s.regs }} :=
  decodeCertifiedWith (real := real) pc s index inside floor target arm pinned top lower ready []
    (fun _ h => by cases h) certificate winner

end IsaWitness.ModelIface.Decode.SimdSegments
"""

def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--catalog", action="store_true")
    parser.add_argument("indices", nargs="*", type=int)
    args = parser.parse_args()
    segments = segment_paths(15)
    if args.catalog or not args.indices:
        module = STD / "Decode/SimdSegments.lean"
        source = catalog_source()
        source = lean_module_source(source)
        if args.check:
            assert module.read_text() == source
        else:
            module.write_text(source)
    for index in args.indices or range(len(segments)):
        module = STD / f"Decode/SimdSegments/S{index:02}.lean"
        source = module_source(index, *segments[index])
        source = lean_module_source(source)
        if args.check:
            assert module.read_text() == source
        else:
            module.parent.mkdir(parents=True, exist_ok=True)
            module.write_text(source)


if __name__ == "__main__":
    main()
