#!/usr/bin/env python3
# Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.

"""Extract and prove the frozen AArch64 LOAD/STORE decoder segments as ordered route tables.

Same route/arm machinery as the SIMD decoder (`Decode/SimdRouting`), for `__DecodeA64_LoadStore`:
eight `SailM Bool` segments and the terminal segment 8. Two shapes beyond the SIMD ones occur:
`!=` bit and slice tests (routed as `.invert`), and the PRFM (register) arm whose guard nests a test
of `Rt<4:3>` (`let b__0 := Rt`), routed as the conjunction of both tests."""
from argparse import ArgumentParser
import re

from decode_paths import HEADER, MODEL, STD
import gen_simd_routes as simd

from module_header import module_source as lean_module_source

STEM = "__DecodeA64_LoadStore__seg"
LAST = 8

SLICE = re.compile(
    r"\(\(Sail\.BitVec\.castWidth \(m := (\d+)\) \(Sail\.BitVec\.extractLsb __opcode (\d+) (\d+)\)\) "
    r"(==|!=) \((0[xX][\da-fA-F]+|0b[01]+|\d+)#(\d+) : \(BitVec \d+\)\)\)"
)
BIT = re.compile(
    r"\(\(BitVec\.setWidth 1 \(BitVec\.join1 \[\(BitVec\.access __opcode (\d+)\)\]\)\) "
    r"(==|!=) \(?([01])#1(?: : \(BitVec 1\)\))?\)"
)
# The nested PRFM (register) guard: `if A then (do if ((let b__0 := Rt ...B...)) then SEE else false) else false`.
NESTED = re.compile(
    r"if (\((?:(?! then ).)*?\)) then \(do if \(\(let b__0 := \(BitVec\.slice __opcode 0 5\) (.*?)\) : Bool\) then "
    r"(\(do let w__\d+ ← \(\( do readReg SEE \) : SailM Int \) \(pure \(\(\(w__\d+ <b \d+\) : Bool\)\)\)\)) "
    r"else \(pure false\)\) else \(pure false\)"
)


def flatten_nested(body):
    def repl(match):
        inner = match.group(2)
        inner = inner.replace("Sail.BitVec.extractLsb b__0 ", "Sail.BitVec.extractLsb __opcode ")
        inner = re.sub(r"\(if (\(.*?\)) then true else false : Bool\)", r"\1", inner)
        return f"if ({match.group(1)} && ({inner})) then {match.group(3)} else (pure false)"
    return NESTED.sub(repl, body)


def guard_ast(source):
    literals = []

    def atom(low, width, value, op):
        expression = f".slice {low} {width} {value}#{width}"
        if op == "!=":
            expression = f".invert ({expression})"
        literals.append(expression)
        return f"@{len(literals) - 1}"

    def slice_atom(match):
        width, hi, lo = map(int, match.groups()[:3])
        assert hi - lo + 1 == width == int(match.group(6))
        return atom(lo, width, int(match.group(5), 0), match.group(4))

    def bit_atom(match):
        return atom(int(match.group(1)), 1, int(match.group(3)), match.group(2))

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
    while match := simd.FIELD.match(source):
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


def segment_paths():
    found = {}
    for path in MODEL.parent.glob("M*.lean"):
        for index in re.findall(rf"^(?:noncomputable )?def {STEM}(\d+) ", path.read_text(), re.MULTILINE):
            assert int(index) not in found
            found[int(index)] = (path, f"{STEM}{index}")
    return [found[i] for i in range(LAST + 1)]


def arms(path, name, *, terminal=False):
    body = flatten_nested(simd.segment_body(path, name))
    pattern = re.compile(simd.START_ARM + r"(.*?)\) else") if terminal else simd.ARM
    matched = list(pattern.finditer(body))
    registers = [int(k) for k in re.findall(r"writeReg SEE (\d+)", body)]
    assert registers == [int(row.group(4)) for row in matched], name
    assert len(set(registers)) == len(registers), name
    return [(int(row.group(4)), guard_ast(row.group(2)), action_source(row.group(5))) for row in matched]


def module_source(index, path, name):
    terminal = index == LAST
    rows = arms(path, name, terminal=terminal)
    cases = ",\n".join(f"    ⟨{guard}, {see}⟩" for see, guard, _ in rows)
    actions = ",\n".join(f"    {action.strip()}" for _, _, action in rows)
    namespace = f"S{index:02}"
    mode = "runTerminal" if terminal else "runSegment"
    fallback = ", terminalFallback" if terminal else ""
    if any("sailThrow" in action for _, _, action in rows):
        fallback += ", iteBind"
    return f"""{HEADER}
import IsaWitness.ModelIface.Decode.LdstRouting

/-! Frozen LOAD/STORE segment {index}. Generated by `tools/gen_ldst_routes.py`. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode.SimdRouting IsaWitness.ModelIface.Decode.LdstRouting
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.LdstSegments.{namespace}

def routes : List Route :=
  [
{cases}
  ]

noncomputable def actions (pc : Int) (w : BitVec 32) : List (SailM Unit) :=
  [
{actions}
  ]

noncomputable def entries (pc : Int) (word : BitVec 32) : List Arm :=
  routes.zipWith (fun r a => ⟨r, a⟩) (actions pc word)

theorem entries_routes (pc : Int) (word : BitVec 32) : (entries pc word).map Arm.route = routes := by
  rfl

theorem exactSegment (pc : Int) (word : BitVec 32) :
    {name} pc word = {mode} word (entries pc word) := by
  unfold {name} entries routes actions
  simp (config := {{decide := true}}) only [List.zipWith, {mode}{fallback}, fld, Guard.test, Sail.BitVec.extractLsb, BitVec.extractLsb,
    Sail.BitVec.castWidth_eq, Nat.reduceSub, Nat.reduceAdd, singletonSlice, Bool.and_assoc,
    Bool.or_assoc, bne, nestedGuard, iteTrueFalse, slice0Extract] <;> rfl

end IsaWitness.ModelIface.Decode.LdstSegments.{namespace}
"""


def catalog_source():
    aliases = tuple(f"S{i:02}" for i in range(LAST + 1))
    imports = "\n".join(f"import IsaWitness.ModelIface.Decode.LdstSegments.{name}" for name in aliases)
    route_list = ",\n   ".join(f"{name}.routes" for name in aliases)
    entry_list = ",\n   ".join(f"{name}.entries pc word" for name in aliases)
    proofs = ", ".join(f"{name}.exactSegment" for name in aliases[:-1])
    return f"""{HEADER}
{imports}

/-! Ordered archive of the LOAD/STORE segments. Generated by `tools/gen_ldst_routes.py`. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode.SimdRouting IsaWitness.ModelIface.Decode.LdstRouting
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

namespace IsaWitness.ModelIface.Decode.LdstSegments

def catalog : List (List Route) :=
  [{route_list}]

noncomputable def blocks (pc : Int) (word : BitVec 32) : List (List Arm) :=
  [{entry_list}]

theorem blocks_routes (pc : Int) (word : BitVec 32) :
    (blocks pc word).map (List.map Arm.route) = catalog := by
  rfl

theorem catalogModel (pc : Int) (word : BitVec 32) :
    __DecodeA64_LoadStore pc word = runSegments terminalFallback ((blocks pc word).map (runSegment word)) := by
  rw [LdstRouting.decodeSegments, {aliases[-1]}.exactSegment, runTerminal_eq, runSegments_snoc]
  simp only [{proofs}, blocks, List.map_cons, List.map_nil, List.cons_append, List.nil_append]

/-- Exact LOAD/STORE dispatch at a word pinned by `mask`/`value`, from a route certificate. -/
theorem decodeCertifiedWith {{real : Type}} [Sail.SailReal real]
    (pc : Int) {{word mask value : BitVec 32}} (s : State)
    (index : Nat) (inside : index < (blocks pc word).length)
    (floor : Option Int) (target : Int) (arm : Arm) (pinned : word &&& mask = value)
    (top : word &&& LdstRouting.topMask = LdstRouting.topValue) (lower : FromFloor floor (Register.SEE.get s.regs))
    (ready : Register.SEE.get s.regs < target)
    (excluded : List Guard) (rejects : Rejects word excluded)
    (certificate : certifiedSegment catalog index mask value floor target excluded = true)
    (winner : (blocks pc word)[index].find? (fun row => row.route.see == target) = some arm) :
    (__DecodeA64 (real := real) pc word) s =
      arm.execute {{ s with regs := Register.SEE.set arm.route.see s.regs }} := by
  rw [LdstRouting.decodeTop pc word top, catalogModel]
  apply findCertifiedSegment _ index inside _ s floor target arm pinned lower ready excluded rejects _ winner
  simpa only [blocks_routes] using certificate

theorem decodeCertified {{real : Type}} [Sail.SailReal real]
    (pc : Int) {{word mask value : BitVec 32}} (s : State)
    (index : Nat) (inside : index < (blocks pc word).length)
    (floor : Option Int) (target : Int) (arm : Arm) (pinned : word &&& mask = value)
    (top : word &&& LdstRouting.topMask = LdstRouting.topValue) (lower : FromFloor floor (Register.SEE.get s.regs))
    (ready : Register.SEE.get s.regs < target)
    (certificate : certifiedSegment catalog index mask value floor target = true)
    (winner : (blocks pc word)[index].find? (fun row => row.route.see == target) = some arm) :
    (__DecodeA64 (real := real) pc word) s =
      arm.execute {{ s with regs := Register.SEE.set arm.route.see s.regs }} :=
  decodeCertifiedWith (real := real) pc s index inside floor target arm pinned top lower ready []
    (fun _ h => by cases h) certificate winner

end IsaWitness.ModelIface.Decode.LdstSegments
"""


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--dry", action="store_true")
    parser.add_argument("indices", nargs="*", type=int)
    args = parser.parse_args()
    segments = segment_paths()
    outputs = []
    if not args.indices:
        outputs.append((STD / "Decode/LdstSegments.lean", catalog_source()))
    for index in args.indices or range(len(segments)):
        outputs.append((STD / f"Decode/LdstSegments/S{index:02}.lean", module_source(index, *segments[index])))
    for module, source in outputs:
        source = lean_module_source(source)
        if args.dry:
            print(module.name, source.count("⟩,") + 1 if "routes" in source else 0)
        elif args.check:
            assert module.read_text() == source, module
        else:
            module.parent.mkdir(parents=True, exist_ok=True)
            module.write_text(source)


if __name__ == "__main__":
    main()
