#!/usr/bin/env python3
# Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.

"""Generate exact Advanced SIMD modified-immediate decoder bindings."""

from argparse import ArgumentParser

from gen_reg_data import Field, HEADER, STD, encoding, inventory
from simd_route_binding import adapter, catalog_arms

from module_header import module_source as lean_module_source


FORMS = (
    ("BicImm", "bic_advsimd_imm", None, "[]"),
    ("Movi", "movi_advsimd", None, "[(0xBFF81C00#32, 0x2F001400#32)]"),
    ("Mvni", "mvni_advsimd", 83, "[]"),
    ("OrrImm", "orr_advsimd_imm", 83, "[]"),
)


def guarded(fields, code):
    code = code.replace("abbrev form :", "namespace Unrestricted\n\nabbrev form :", 1)
    projections = "\n".join(f"""
abbrev Fields.{f.name} (x : Fields) : BitVec {f.width} := x.val.{f.name}
private theorem field_{f.name} (x : Fields) :
    (encode x).extractLsb' {f.low} {f.width} = x.{f.name} := Unrestricted.field_{f.name} x.val
""" for f in fields)
    return code + f"""
end Unrestricted

abbrev form := Unrestricted.form
def avoidsBic (x : Unrestricted.Fields) : Prop :=
  Unrestricted.encode x &&& 0xBFF81C00#32 ≠ 0x2F001400#32

abbrev Fields := {{x : Unrestricted.Fields // avoidsBic x}}
def encode (x : Fields) : BitVec 32 := Unrestricted.encode x.val
{projections}
theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := Unrestricted.encode_mask x.val

theorem encode_inj : Function.Injective encode := fun _ _ eq =>
  Subtype.ext (Unrestricted.encode_inj eq)

theorem encode_onto (w : BitVec 32) (h : w &&& form.mask = form.value)
    (allowed : ∀ c ∈ form.reserved, w &&& c.1 ≠ c.2) : ∃ x, encode x = w := by
  obtain ⟨x, hx⟩ := Unrestricted.encode_onto w h
  have hx' : avoidsBic x := by
    unfold avoidsBic
    rw [hx]
    exact allowed (0xBFF81C00#32, 0x2F001400#32) (by decide)
  exact ⟨⟨x, hx'⟩, hx⟩

private theorem bic_match_false (x : Fields) :
    (((encode x).extractLsb' 19 11 == 0x5E0#11) &&
      ((encode x).extractLsb' 10 3 == 5#3)) = false := by
  cases matched : (((encode x).extractLsb' 19 11 == 0x5E0#11) &&
      ((encode x).extractLsb' 10 3 == 5#3)) with
  | false => rfl
  | true =>
    exfalso
    apply x.property
    change encode x &&& 0xBFF81C00#32 = 0x2F001400#32
    simp only [Bool.and_eq_true] at matched
    obtain ⟨upper, lower⟩ := matched
    have top : (encode x).extractLsb' 31 1 = 0#1 :=
      sliceOfMask (lo := 31) (len := 1) (encode_mask x) (by decide)
    have mt : encode x &&& 0x80000000#32 = 0#32 := maskOfSlice top
    have mu : encode x &&& 0x3FF80000#32 = 0x2F000000#32 :=
      maskOfSlice (beq_iff_eq.mp upper)
    have ml : encode x &&& 0x00001C00#32 = 0x00001400#32 :=
      maskOfSlice (beq_iff_eq.mp lower)
    change encode x &&& ((0x80000000#32 ||| 0x3FF80000#32) ||| 0x00001C00#32) =
      ((0#32 ||| 0x2F000000#32) ||| 0x00001400#32)
    rw [BitVec.and_or_distrib_left, BitVec.and_or_distrib_left, mt, mu, ml]
"""


def binding(namespace, mnemonic, floor, reserved):
    form = mnemonic + "_aarch64_instrs_vector_logical"
    mask, value, see = inventory(form, floor=floor, reserved=reserved)
    fields = [Field("rd", 0, 5)]
    arguments = [(0, 5, "rd")]
    for name, offset in zip("hgfed", range(5, 10)):
        fields.append(Field(name, offset, 1))
        arguments.append((offset, 1, name))
    fields.append(Field("mode_hi", 13, 3))
    if not mask & (1 << 12):
        fields.append(Field("mode_lo", 12, 1))
    arguments.append((12, 4, "cmode"))
    for name, offset in zip("cba", range(16, 19)):
        fields.append(Field(name, offset, 1))
        arguments.append((offset, 1, name))
    op_field = None
    if not mask & (1 << 29):
        fields.append(Field("op", 29, 1))
        op_field = "op"
    arguments.append((29, 1, op_field))
    fields.append(Field("q", 30, 1))
    arguments.append((30, 1, "q"))
    em = encoding(form, mask, value, fields)
    if reserved != "[]":
        em = guarded(fields, em)
    else:
        em = em.replace("private theorem encode_", "theorem encode_")
    encode_defs, excluded, reject_proof = "encode", None, ""
    if reserved != "[]":
        unfolded = ", ".join(f"Fields.{f.name}" for f in fields)
        encode_defs = f"encode, Unrestricted.encode, {unfolded}"
        guard = next(guard for see, guard, _ in catalog_arms()[0] if see == 82)
        em += f"\nprivate def bicGuard : Guard := {guard}\n"
        excluded = "[bicGuard]"
        reject_proof = """  have rejected : Rejects (encode x) [bicGuard] := by
    intro guard present
    simp only [List.mem_singleton] at present
    subst guard
    simp only [bicGuard, Guard.test, bic_match_false x, Bool.and_false]
"""
    proof = adapter(form, arguments, 0, floor=floor, reserved=reserved, fields=fields,
                    encode_defs=encode_defs, excluded=excluded, reject_proof=reject_proof)
    return f"namespace {namespace}\n\n{em}\n{proof}\nend {namespace}\n"


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    path = STD / "Forms/VectorLogical/ImmediateBinding.lean"
    source = f"""{HEADER}
import IsaWitness.Std.Decode.SimdSegments
import IsaWitness.Std.Inventory

/-! Exact modified-immediate decoder bindings. Generated by `tools/gen_vector_logical_imm_bindings.py`. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Decode IsaWitness.Std.Decode.SimdRouting IsaWitness.Std.Decode.SimdSegments
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.VectorLogical
{chr(10).join(binding(*form) for form in FORMS)}
end IsaWitness.Std.Forms.VectorLogical
"""
    source = lean_module_source(source)
    if args.check:
        assert path.read_text() == source
    else:
        path.write_text(source)


if __name__ == "__main__":
    main()
