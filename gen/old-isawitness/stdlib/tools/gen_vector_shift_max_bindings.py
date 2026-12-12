#!/usr/bin/env python3
# Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
"""Generate frozen decoder bindings for the signer SIMD shift, max and narrow forms."""
from argparse import ArgumentParser

from gen_reg_data import Field, HEADER, STD, encoding, inventory
from simd_route_binding import adapter, catalog_arms

from module_header import module_source as lean_module_source

PAIR_EXTREMA = tuple(
    (name, f"{name.lower()}_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair",
     None, False)
    for name in ("Smaxp", "Sminp", "Uminp")
)

FORMS = (
    ("ShlVector", "shl_advsimd_aarch64_instrs_vector_shift_left_simd", 10, True),
    ("Umaxp", "umaxp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair", 10, False),
    ("Ushll", "ushll_advsimd_aarch64_instrs_vector_shift_left_long", 14, True),
    ("Xtn", "xtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_nosat", 15, False),
    ("Sshll", "sshll_advsimd_aarch64_instrs_vector_shift_left_long", 14, True),
    *PAIR_EXTREMA,
)


def guarded(fields, code, mask, value):
    code = code.replace("abbrev form :", "namespace Raw\n\nabbrev form :", 1)
    projections = "\n".join(f"""abbrev Fields.{f.name} (x : Fields) : BitVec {f.width} := x.val.{f.name}
private theorem field_{f.name} (x : Fields) :
    (encode x).extractLsb' {f.low} {f.width} = x.{f.name} := Raw.field_{f.name} x.val
""" for f in fields)
    return code + f"""
end Raw

abbrev form := Raw.form
abbrev Fields := {{x : Raw.Fields // Raw.encode x &&& 0x{mask:08X}#32 ≠ 0x{value:08X}#32}}
def encode (x : Fields) : BitVec 32 := Raw.encode x.val
{projections}
theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := Raw.encode_mask x.val

theorem encode_inj : Function.Injective encode := fun _ _ eq => Subtype.ext (Raw.encode_inj eq)

theorem encode_onto (w : BitVec 32) (h : w &&& form.mask = form.value)
    (allowed : ∀ c ∈ form.reserved, w &&& c.1 ≠ c.2) : ∃ x, encode x = w := by
  obtain ⟨x, hx⟩ := Raw.encode_onto w h
  refine ⟨⟨x, ?_⟩, hx⟩
  rw [hx]
  exact allowed (0x{mask:08X}#32, 0x{value:08X}#32) (by decide)

theorem immh_ne_zero (x : Fields) : x.immh ≠ 0#4 := by
  intro h
  apply x.property
  have himm := maskOfSlice ((field_immh x).trans h)
  change encode x &&& 0x00780000#32 = 0#32 at himm
  have hfixed := encode_mask x
  change encode x &&& 0x{mask:08X}#32 = 0x{value:08X}#32
  change encode x &&& 0x{mask & ~(15 << 19):08X}#32 = 0x{value:08X}#32 at hfixed
  rw [show 0x{mask:08X}#32 = 0x{mask & ~(15 << 19):08X}#32 ||| 0x00780000#32 from rfl,
    BitVec.and_or_distrib_left, hfixed, himm]
  rfl

"""


def binding(name, form, segment, has_immediate):
    reser_mask = 0xBFF8FC00
    reser_value = {"ShlVector": 0x0F005400, "Ushll": 0x2F00A400, "Sshll": 0x0F00A400}.get(name, 0)
    reserved = f"[(0x{reser_mask:08X}#32, 0x{reser_value:08X}#32)]" if has_immediate else "[]"
    mask, value, _ = inventory(form, reserved=reserved)
    args = [(0, 5, "rd"), (5, 5, "rn")]
    pair_extremum = form.endswith("_max_min_pair")
    if pair_extremum:
        args.extend([(11, 1, None), (16, 5, "rm")])
    args.extend([(16, 3, "immb"), (19, 4, "immh")] if has_immediate else [(22, 2, "size")])
    if pair_extremum or name in {"Ushll", "Sshll"}:
        args.append((29, 1, None))
    args.append((30, 1, "q"))
    fields = [Field(field, low, width) for low, width, field in args if field is not None]
    code = encoding(form, mask, value, fields)
    if has_immediate:
        code = guarded(fields, code, reser_mask, reser_value)
    else:
        code = code.replace("private theorem encode_", "theorem encode_")
    excluded, reject = None, ""
    if has_immediate:
        predecessors = (("Movi", 83),) + {
            "ShlVector": (("OrrImm", 85),),
            "Ushll": (("Mvni", 84),),
            "Sshll": (),
        }[name]
        cases = "rcases present with rfl | rfl" if len(predecessors) == 2 else "subst guard"
        guards = [f"guard{label}" for label, _ in predecessors]
        excluded = f"[{', '.join(guards)}]"
        lemmas = []
        for (_, see), g in zip(predecessors, guards):
            guard = next(guard for n, guard, _ in catalog_arms()[0] if n == see)
            code += f"\nprivate def {g} : Guard := {guard}\n"
            lemmas.append(f"""    · exfalso
      apply immh_ne_zero x
      rw [← field_immh x]
      simp only [{g}, Guard.test, Bool.and_eq_true] at accepted
      exact sliceOfMask (lo := 19) (len := 4) (maskOfSlice (beq_iff_eq.mp accepted.2.1)) (by decide)
""")
        reject = f"""  have rejected : Rejects (encode x) {excluded} := by
    intro guard present
    apply Bool.eq_false_iff.mpr
    intro accepted
    simp only [List.mem_cons, List.not_mem_nil, or_false] at present
    {cases}
{''.join(lemmas)}"""
    proof = adapter(form, args, segment, reserved=reserved, excluded=excluded, reject_proof=reject)
    return f"namespace {name}\n\n{code}\n{proof}\nend {name}\n"


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    path = STD / "Forms/VectorArithmetic/ShiftMaxBinding.lean"
    source = f"""{HEADER}
import IsaWitness.Std.Decode.SimdSegments
import IsaWitness.Std.Inventory

/-! SIMD shift, max and narrow decoder bindings. Generated by tools/gen_vector_shift_max_bindings.py. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Decode IsaWitness.Std.Decode.SimdRouting IsaWitness.Std.Decode.SimdSegments
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.VectorArithmetic
{chr(10).join(binding(*f) for f in FORMS)}
end IsaWitness.Std.Forms.VectorArithmetic
"""
    source = lean_module_source(source)
    if args.check:
        assert path.read_text() == source
    else:
        path.write_text(source)


if __name__ == "__main__":
    main()
