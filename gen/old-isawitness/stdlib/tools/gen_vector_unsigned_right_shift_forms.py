#!/usr/bin/env python3
# Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
"""Generate exact scalar and vector integer right-shift witnesses."""
from argparse import ArgumentParser
from pathlib import Path

from gen_reg_data import Field, HEADER, STD, encoding, inventory
from gen_vector_shift_max_bindings import guarded
from simd_route_binding import adapter, catalog_arms

from module_header import module_renderer

lean_module_source = module_renderer(
    "amount", "dst", "encode_inj", "encode_mask", "encode_onto", "exec", "execution",
    "laneWidth", "model", "modelFor", "result", "result_reads", "selected", "src",
    scoped_helpers=('amount', 'laneWidth'),
)

OUTPUT = STD / "Forms/VectorArithmetic/UnsignedRightShiftForms.lean"
CASES = " | ".join("rfl" for _ in range(16))


def binding(name, scalar):
    prefix = 0x2F000400 if name.startswith("u") else 0x0F000400
    opcode = opcode_bits(name.split("_", 1)[0])
    value = prefix | opcode[0] << 12 | opcode[1] << 13
    reserved_value = value & 0xBFF8FC00
    reserved = "[]" if scalar else f"[(0xBFF8FC00#32, 0x{reserved_value:08X}#32)]"
    mask, value, see = inventory(name, reserved=reserved)
    fields = [Field("immh", 19, 4), Field("immb", 16, 3), Field("rn", 5, 5), Field("rd", 0, 5)]
    args = [(0, 5, "rd"), (5, 5, "rn"), (12, 1, None), (13, 1, None),
            (16, 3, "immb"), (19, 4, "immh"), (29, 1, None)]
    if scalar:
        code = encoding(name, mask, value, fields)
        return code + adapter(name, args, 14, fields=fields), see
    fields.insert(0, Field("q", 30, 1))
    args.append((30, 1, "q"))
    code = guarded(fields, encoding(name, mask, value, fields), 0xBFF8FC00, reserved_value)
    predecessors = [("Movi", 83), ("Mvni", 84)]
    if opcode[0]:
        predecessors.append(("Bic", 82) if name.startswith("u") else ("Orr", 85))
    for label, predecessor in predecessors:
        guard = next(g for n, g, _ in catalog_arms()[0] if n == predecessor)
        code += f"\nprivate def guard{label} : Guard := {guard}\n"
    guards = "[" + ", ".join(f"guard{label}" for label, _ in predecessors) + "]"
    alternatives = " | ".join("rfl" for _ in predecessors)
    rejected = f"""  have rejected : Rejects (encode x) {guards} := by
    intro guard present
    apply Bool.eq_false_iff.mpr
    intro accepted
    simp only [List.mem_cons, List.not_mem_nil, or_false] at present
    rcases present with {alternatives}
"""
    for label, _ in predecessors:
        rejected += f"""    · exfalso
      apply immh_ne_zero x
      rw [← field_immh x]
      simp only [guard{label}, Guard.test, Bool.and_eq_true] at accepted
      exact sliceOfMask (lo := 19) (len := 4) (maskOfSlice (beq_iff_eq.mp accepted.2.1)) (by decide)
"""
    code += adapter(name, args, 14, fields=fields, reserved=reserved,
                    excluded=guards, reject_proof=rejected)
    return code, see


def opcode_bits(mnemonic):
    return int(mnemonic.endswith("a")), int(mnemonic[1] == "r")


def emit(scalar, mnemonic="ushr"):
    name = mnemonic.capitalize() + ("Scalar" if scalar else "Vector")
    accumulate, rounded = opcode_bits(mnemonic)
    unsigned = mnemonic.startswith("u")
    original = mnemonic == "ushr"
    opts = f"{str(bool(accumulate)).lower()} {str(bool(rounded)).lower()} {str(unsigned).lower()}"
    model_api = "UnsignedRightShift.model" if original else "UnsignedRightShift.modelFor"
    value_api = "UnsignedRightShift.value" if original else "UnsignedRightShift.valueFor"
    model_options = "" if original else " " + opts
    dst_value = "" if original else " (dst x)"
    exec_function = model_api + "_run"
    read_function = value_api + "_reads"
    decode_ops = f"{accumulate}#1 {rounded}#1"
    decode_unsigned = f"{int(unsigned)}#1"
    route = "sisd" if scalar else "simd"
    arm = f"{mnemonic}_advsimd_aarch64_instrs_vector_shift_right_{route}"
    encoded, see = binding(arm, scalar)
    opt_q = "" if scalar else " (q : BitVec 1)"
    call_q = "" if scalar else " q"
    field_q = "" if scalar else " x.q"
    result_size = "64" if scalar else "dataSize (q == 1#1)"
    result_field_size = "64" if scalar else "dataSize (x.q == 1#1)"
    layout = ("if hi.toNat < 8 then none else some .scalar" if scalar else
              "((if hi.toNat < 2 then some (.byte (q == 1#1))\n"
              "     else if hi.toNat < 4 then some (.half (q == 1#1))\n"
              "     else if hi.toNat < 8 then some (.word (q == 1#1))\n"
              "     else Layout.fromEncoding 3#2 (q == 1#1))).map Shape.vector")
    nonzero = "" if scalar else " (hnz : hi ≠ 0#4)"
    nonzero_field = "" if scalar else " (immh_ne_zero x)"
    width_lemmas = "" if scalar else "\n".join(
        f"private theorem width{i} : _shl_int_general 8 (HighestSetBit {i}#4) = {1 << (i.bit_length() + 2)} := by decide +kernel"
        for i in range(1, 16))
    width_facts = "" if scalar else ", " + ", ".join(f"width{i}" for i in range(1, 16))
    split_q = "" if scalar else """  · exact False.elim (hnz rfl)
  all_goals
    have smallQ : q = 0#1 ∨ q = 1#1 := by
      have upper := q.isLt
      have choices : q.toNat = 0 ∨ q.toNat = 1 := by omega
      simpa only [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow] using choices
    rcases smallQ with rfl | rfl
"""
    onto = "(fun w h _ => encode_onto w h)" if scalar else "encode_onto"
    return f"""
namespace {name}

{encoded}
private def selected (hi : BitVec 4){opt_q} : Option (Shape ({result_size})) :=
  {layout}

private def dst (x : Fields) : Fin 32 := ⟨x.rd.toNat, x.rd.isLt⟩
private def src (x : Fields) : Fin 32 := ⟨x.rn.toNat, x.rn.isLt⟩

private noncomputable def modelFor (hi : BitVec 4) (lo : BitVec 3){opt_q} (d n : Fin 32) :
    SailM Unit :=
  match selected hi{call_q} with
  | none => sailThrow (.Error_Undefined ())
  | some l => {model_api} l (amount hi lo){model_options} d n

private noncomputable def model (x : Fields) : SailM Unit :=
  modelFor x.immh x.immb{field_q} (dst x) (src x)

private def result (x : Fields) (r : Regs) : BitVec ({result_field_size}) :=
  match selected x.immh{field_q} with
  | none => 0
  | some l => {value_api} l (amount x.immh x.immb){model_options}{dst_value} (src x) r

private theorem result_reads (x : Fields) : SimdAccess.ReadsRegs VectorResult.reads (result x) := by
  cases h : selected x.immh{field_q} with
  | none => simp [result, h, SimdAccess.ReadsRegs]
  | some l =>
    intro a b agree
    simp only [result, h]
    exact {read_function} l (amount x.immh x.immb){model_options}{dst_value} (src x) a b agree

private def execution : BtiStep.ExecSpec Fields :=
  VectorResult.sizedExecSpec (fun _ => [4980, 4981]) dst result result_reads

private def exec : BtiStep.ExecSpec Fields where
  prog x := if (selected x.immh{field_q}).isSome then execution.prog x
    else .raise (fun _ => .Error_Undefined ())
  reads := execution.reads
  bti_reads := execution.bti_reads
  prog_reads x := by
    split
    · exact execution.prog_reads x
    · exact .raise (fun _ _ _ => rfl)

private theorem exec_eq : ReadyBtiStep.ExecEq model exec := by
  intro x s ready
  cases h : selected x.immh{field_q} with
  | none =>
    simp only [model, modelFor, exec, h, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Prog.run_raise]
    rfl
  | some l =>
    have modeled : model x = {model_api} l (amount x.immh x.immb){model_options} (dst x) (src x) := by
      simp only [model, modelFor, h]
    have result_eq : result x = {value_api} l (amount x.immh x.immb){model_options}{dst_value} (src x) := by
      funext r
      simp only [result, h]
    change model x s =
      (if (selected x.immh{field_q}).isSome then VectorResult.prog [4980, 4981] (dst x) (result x)
       else Prog.raise (fun _ => .Error_Undefined ())).run s
    rw [modeled, result_eq]
    simp only [h, Option.isSome_some, ↓reduceIte]
    exact VectorResult.result_run l.legal
      ({exec_function} l (amount x.immh x.immb){model_options} (dst x) (src x)) s ready

{width_lemmas}

private theorem decodeFields (d n : BitVec 5) (lo : BitVec 3) (hi : BitVec 4){opt_q}{nonzero}
    (s : State) :
    decode_{arm} d n {decode_ops} lo hi {decode_unsigned}{call_q} s =
      EStateM.bind (__ArmCertEndOfDecode ())
        (fun _ => modelFor hi lo{call_q} ⟨d.toNat, d.isLt⟩ ⟨n.toNat, n.isLt⟩) s := by
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rcases highCases hi with {CASES}
{split_q}  all_goals
    simp (config := {{decide := true}}) only [decode_{arm}, modelFor, selected, amount, laneWidth,
      Layout.fromEncoding, {model_api}, Shape.bits, Shape.lanes, Layout.bits, Layout.lanes,
      Layout.pairs, dataSize, Option.map, BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true,
      nat, bind, EStateM.bind, pure, EStateM.pure{width_facts}] <;> rfl

theorem decode_eq : RangedBtiStep.DecodeEq encode model form [] := by
  intro real _ x pc s ready
  rw [(binding x).dispatch real pc s (BtiStep.ready_see form s ready)]
  exact decodeFields x.rd x.rn x.immb x.immh{field_q}{nonzero_field}
    {{ s with regs := Register.SEE.set {see} s.regs }}

noncomputable def spec : FormSpec form :=
  BtiStep.spec exec [] encode encode_mask encode_inj {onto} (by decide) rfl

theorem step : StepTheorem spec := ReadyBtiStep.spec_step decode_eq exec_eq

noncomputable def effects : FormEffects spec where
  writes := userLocs ++ [.bInt .SEE]
  writes_ok := by simd_effects_cases
  calls := [.fpAccessTrap, .takeException, .branchTargetException]
  calls_ok := by simd_effects_cases
  choices := [514, 721, 137, 6]
  choices_ok := by simd_effects_cases
  raises := true
  raises_ok impossible := Bool.noConfusion impossible

noncomputable def witness : FormWitness form where
  spec := spec
  step := step
  effects := effects

#isaw_lint spec
#print axioms step
#print axioms witness

end {name}
"""


def generate(mnemonics=("ushr",)):
    forms = "".join(emit(scalar, form) for form in mnemonics for scalar in (True, False))
    description = ("Exact scalar and vector USHR." if mnemonics == ("ushr",)
                   else "Exact signed and unsigned integer right shifts.")
    eqs = " ∨ ".join(f"x = {i}#4" for i in range(16))
    nats = " ∨ ".join(f"x.toNat = {i}" for i in range(16))
    return f"""{HEADER}
import IsaWitness.Std.Decode.SimdSegments
import IsaWitness.Std.Forms.VectorArithmetic.UnsignedRightShift
import IsaWitness.Std.UserView.SimdEffectsAuto

/-! {description} Generated by tools/gen_vector_unsigned_right_shift_forms.py. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Decode IsaWitness.Std.Decode.SimdRouting IsaWitness.Std.Decode.SimdSegments
open IsaWitness.Std.Forms.VectorLogical IsaWitness.Std.Forms.VectorPermute
open IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.VectorArithmetic

private def laneWidth (hi : BitVec 4) : Int :=
  if hi.toNat < 2 then 8 else if hi.toNat < 4 then 16 else if hi.toNat < 8 then 32 else 64

private def amount (hi : BitVec 4) (lo : BitVec 3) : RightNarrow.Shift :=
  ⟨2 * laneWidth hi - ((hi +++ lo).toNat : Int), by
    have hiBound := hi.isLt
    have loBound := lo.isLt
    rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt loBound, Nat.shiftLeft_eq]
    simp only [laneWidth, Nat.reducePow]
    split <;> (try split) <;> (try split) <;> omega⟩

private theorem highCases (x : BitVec 4) : {eqs} := by
  have bound := x.isLt
  have values : {nats} := by omega
  simpa only [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow] using values
{forms}
end IsaWitness.Std.Forms.VectorArithmetic
"""


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=OUTPUT)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    forms = (
        (args.output, ("ushr",)),
        (OUTPUT.with_name("ImmediateRightShiftForms.lean"),
         ("sshr", "srshr", "ssra", "srsra", "urshr", "usra", "ursra")),
    )
    for path, mnemonics in forms:
        source = generate(mnemonics)
        source = lean_module_source(source, helper_scope=OUTPUT.stem if mnemonics == ("ushr",) else "ImmediateRightShiftForms")
        if args.check:
            assert path.read_text() == source
        else:
            path.write_text(source)


if __name__ == "__main__":
    main()
