#!/usr/bin/env python3
# Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
"""Generate the remaining scalar and vector SIMD integer comparisons."""
from argparse import ArgumentParser
from pathlib import Path

from gen_reg_data import HEADER, STD, inventory
from gen_vector_compare_bindings import binding
from gen_vector_compare_forms import new_effects

from module_header import module_renderer

lean_module_source = module_renderer(
    "decodeSites", "dst", "exec", "execution", "geometry", "model", "result", "result_reads",
    "src", "src2", "wide",
)

OUTPUT = STD / "Forms/VectorArithmetic/CompareExtended.lean"
PROFILES = (
    ("CmeqZeroScalar", "cmeq_advsimd_zero", "zero", True, "EQ", 4035),
    ("CmgtZeroScalar", "cmgt_advsimd_zero", "zero", True, "GT", 4039),
    ("CmgtZero", "cmgt_advsimd_zero", "zero", False, "GT", 4040),
    ("CmleZeroScalar", "cmle_advsimd", "zero", True, "LE", 4041),
    ("CmleZero", "cmle_advsimd", "zero", False, "LE", 4042),
    ("CmeqRegScalar", "cmeq_advsimd_reg", "bitwise", True, None, None),
    ("CmtstScalar", "cmtst_advsimd", "bitwise", True, None, None),
    ("Cmtst", "cmtst_advsimd", "bitwise", False, None, None),
    ("CmgeRegScalar", "cmge_advsimd_reg", "integer", True, None, None),
    ("CmgeReg", "cmge_advsimd_reg", "integer", False, None, None),
    ("CmgtRegScalar", "cmgt_advsimd_reg", "integer", True, None, None),
    ("CmgtReg", "cmgt_advsimd_reg", "integer", False, None, None),
    ("CmhiScalar", "cmhi_advsimd", "integer", True, None, None),
    ("CmhsScalar", "cmhs_advsimd", "integer", True, None, None),
    ("CmltZeroScalar", "cmlt_advsimd", "negative", True, "LT", None),
)


def form_name(mnemonic, op, scalar):
    kind = {
        "zero": "unary_cmp_int_bulk",
        "negative": "unary_cmp_int_lessthan",
        "integer": "binary_uniform_cmp_int",
        "bitwise": "binary_uniform_cmp_bitwise",
    }[op]
    return f"{mnemonic}_aarch64_instrs_vector_arithmetic_{kind}_{'sisd' if scalar else 'simd'}"


def flag(value):
    return "true" if value else "false"


def form_source(name, mnemonic, op, scalar, cmp, draw):
    form = form_name(mnemonic, op, scalar)
    _, fixed, see = inventory(form)
    binary = op in ("integer", "bitwise")
    scalar_flag = flag(scalar)
    width = "false" if scalar else "x.q == 1#1"
    m = " (src2 x)" if binary else ""
    src2 = "private def src2 (x : Fields) : Fin 32 := ⟨x.rm.toNat, x.rm.isLt⟩\n" if binary else ""
    if op in ("zero", "negative"):
        root = "zeroShape"
        fn = f".CompareOp_{cmp}"
        family = f"{flag(op == 'negative')} "
        sites = "[4051, 4052, 4053]" if op == "negative" else "[4032, 4033, 4034]"
    elif op == "bitwise":
        root, fn, family, sites = "bitwiseShape", flag(((fixed >> 29) & 1) == 0), "", "[4043, 4044, 4045, 4046]"
    else:
        root, family, sites = "orderedShape", "", "[4047, 4048, 4049, 4050]"
        fn = f"{flag((fixed >> 11) & 1)} {flag((fixed >> 29) & 1)}"
    args = ["x.rd", "x.rn"]
    order = ["rd", "rn"]
    if op == "zero":
        args.append(f"{(fixed >> 12) & 1}#1")
    if op == "integer":
        args.append(f"{(fixed >> 11) & 1}#1")
    if binary:
        args.append("x.rm")
        order.append("rm")
    args.append("x.size")
    order.append("size")
    if op != "negative":
        args.append(f"{(fixed >> 29) & 1}#1")
    if not scalar:
        args.append("x.q")
        order.append("q")
    site_expr = f"if (geometry x).isSome then [{draw}] else []" if draw else "[]"
    arg_x = "x" if draw else "_"
    draw_lemmas = f"""  have drawBase : (Undef.model .«CompareOp»).Pure := by
    intro label state
    exact ⟨_, rfl⟩
  obtain ⟨ignored, hdraw⟩ := drawBase (nextLabel {draw} s) (bumpState {draw} s)
  simp only [Undef.run, ModelGen.run] at hdraw
""" if draw else ""
    draw_norm = ", occLabel_run, hdraw" if draw else ""
    q_cases = " <;> rcases Regime.bit1_cases q with rfl | rfl" if not scalar else ""
    fields = "⟨" + ", ".join(reversed(order)) + "⟩"
    return binding(name, form, op).replace(f"end {name}", f"""
private def dst (x : Fields) : Fin 32 := ⟨x.rd.toNat, x.rd.isLt⟩
private def src (x : Fields) : Fin 32 := ⟨x.rn.toNat, x.rn.isLt⟩
{src2}private def wide (x : Fields) : Bool := {width}
private def geometry (x : Fields) : Option (Shape (width {scalar_flag} (wide x))) :=
  shape {scalar_flag} (wide x) x.size

private def decodeSites ({arg_x} : Fields) : List Nat := {site_expr}

private noncomputable def model (x : Fields) : SailM Unit :=
  match geometry x with
  | none => sailThrow (.Error_Undefined ())
  | some g => {root}Model g {family}{fn} (dst x) (src x){m}

private def result (x : Fields) (r : Regs) : BitVec (width {scalar_flag} (wide x)) :=
  match geometry x with
  | none => 0
  | some g => {root}Value g {fn} (src x){m} r

private theorem result_reads (x : Fields) : SimdAccess.ReadsRegs VectorResult.reads (result x) := by
  cases h : geometry x with
  | none => simp [result, h, SimdAccess.ReadsRegs]
  | some g =>
    intro a b agree
    simp only [result, h]
    exact {root}Value_reads g {fn} (src x){m} a b agree

private def execution : BtiStep.ExecSpec Fields :=
  VectorResult.sizedExecSpec (fun _ => {sites}) dst result result_reads

private def exec : BtiStep.ExecSpec Fields where
  prog x := if (geometry x).isSome then execution.prog x else .raise (fun _ => .Error_Undefined ())
  reads := execution.reads
  bti_reads := execution.bti_reads
  prog_reads x := by
    split
    · exact execution.prog_reads x
    · exact .raise (fun _ _ _ => rfl)

private theorem exec_eq : ReadyBtiStep.ExecEq model exec := by
  intro x s ready
  cases h : geometry x with
  | none =>
    simp only [model, exec, h, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Prog.run_raise]
    rfl
  | some g =>
    have value_eq : result x = {root}Value g {fn} (src x){m} := by
      funext r
      simp only [result, h]
    change model x s =
      (if (geometry x).isSome then VectorResult.prog {sites} (dst x) (result x)
       else Prog.raise (fun _ => .Error_Undefined ())).run s
    rw [value_eq]
    simp only [model, h, Option.isSome_some, ↓reduceIte]
    exact VectorResult.result_run g.legal
      ({root}Model_run g {family}{fn} (dst x) (src x){m}) s ready

private theorem decodeFields (x : Fields) (s : State) :
    decode_{form} {" ".join(args)} s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x) (BtiStep.bumpsState (decodeSites x) s) := by
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
{draw_lemmas}  rcases x with {fields}
  rcases Regime.bit2_cases size with rfl | rfl | rfl | rfl{q_cases} <;>
    simp (config := {{decide := true}}) only [decode_{form}, decodeSites, model,
      geometry, wide, shape, width, Layout.fromEncoding, Layout.bits, Layout.lanes, Layout.pairs,
      Shape.bits, Shape.lanes, dataSize, {root}Model, dst, src, {"src2, " if binary else ""}Option.map,
      Option.isSome_some, Option.isSome_none, BitVec.reduceBEq, Bool.false_eq_true, Bool.true_eq,
      ↓reduceIte, ite_true, ite_false, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil,
      nat, bind, EStateM.bind{draw_norm}] <;> rfl

theorem decode_eq : FieldReadyBtiStep.DecodeEq encode model form decodeSites := by
  intro real _ x pc s ready
  rw [(binding x).dispatch real pc s (BtiStep.ready_see form s ready)]
  exact decodeFields x {{ s with regs := Register.SEE.set {see} s.regs }}

noncomputable def spec : FormSpec form :=
  FieldReadyBtiStep.spec exec decodeSites encode encode_mask encode_inj (fun w h _ => encode_onto w h)
    (BtiStep.sat form (by decide) rfl exec form.seeIndex [])

theorem step : StepTheorem spec := FieldReadyBtiStep.spec_step decode_eq exec_eq

{new_effects()}
#isaw_lint spec
#print axioms step
end {name}""")


def generate():
    return HEADER + r"""
import IsaWitness.Std.Decode.SimdSegments
import IsaWitness.Std.Forms.VectorArithmetic.CompareProgram
import IsaWitness.Std.Kit.FieldReadyBtiStep
import IsaWitness.Std.UserView.SimdEffectsAuto

/-! Remaining exact SIMD integer comparisons. Generated by tools/gen_vector_compare_extended.py. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Decode IsaWitness.Std.Decode.SimdRouting IsaWitness.Std.Decode.SimdSegments
open IsaWitness.Std.Forms.VectorLogical IsaWitness.Std.Forms.VectorPermute IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.Std.Forms.VectorArithmetic
""" + "\n".join(form_source(*profile) for profile in PROFILES) + r"""
end IsaWitness.Std.Forms.VectorArithmetic
"""


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=OUTPUT)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    source = generate()
    source = lean_module_source(source)
    if args.check:
        assert args.output.read_text() == source, args.output
    else:
        args.output.write_text(source)


if __name__ == "__main__":
    main()
