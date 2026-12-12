#!/usr/bin/env python3
# Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
"""Generate exact AdvSIMD mixed-sign byte dot product form witnesses."""

from argparse import ArgumentParser
from pathlib import Path

from gen_reg_data import Field, HEADER, STD, encoding, inventory
from module_header import module_renderer
from simd_route_binding import adapter

lean_module_source = module_renderer(
    "dst", "encode_inj", "encode_mask", "encode_onto", "exec", "lhs", "model", "rhs",
    "source", "ungatedExec", "ungatedModel", "wide",
)

OUTPUT = STD / "Forms/VectorArithmetic/MixedDotProductForms.lean"

PRELUDE = r"""
import IsaWitness.Std.Decode.SimdSegments
import IsaWitness.Std.Forms.VectorArithmetic.MixedDotProduct
import IsaWitness.Std.Forms.VectorArithmetic.PairSpec
import IsaWitness.Std.Kit.Regime
import IsaWitness.Std.Kit.FeatureProgram
import IsaWitness.Std.UserView.SimdEffectsAuto

/-! Exact AdvSIMD mixed-sign byte dot product forms. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Decode IsaWitness.Std.Decode.SimdRouting IsaWitness.Std.Decode.SimdSegments
open IsaWitness.Std.Forms.VectorLogical IsaWitness.Std.Forms.VectorPermute
open IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxRecDepth 1024
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.VectorArithmetic
"""


def emit(name, indexed, unsigned_a):
    if indexed:
        form = f"{name.removesuffix('Element').lower()}_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mat_mul_int_dotp"
        fields = (Field("q", 30, 1), Field("l", 21, 1), Field("m", 20, 1), Field("rm", 16, 4),
                  Field("h", 11, 1), Field("rn", 5, 5), Field("rd", 0, 5))
        args = ((0, 5, "rd"), (5, 5, "rn"), (11, 1, "h"), (16, 4, "rm"),
                (20, 1, "m"), (21, 1, "l"), (23, 1, None), (30, 1, "q"))
        selectors = f".indexed {str(unsigned_a).lower()} ⟨(x.h +++ x.l).toNat, (x.h +++ x.l).isLt⟩"
        rm = "(x.m +++ x.rm)"
        decode_args = f"x.rd x.rn x.h x.rm x.m x.l {int(unsigned_a)}#1 x.q"
    else:
        form = "usdot_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_usdot"
        fields = (Field("q", 30, 1), Field("rm", 16, 5), Field("rn", 5, 5), Field("rd", 0, 5))
        args = ((0, 5, "rd"), (5, 5, "rn"), (16, 5, "rm"), (30, 1, "q"))
        selectors = ".uniform"
        rm = "x.rm"
        decode_args = "x.rd x.rn x.rm x.q"
    mask, value, see = inventory(form)
    return f"""
namespace {name}

{encoding(form, mask, value, fields)}
{adapter(form, args, fields=fields)}
private def dst (x : Fields) : Fin 32 := ⟨x.rd.toNat, x.rd.isLt⟩
private def lhs (x : Fields) : Fin 32 := ⟨x.rn.toNat, x.rn.isLt⟩
private def rhs (x : Fields) : Fin 32 := ⟨{rm}.toNat, {rm}.isLt⟩
private def wide (x : Fields) : Bool := x.q == 1#1
private def source ({'x' if indexed else '_'} : Fields) : MixedDotProduct.Source := {selectors}

private noncomputable def ungatedModel (x : Fields) : SailM Unit :=
  MixedDotProduct.model (source x) (wide x) (dst x) (lhs x) (rhs x)

private noncomputable def model (x : Fields) : SailM Unit :=
  FeatureProgram.body .FEAT_I8MM ungatedModel x

private def ungatedExec : BtiStep.ExecSpec Fields :=
  PairSpec.exec (wide := wide) (fun x => some (.byte (wide x))) dst
    (fun x _ => dataSize (wide x)) (fun x _ => [(source x).site])
    (fun x _ => MixedDotProduct.value (source x) (wide x) (dst x) (lhs x) (rhs x))
    (fun x _ => MixedDotProduct.value_reads (source x) (wide x) (dst x) (lhs x) (rhs x))

private def exec : BtiStep.ExecSpec Fields := FeatureProgram.wrap .FEAT_I8MM ungatedExec

private theorem exec_eq : ReadyBtiStep.ExecEq model exec := by
  intro x s cfg
  cases hf : featureAt s.regs .FEAT_I8MM <;>
    simp only [model, FeatureProgram.body, FeatureGate.guard, exec, FeatureProgram.wrap,
      Prog.run_test, hf, Bool.false_eq_true, ↓reduceIte, Prog.run_raise]
  · rfl
  · exact VectorResult.result_run (dataSize_legal (wide x))
      (MixedDotProduct.model_run (source x) (wide x) (dst x) (lhs x) (rhs x)) s cfg

theorem decode_eq : RangedBtiStep.DecodeEq encode model form [] := by
  intro real _ x pc s ready
  rw [(binding x).dispatch real pc s (BtiStep.ready_see form s ready)]
  let t : State := {{ s with regs := Register.SEE.set {see} s.regs }}
  change decode_{form} {decode_args} t = EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x) t
  rw [model, FeatureProgram.body, ← FeatureGate.move_after_end _ t _ _ ready.aarch64 ready.aa64el0]
  have nat (r : Nat) : Sail.Int.toNatChecked (r : Int) = r := by simp
  {'rcases x with ⟨q, l, m, rm, h, rn, rd⟩' if indexed else 'rcases x with ⟨q, rm, rn, rd⟩'}
  rcases IsaWitness.Std.Regime.bit1_cases q with rfl | rfl <;>
    cases hf : featureAt t.regs .FEAT_I8MM <;>
    simp (config := {{decide := true}}) only [decode_{form}, HaveInt8MatMulExt, feature_run, hf,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq, ↓reduceIte, nat,
      ungatedModel, MixedDotProduct.model, source, dst, lhs, rhs, wide, dataSize, DotProduct.lanes,
      BitVec.reduceBEq, bind, EStateM.bind] <;> rfl

noncomputable def spec : FormSpec form :=
  BtiStep.spec exec [] encode encode_mask encode_inj (fun w h _ => encode_onto w h) (by decide) rfl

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


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=OUTPUT)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    forms = (("SudotElement", True, False), ("UsdotElement", True, True), ("UsdotVector", False, True))
    source = HEADER + PRELUDE + "".join(emit(*form) for form in forms)
    source = lean_module_source(source + "\nend IsaWitness.Std.Forms.VectorArithmetic\n")
    if args.check:
        assert args.output.read_text() == source, args.output
    else:
        args.output.write_text(source)


if __name__ == "__main__":
    main()
