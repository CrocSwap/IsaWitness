#!/usr/bin/env python3
# Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
"""Generate exact AdvSIMD integer matrix multiply-accumulate form witnesses."""

from argparse import ArgumentParser
from pathlib import Path

from gen_reg_data import Field, HEADER, STD, encoding, inventory
from module_header import module_renderer
from simd_route_binding import adapter

lean_module_source = module_renderer(
    "decodeDraws", "dst", "encode_inj", "encode_mask", "encode_onto", "exec", "lhs", "model", "rhs",
)

OUTPUT = STD / "Forms/VectorArithmetic/MatrixMultiplyForms.lean"

PRELUDE = r"""
import IsaWitness.Std.Decode.SimdSegments
import IsaWitness.Std.Forms.VectorArithmetic.MatrixMultiplyAccumulate
import IsaWitness.Std.Forms.VectorArithmetic.PairSpec
import IsaWitness.Std.Kit.EodCases
import IsaWitness.Std.Kit.FeatureProgram
import IsaWitness.Std.UserView.SimdEffectsAuto

/-! Exact AdvSIMD integer matrix multiply-accumulate forms. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Decode IsaWitness.Std.Decode.SimdRouting IsaWitness.Std.Decode.SimdSegments
open IsaWitness.Std.Forms.VectorLogical IsaWitness.Std.Forms.VectorPermute
open IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxRecDepth 1024
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.VectorArithmetic
"""


def emit(name, b, u, unsigned_a, unsigned_b, first):
    form = f"{name.lower()}_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla"
    mask, value, see = inventory(form)
    fields = (Field("rm", 16, 5), Field("rn", 5, 5), Field("rd", 0, 5))
    args = ((0, 5, "rd"), (5, 5, "rn"), (11, 1, None), (16, 5, "rm"), (29, 1, None))
    signs = f"{str(unsigned_a).lower()} {str(unsigned_b).lower()}"
    return f"""
namespace {name}

{encoding(form, mask, value, fields)}
{adapter(form, args, fields=fields)}
private def dst (x : Fields) : Fin 32 := ⟨x.rd.toNat, x.rd.isLt⟩
private def lhs (x : Fields) : Fin 32 := ⟨x.rn.toNat, x.rn.isLt⟩
private def rhs (x : Fields) : Fin 32 := ⟨x.rm.toNat, x.rm.isLt⟩

private def decodeDraws : List Nat := [{first}, {first + 1}]

private noncomputable def model (x : Fields) : SailM Unit :=
  MatrixMultiplyAccumulate.model {signs} (dst x) (rhs x) (lhs x)

private def exec : BtiStep.ExecSpec Fields :=
  PairSpec.exec (wide := fun _ => true) (fun _ => some (.byte true)) dst
    (fun _ _ => 128) (fun _ _ => MatrixMultiplyAccumulate.sites)
    (fun x _ => MatrixMultiplyAccumulate.value {signs} (dst x) (rhs x) (lhs x))
    (fun x _ => MatrixMultiplyAccumulate.value_reads {signs} (dst x) (rhs x) (lhs x))

private theorem exec_eq : ReadyBtiStep.ExecEq model exec := by
  intro x s ready
  exact VectorResult.result_run (dataSize_legal true)
    (MatrixMultiplyAccumulate.model_run {signs} (dst x) (rhs x) (lhs x)) s ready

def body (bti : Bool) (x : Fields) : Prog :=
  .test (fun s => featureAt s.regs .FEAT_I8MM)
    (BtiStep.bumps decodeDraws (EodCases.eodW bti (exec.prog x)))
    (EodCases.eodW bti (.raise (fun _ => .Error_Undefined ())))

theorem body_reads (bti : Bool) (x : Fields) : (body bti x).Reads (.field .FeatureImpl :: exec.reads) := by
  apply Prog.Reads.test (fun _ _ h => FeatureGate.feature_agree .FEAT_I8MM h (List.Mem.head _))
  · exact FeatureProgram.reads_cons _
      (BtiStep.bumps_reads _ _ (EodCases.eodW_reads exec.bti_reads bti (exec.prog_reads x)))
  · exact FeatureProgram.reads_cons _
      (EodCases.eodW_reads exec.bti_reads bti (.raise (fun _ _ _ => rfl)))

private theorem decodeFields (x : Fields) (s : State) (present : Bool)
    (feature : featureAt s.regs .FEAT_I8MM = present) :
    decode_{form} x.rd x.rn {b}#1 x.rm {u}#1 s =
      if present then
        EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x) (BtiStep.bumpsState decodeDraws s)
      else EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => sailThrow (.Error_Undefined ())) s := by
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  cases present <;>
    simp (config := {{decide := true}}) only [decode_{form}, HaveInt8MatMulExt, feature_run, feature,
      model, MatrixMultiplyAccumulate.model, dst, lhs, rhs, decodeDraws, nat, bind, EStateM.bind,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq, ↓reduceIte,
      pure, EStateM.pure, occLabel_run, PreSail.undefined_bool_at, PreSail.chooseAt,
      get, getThe, MonadStateOf.get, EStateM.get, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil] <;> rfl

theorem decode_eq : EodCases.DecodeEq form encode body [] := by
  intro bti real _ x pc s ready hb
  rw [(binding x).dispatch real pc s (BtiStep.ready_see form s ready)]
  let t : State := {{ s with regs := Register.SEE.set {see} s.regs }}
  change decode_{form} x.rd x.rn {b}#1 x.rm {u}#1 t = (body bti x).run t
  have hbT : featureAt t.regs .FEAT_BTI = bti := hb
  cases hf : featureAt t.regs .FEAT_I8MM
  · rw [decodeFields x t false hf]
    simp only [Bool.false_eq_true, ↓reduceIte, body, Prog.run_test, hf]
    have cfg : ReadyBtiStep.ExecutionConfig t.regs := ReadyBtiStep.preparedConfig ready {see} []
    exact EodCases.eod_bind bti _ _ t hbT cfg.aarch64 cfg.aa64el0 rfl
  · rw [decodeFields x t true hf]
    simp only [↓reduceIte, body, Prog.run_test, hf, BtiStep.run_bumps]
    let v := BtiStep.bumpsState decodeDraws t
    have cfg : ReadyBtiStep.ExecutionConfig v.regs := ReadyBtiStep.preparedConfig ready {see} decodeDraws
    have hbV : featureAt v.regs .FEAT_BTI = bti := by
      change featureAt (BtiStep.bumpsState decodeDraws t).regs .FEAT_BTI = bti
      rw [BtiStep.bumpsState_regs]
      exact hbT
    exact EodCases.eod_bind bti _ _ v hbV cfg.aarch64 cfg.aa64el0 (exec_eq x v cfg)

noncomputable def spec : FormSpec form :=
  EodCases.spec body [] (.field .FeatureImpl :: exec.reads) body_reads
    encode encode_mask encode_inj (fun w h _ => encode_onto w h) (by decide) rfl

theorem step : StepTheorem spec := EodCases.spec_step decode_eq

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
    forms = (
        ("Smmla", 0, 0, False, False, 4846),
        ("Ummla", 0, 1, True, True, 4848),
        ("Usmmla", 1, 0, True, False, 4850),
    )
    source = HEADER + PRELUDE + "".join(emit(*form) for form in forms)
    source = lean_module_source(source + "\nend IsaWitness.Std.Forms.VectorArithmetic\n")
    if args.check:
        assert args.output.read_text() == source, args.output
    else:
        args.output.write_text(source)


if __name__ == "__main__":
    main()
