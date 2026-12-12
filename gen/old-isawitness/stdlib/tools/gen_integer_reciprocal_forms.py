#!/usr/bin/env python3
# Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
"""Generate the exact unsigned integer reciprocal and reciprocal square root estimate witnesses."""

from argparse import ArgumentParser
from pathlib import Path

from gen_reg_data import Field, HEADER, STD, encoding, inventory
from module_header import module_renderer
from simd_route_binding import adapter

lean_module_source = module_renderer(
    "dst", "encode_inj", "encode_mask", "encode_onto", "exec", "model", "src", "wide",
)

OUTPUT = STD / "Forms/VectorArithmetic/IntegerReciprocalForms.lean"

PRELUDE = r"""
import IsaWitness.Std.Decode.SimdSegments
import IsaWitness.Std.Forms.VectorArithmetic.IntegerReciprocalVector
import IsaWitness.Std.Kit.RealBtiStep
import IsaWitness.Std.Kit.Regime
import IsaWitness.Std.UserView.SimdEffectsAuto

/-! Unsigned integer reciprocal and reciprocal square root estimate. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Decode IsaWitness.Std.Decode.SimdRouting IsaWitness.Std.Decode.SimdSegments
open IsaWitness.Std.Forms.VectorLogical
open IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxRecDepth 1024
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.VectorArithmetic
"""


def emit(name, operation, square_root, seed):
    form = f"{name.lower()}_advsimd_aarch64_instrs_vector_arithmetic_unary_special_{operation}"
    mask, value, see = inventory(form)
    fields = (Field("q", 30, 1), Field("sz", 22, 1), Field("rn", 5, 5), Field("rd", 0, 5))
    args = ((0, 5, "rd"), (5, 5, "rn"), (22, 1, "sz"), (30, 1, "q"))
    sqrt = str(square_root).lower()
    return f"""
namespace {name}

{encoding(form, mask, value, fields)}
{adapter(form, args, fields=fields, real_decoder=True)}
private def dst (x : Fields) : Fin 32 := ⟨x.rd.toNat, x.rd.isLt⟩
private def src (x : Fields) : Fin 32 := ⟨x.rn.toNat, x.rn.isLt⟩
private def wide (x : Fields) : Bool := x.q == 1#1

private noncomputable def model (real : Type) [SailReal real] (x : Fields) : SailM Unit :=
  if x.sz == 1#1 then sailThrow (.Error_Undefined ())
  else IntegerReciprocalVector.model (real := real) {sqrt} (wide x) (dst x) (src x)

private def exec : RealBtiStep.ExecSpec Fields where
  prog _ _ x := if x.sz == 1#1 then .raise (fun _ => .Error_Undefined ())
    else IntegerReciprocalVector.program {sqrt} (wide x) (dst x) (src x)
  reads := ScalarFP.reads
  prog_reads _ _ x := by
    split
    · exact .raise (fun _ _ _ => rfl)
    · exact IntegerReciprocalVector.program_reads {sqrt} (wide x) (dst x) (src x)
  bti_reads := ScalarFP.reads_bti

private theorem exec_eq : RealBtiStep.Ready.ExecEq model exec := by
  intro real _ x s cfg
  change model real x s = ((exec.prog real x)).run s
  cases h : (x.sz == 1#1) <;>
    simp only [model, exec, h, Bool.false_eq_true, ↓reduceIte, Prog.run_raise]
  · exact IntegerReciprocalVector.model_run (real := real) {sqrt} (wide x) (dst x) (src x) s cfg
  · rfl

theorem decode_eq : RealBtiStep.Ready.DecodeEq encode model form [] := by
  intro real _ x pc s ready
  rw [(binding x).dispatch real pc s (BtiStep.ready_see form s ready)]
  let t : State := {{ s with regs := Register.SEE.set {see} s.regs }}
  change decode_{form} (real := real) x.rd x.rn x.sz x.q t =
    EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model real x) t
  have nat (r : Nat) : Sail.Int.toNatChecked (r : Int) = r := by simp
  rcases x with ⟨q, sz, rn, rd⟩
  rcases IsaWitness.Std.Regime.bit1_cases q with rfl | rfl <;>
    rcases IsaWitness.Std.Regime.bit1_cases sz with rfl | rfl <;>
    simp (config := {{decide := true}}) only [decode_{form}, model, IntegerReciprocalVector.model,
      dst, src, wide, dataSize, DotProduct.lanes, BitVec.reduceBEq,
      Bool.false_eq_true, ↓reduceIte, nat, bind, EStateM.bind] <;> rfl

noncomputable def spec : FormSpec form :=
  RealBtiStep.spec exec [] encode encode_mask encode_inj (fun w h _ => encode_onto w h) (by decide) rfl

theorem step : StepTheorem spec := RealBtiStep.Ready.spec_step decode_eq exec_eq

noncomputable def effects : FormEffects spec where
  writes := userLocs ++ [.bInt .SEE]
  writes_ok := by
    simd_effects_cases
    all_goals exact IntegerReciprocalVector.loop_writes _ _ _ _ _ (by simp [userLocs, List.mem_finRange])
  calls := [.fpAccessTrap, .takeException, .branchTargetException]
  calls_ok := by
    simd_effects_cases
    all_goals exact IntegerReciprocalVector.loop_calls _ _ _ _ _
  choices := [{seed}, 514, 721, 137, 6]
  choices_ok := by
    simd_effects_cases
    all_goals exact IntegerReciprocalVector.loop_choices _ _ _ _ _ (by decide)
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
    forms = (("Urecpe", "recip_int", False, 5024), ("Ursqrte", "sqrt_est_int", True, 5026))
    source = HEADER + PRELUDE + "".join(emit(*form) for form in forms)
    source = lean_module_source(source + "\nend IsaWitness.Std.Forms.VectorArithmetic\n")
    if args.check:
        assert args.output.read_text() == source, args.output
    else:
        args.output.write_text(source)


if __name__ == "__main__":
    main()
