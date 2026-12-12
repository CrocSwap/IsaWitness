#!/usr/bin/env python3
# Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.

"""Generate exact FCSEL and FMOV-immediate witnesses."""

from argparse import ArgumentParser
from pathlib import Path

from gen_reg_data import Field, HEADER, STD, encoding, inventory
from simd_route_binding import adapter

from module_header import module_renderer

lean_module_source = module_renderer(
    "body", "body_reads", "dst", "encode_inj", "encode_mask", "encode_onto", "invalid",
    "source", "valid",
)

OUTPUT = STD / "Forms/ScalarFP/MoveForms.lean"


def emit(name, select):
    form = (
        "fcsel_float_aarch64_instrs_float_move_fp_select" if select
        else "fmov_float_imm_aarch64_instrs_float_move_fp_imm"
    )
    mask, value, see = inventory(form)
    fields = (Field("ftype", 22, 2),)
    fields += (
        (Field("rm", 16, 5), Field("cond", 12, 4), Field("rn", 5, 5))
        if select else (Field("imm", 13, 8),)
    )
    fields += (Field("rd", 0, 5),)
    args = ((0, 5, "rd"),)
    args += (
        ((5, 5, "rn"), (12, 4, "cond"), (16, 5, "rm")) if select else ((13, 8, "imm"),)
    )
    args += ((22, 2, "ftype"),)
    source = (
        ".select x.cond ⟨x.rn.toNat, x.rn.isLt⟩ ⟨x.rm.toNat, x.rm.isLt⟩"
        if select else ".immediate x.imm"
    )
    decoder = f"decode_{form}"
    decoder_args = "x.rd x.rn x.cond x.rm x.ftype" if select else "x.rd x.imm x.ftype"
    destructure = "⟨ftype, rm, cond, rn, rd⟩" if select else "⟨ftype, imm, rd⟩"
    encoded = encoding(form, mask, value, fields)
    bound = adapter(form, args, fields=fields)
    return f"""namespace {name}

{encoded}
{bound}
private def source (x : Fields) : Move.Source := {source}
private def dst (x : Fields) : Fin 32 := ⟨x.rd.toNat, x.rd.isLt⟩

private def valid (bti : Bool) (fmt : Format) (x : Fields) : Prog :=
  EodCases.eodW bti (Move.program fmt (dst x) (source x))

private def invalid (bti : Bool) : Prog :=
  EodCases.eodW bti (.raise (fun _ => .Error_Undefined ()))

private def body (bti : Bool) (x : Fields) : Prog :=
  match Format.select x.ftype with
  | none => invalid bti
  | some .half => testRegs (fun r => featureAt r .FEAT_FP16) (valid bti .half x) (invalid bti)
  | some .single => valid bti .single x
  | some .double => valid bti .double x

private theorem valid_reads (bti : Bool) (fmt : Format) (x : Fields) : (valid bti fmt x).Reads Move.reads :=
  EodCases.eodW_reads Move.btiReads bti (Move.program_reads fmt (dst x) (source x))

private theorem invalid_reads (bti : Bool) : (invalid bti).Reads Move.reads :=
  EodCases.eodW_reads Move.btiReads bti (.raise (fun _ _ _ => rfl))

private theorem body_reads (bti : Bool) (x : Fields) : (body bti x).Reads Move.reads := by
  unfold body
  split
  · exact invalid_reads bti
  · apply testRegs_reads _ (valid_reads bti .half x) (invalid_reads bti)
    exact fun _ _ h => FeatureGate.feature_agree .FEAT_FP16 h (by simp [Move.reads, VectorResult.reads, accessReads])
  · exact valid_reads bti .single x
  · exact valid_reads bti .double x

private theorem valid_run (bti : Bool) (fmt : Format) (x : Fields) (s : State)
    (hb : featureAt s.regs .FEAT_BTI = bti) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    (valid bti fmt x).run s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => Move.execute fmt (dst x) (source x)) s :=
  (EodCases.eod_bind bti _ _ s hb cfg.aarch64 cfg.aa64el0
    (Move.execute_run fmt (dst x) (source x) s cfg)).symm

private theorem invalid_run (bti : Bool) (s : State) (hb : featureAt s.regs .FEAT_BTI = bti)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    (invalid bti).run s = (do __ArmCertEndOfDecode (); sailThrow (.Error_Undefined ()) : SailM Unit) s :=
  (EodCases.eod_bind bti _ _ s hb cfg.aarch64 cfg.aa64el0 rfl).symm

private theorem decode_run (bti : Bool) (x : Fields) (s : State)
    (hb : featureAt s.regs .FEAT_BTI = bti) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    {decoder} {decoder_args} s = (body bti x).run s := by
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rcases x with {destructure}
  rcases format_cases ftype with rfl | rfl | rfl | rfl
  all_goals
    cases hp : featureAt s.regs .FEAT_FP16 <;>
      simp (config := {{decide := true}}) only [body, Format.select, testRegs, Prog.run_test,
        hp, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, Bool.false_eq_true, ↓reduceIte]
  all_goals
    first | rw [valid_run _ _ _ _ hb cfg] | rw [invalid_run _ _ hb cfg]
  all_goals
    unfold {decoder}
    simp (config := {{decide := true}}) only [Move.execute, source, dst,
      HaveFP16Ext, feature_run, hp, Bool.false_eq_true, ↓reduceIte, nat,
      bind, EStateM.bind, pure, EStateM.pure, Functor.map, EStateM.map, Sail.BitVec.castWidth_eq,
      Move.expand_run .half, Move.expand_run .single, Move.expand_run .double, Format.bits]
    first | rfl | cases __ArmCertEndOfDecode () s <;> rfl

theorem decode_eq : EodCases.DecodeEq form encode body [] := by
  intro bti real _ x pc s ready hb
  rw [(binding x).dispatch real pc s (BtiStep.ready_see form s ready)]
  simp only [BtiStep.decodePrefix, BtiStep.bumps, List.foldr, Prog.run_setRegs]
  exact decode_run bti x _ hb (ReadyBtiStep.preparedConfig ready {see} [])

noncomputable def spec : FormSpec form :=
  EodCases.spec body [] Move.reads body_reads encode encode_mask encode_inj
    (fun w h _ => encode_onto w h) (by decide) rfl

theorem step : StepTheorem spec := EodCases.spec_step decode_eq

noncomputable def effects : FormEffects spec where
  writes := userLocs ++ [.bInt Bank_Int.SEE]
  writes_ok := by simd_effects_cases
  calls := [.branchTargetException, .fpAccessTrap]
  calls_ok := by simd_effects_cases
  choices := [514]
  choices_ok := by simd_effects_cases
  raises := true
  raises_ok := fun h => absurd h (by decide)

noncomputable def witness : FormWitness form where
  spec := spec
  step := step
  effects := effects

#isaw_lint spec
#print axioms step
#print axioms witness

end {name}

"""


def generate():
    definitions = emit("Fcsel", True) + emit("FmovImm", False)
    return f"""{HEADER}
import IsaWitness.Std.Decode.SimdSegments
import IsaWitness.Std.Forms.ScalarFP.MoveValue
import IsaWitness.Std.Kit.EodCases
import IsaWitness.Std.UserView.SimdEffectsAuto

/-! Exact scalar FCSEL and FMOV (immediate). Generated by `tools/gen_scalar_fp_move_forms.py`. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Decode IsaWitness.Std.Decode.SimdRouting IsaWitness.Std.Decode.SimdSegments
open IsaWitness.Std.SimdAccess IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.ScalarFP

{definitions}end IsaWitness.Std.Forms.ScalarFP
"""


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--output", type=Path, default=OUTPUT)
    args = parser.parse_args()
    result = generate()
    result = lean_module_source(result)
    if args.check:
        assert args.output.read_text() == result, args.output
    else:
        args.output.write_text(result)


if __name__ == "__main__":
    main()

