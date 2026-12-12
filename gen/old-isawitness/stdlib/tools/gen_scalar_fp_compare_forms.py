#!/usr/bin/env python3
# Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.

"""Generate exact scalar FCMP, FCMPE, FCCMP and FCCMPE witnesses."""

from argparse import ArgumentParser
from pathlib import Path

from gen_reg_data import Field, HEADER, STD, encoding, inventory
from simd_route_binding import adapter

from module_header import module_renderer

lean_module_source = module_renderer(
    "body", "body_reads", "case_effects", "encode_inj", "encode_mask", "encode_onto",
    "invalid", "selection", "srcM", "srcN", "valid",
)

OUTPUT = STD / "Forms/ScalarFP/CompareForms.lean"


def emit(name, conditional):
    kind = "cond" if conditional else "uncond"
    form = f"{name.lower()}_float_aarch64_instrs_float_compare_{kind}"
    mask, value, see = inventory(form)
    high = (Field("ftype", 22, 2), Field("rm", 16, 5))
    fields = high + (
        (Field("cond", 12, 4), Field("rn", 5, 5), Field("nzcv", 0, 4))
        if conditional else (Field("rn", 5, 5), Field("zero", 3, 1))
    )
    args = (
        ((0, 4, "nzcv"), (4, 1, None), (5, 5, "rn"), (12, 4, "cond"), (16, 5, "rm"), (22, 2, "ftype"))
        if conditional else ((3, 2, "opc"), (5, 5, "rn"), (16, 5, "rm"), (22, 2, "ftype"))
    )
    signal = (value >> 4) & 1
    decoder = f"decode_{form}"
    decoder_args = (
        f"x.nzcv {signal}#1 x.rn x.cond x.rm x.ftype" if conditional
        else f"({signal}#1 +++ x.zero) x.rn x.rm x.ftype"
    )
    selection = ".cond x.cond x.nzcv" if conditional else ".uncond (x.zero == 1#1)"
    destructure = "⟨ftype, rm, cond, rn, nzcv⟩" if conditional else "⟨ftype, rm, rn, zero⟩"
    split_zero = "" if conditional else "  all_goals rcases AddSubImm.bit1_cases zero with rfl | rfl\n"
    signal = "true" if signal else "false"
    encoded = encoding(form, mask, value, fields)
    bound = adapter(form, args, fields=fields, real_decoder=True)
    return f"""namespace {name}

{encoded}
{bound}
private def srcN (x : Fields) : Fin 32 := ⟨x.rn.toNat, x.rn.isLt⟩
private def srcM (x : Fields) : Fin 32 := ⟨x.rm.toNat, x.rm.isLt⟩
private def selection (x : Fields) : Compare.Selection := {selection}

private noncomputable def execute (real : Type) [SailReal real] (fmt : Format) (x : Fields) : SailM Unit :=
  Compare.execute (real := real) (selection x) fmt (srcN x) (srcM x) {signal}

private noncomputable def valid (real : Type) [SailReal real] (bti : Bool) (fmt : Format) (x : Fields) : Prog :=
  EodCases.eodW bti (Compare.program (real := real) (selection x) fmt (srcN x) (srcM x) {signal})

private def invalid (bti : Bool) : Prog :=
  EodCases.eodW bti (.raise (fun _ => .Error_Undefined ()))

private noncomputable def body (real : Type) [SailReal real] (bti : Bool) (x : Fields) : Prog :=
  match Format.select x.ftype with
  | none => invalid bti
  | some .half => testRegs (fun r => featureAt r .FEAT_FP16) (valid real bti .half x) (invalid bti)
  | some .single => valid real bti .single x
  | some .double => valid real bti .double x

private theorem valid_reads (real : Type) [SailReal real] (bti : Bool) (fmt : Format) (x : Fields) :
    (valid real bti fmt x).Reads Compare.reads :=
  EodCases.eodW_reads Compare.btiReads bti (Compare.program_reads (selection x) fmt (srcN x) (srcM x) {signal})

private theorem invalid_reads (bti : Bool) : (invalid bti).Reads Compare.reads :=
  EodCases.eodW_reads Compare.btiReads bti (.raise (fun _ _ _ => rfl))

private theorem body_reads (real : Type) [SailReal real] (bti : Bool) (x : Fields) :
    (body real bti x).Reads Compare.reads := by
  unfold body
  split
  · exact invalid_reads bti
  · apply testRegs_reads _ (valid_reads real bti .half x) (invalid_reads bti)
    exact fun _ _ h => FeatureGate.feature_agree .FEAT_FP16 h
      (by simp [Compare.reads, ScalarFP.reads, VectorResult.reads, accessReads])
  · exact valid_reads real bti .single x
  · exact valid_reads real bti .double x

private theorem valid_run (real : Type) [SailReal real] (bti : Bool) (fmt : Format) (x : Fields) (s : State)
    (hb : featureAt s.regs .FEAT_BTI = bti) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    (valid real bti fmt x).run s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => execute real fmt x) s :=
  (EodCases.eod_bind bti _ _ s hb cfg.aarch64 cfg.aa64el0
    (Compare.execute_run (selection x) fmt (srcN x) (srcM x) {signal} s cfg)).symm

private theorem invalid_run (bti : Bool) (s : State) (hb : featureAt s.regs .FEAT_BTI = bti)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    (invalid bti).run s = (do __ArmCertEndOfDecode (); sailThrow (.Error_Undefined ()) : SailM Unit) s :=
  (EodCases.eod_bind bti _ _ s hb cfg.aarch64 cfg.aa64el0 rfl).symm

private theorem decode_run (real : Type) [SailReal real] (bti : Bool) (x : Fields) (s : State)
    (hb : featureAt s.regs .FEAT_BTI = bti) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    {decoder} (real := real) {decoder_args} s = (body real bti x).run s := by
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rcases x with {destructure}
  rcases format_cases ftype with rfl | rfl | rfl | rfl
{split_zero}  all_goals
    cases hp : featureAt s.regs .FEAT_FP16 <;>
      simp (config := {{decide := true}}) only [body, Format.select, testRegs, Prog.run_test,
        hp, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, Bool.false_eq_true, ↓reduceIte]
  all_goals
    first | rw [valid_run real _ _ _ _ hb cfg] | rw [invalid_run _ _ hb cfg]
  all_goals
    unfold {decoder}
    simp (config := {{decide := true}}) only [execute, Compare.execute, selection, srcN, srcM,
      Format.bits, nat, HaveFP16Ext, feature_run, hp, Bool.false_eq_true, ↓reduceIte,
      bind, EStateM.bind, pure, EStateM.pure]
    first | rfl | cases __ArmCertEndOfDecode () s <;> rfl

theorem decode_eq : Sign.RealEndOfDecode.DecodeEq form encode body := by
  intro bti real _ x pc s ready hb
  rw [(binding x).dispatch real pc s (BtiStep.ready_see form s ready)]
  simp only [BtiStep.decodePrefix, BtiStep.bumps, List.foldr, Prog.run_setRegs]
  exact decode_run real bti x _ hb (ReadyBtiStep.preparedConfig ready {see} [])

noncomputable def spec : FormSpec form :=
  Sign.RealEndOfDecode.spec body Compare.reads body_reads encode encode_mask encode_inj
    (fun w h _ => encode_onto w h) (by decide) rfl

theorem step : StepTheorem spec := Sign.RealEndOfDecode.spec_step decode_eq

private theorem body_effects (real : Type) [SailReal real] (bti : Bool) (x : Fields) :
    Compare.EffectsOf (body real bti x) := by
  have accepted (fmt : Format) : Compare.EffectsOf (valid real bti fmt x) :=
    Compare.eod_effects bti (Compare.program_effects (selection x) fmt (srcN x) (srcM x) {signal})
  have rejected : Compare.EffectsOf (invalid bti) := Compare.eod_effects bti (.raise _)
  unfold body
  split
  · exact rejected
  · exact .test (accepted .half) rejected
  · exact accepted .single
  · exact accepted .double

private theorem case_effects (c : Case Fields) (hc : c ∈ spec.cases)
    (real : Type) [SailReal real] (x : Fields) : Compare.EffectsOf (c.prog real x) :=
  Compare.cases_effects body form.seeIndex body_effects c hc real x

noncomputable def effects : FormEffects spec where
  writes := Compare.writes
  writes_ok c hc real _ x := (case_effects c hc real x).writes
  calls := ScalarFP.calls
  calls_ok c hc real _ x := (case_effects c hc real x).calls
  choices := ScalarFP.choices
  choices_ok c hc real _ x := (case_effects c hc real x).choices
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


def generate():
    definitions = emit("Fcmp", False) + emit("Fcmpe", False) + emit("Fccmp", True) + emit("Fccmpe", True)
    return f"""{HEADER}
import IsaWitness.Std.Decode.SimdSegments
import IsaWitness.Std.Forms.ScalarFP.CompareValue

/-! Exact scalar FP compare forms. Generated by `tools/gen_scalar_fp_compare_forms.py`. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Decode IsaWitness.Std.Decode.SimdRouting IsaWitness.Std.Decode.SimdSegments
open IsaWitness.Std.SimdAccess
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
