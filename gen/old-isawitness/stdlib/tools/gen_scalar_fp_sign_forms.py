#!/usr/bin/env python3
# Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.

"""Generate the exact scalar FABS and FNEG forms."""

from argparse import ArgumentParser
from pathlib import Path

from gen_reg_data import HEADER, STD
from scalar_fp_unary import decoder_proof, unary_binding

from module_header import module_renderer

lean_module_source = module_renderer(
    "body", "body_reads", "case_effects", "dst", "encode_inj", "encode_mask", "encode_onto",
    "invalid", "src", "valid",
)

OUTPUT = STD / "Forms/ScalarFP/SignForms.lean"


def emit(name, neg):
    form = f"{name.lower()}_float_aarch64_instrs_float_arithmetic_unary"
    encoded, bound, decoder, see, site, operation = unary_binding(form)
    proof = decoder_proof(decoder, see, operation, real_program=True)
    return f"""namespace {name}

{encoded}
{bound}
private def dst (x : Fields) : Fin 32 := ⟨x.rd.toNat, x.rd.isLt⟩
private def src (x : Fields) : Fin 32 := ⟨x.rn.toNat, x.rn.isLt⟩

private noncomputable def execute (real : Type) [SailReal real] (fmt : Format) (d n : Fin 32) : SailM Unit :=
  Sign.execute real {neg} fmt d n

private noncomputable def valid (real : Type) [SailReal real] (bti : Bool) (fmt : Format) (x : Fields) : Prog :=
  BtiStep.bumps [{site}] (EodCases.eodW bti (Sign.program real {neg} fmt (dst x) (src x)))

private def invalid (bti : Bool) : Prog :=
  EodCases.eodW bti (.raise (fun _ => .Error_Undefined ()))

private noncomputable def body (real : Type) [SailReal real] (bti : Bool) (x : Fields) : Prog :=
  match Format.select x.ftype with
  | none => invalid bti
  | some .half => testRegs (fun r => featureAt r .FEAT_FP16) (valid real bti .half x) (invalid bti)
  | some .single => valid real bti .single x
  | some .double => valid real bti .double x

private theorem valid_reads (real : Type) [SailReal real] (bti : Bool) (fmt : Format) (x : Fields) :
    (valid real bti fmt x).Reads ScalarFP.reads :=
  BtiStep.bumps_reads _ _ (EodCases.eodW_reads reads_bti bti (Sign.program_reads real {neg} fmt (dst x) (src x)))

private theorem invalid_reads (bti : Bool) : (invalid bti).Reads ScalarFP.reads :=
  EodCases.eodW_reads reads_bti bti (.raise (fun _ _ _ => rfl))

private theorem body_reads (real : Type) [SailReal real] (bti : Bool) (x : Fields) :
    (body real bti x).Reads ScalarFP.reads := by
  unfold body
  split
  · exact invalid_reads bti
  · apply testRegs_reads _ (valid_reads real bti .half x) (invalid_reads bti)
    exact fun _ _ h => FeatureGate.feature_agree .FEAT_FP16 h (by simp [ScalarFP.reads, VectorResult.reads, accessReads])
  · exact valid_reads real bti .single x
  · exact valid_reads real bti .double x

private theorem valid_run (real : Type) [SailReal real] (bti : Bool) (fmt : Format) (x : Fields) (s : State)
    (hb : featureAt s.regs .FEAT_BTI = bti) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    (valid real bti fmt x).run s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => execute real fmt (dst x) (src x))
        (BtiStep.bumpsState [{site}] s) := by
  rw [valid, BtiStep.run_bumps]
  let t := BtiStep.bumpsState [{site}] s
  have ht : t.regs = s.regs := BtiStep.bumpsState_regs _ _
  have ct : ReadyBtiStep.ExecutionConfig t.regs := by rwa [ht]
  exact (EodCases.eod_bind bti _ _ t (by rwa [ht]) ct.aarch64 ct.aa64el0
    (Sign.program_run real {neg} fmt (dst x) (src x) t ct)).symm

private theorem invalid_run (bti : Bool) (s : State) (hb : featureAt s.regs .FEAT_BTI = bti)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    (invalid bti).run s = (do __ArmCertEndOfDecode (); sailThrow (.Error_Undefined ()) : SailM Unit) s :=
  (EodCases.eod_bind bti _ _ s hb cfg.aarch64 cfg.aa64el0 rfl).symm

{proof}
noncomputable def spec : FormSpec form :=
  Sign.RealEndOfDecode.spec body ScalarFP.reads body_reads encode encode_mask encode_inj
    (fun w h _ => encode_onto w h) (by decide) rfl

theorem step : StepTheorem spec := Sign.RealEndOfDecode.spec_step decode_eq

private theorem body_effects (real : Type) [SailReal real] (bti : Bool) (x : Fields) :
    EffectsOf (body real bti x) := by
  have accepted (fmt : Format) : EffectsOf (valid real bti fmt x) :=
    .bumps _ (Sign.eod_effects bti (Sign.program_effects real {neg} fmt (dst x) (src x)))
  have rejected : EffectsOf (invalid bti) := Sign.eod_effects bti (.raise _)
  unfold body
  split
  · exact rejected
  · exact .test (accepted .half) rejected
  · exact accepted .single
  · exact accepted .double

private theorem case_effects (c : Case Fields) (hc : c ∈ spec.cases)
    (real : Type) [SailReal real] (x : Fields) : EffectsOf (c.prog real x) :=
  Sign.RealEndOfDecode.cases_effects body form.seeIndex body_effects c hc real x

noncomputable def effects : FormEffects spec where
  writes := writes
  writes_ok c hc real _ x := (case_effects c hc real x).writes
  calls := calls
  calls_ok c hc real _ x := (case_effects c hc real x).calls
  choices := choices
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
    definitions = emit("Fabs", "false") + emit("Fneg", "true")
    return f"""{HEADER}
import IsaWitness.Std.Decode.SimdSegments
import IsaWitness.Std.Forms.ScalarFP.SignValue

/-! Exact scalar FABS and FNEG. Generated by `tools/gen_scalar_fp_sign_forms.py`. -/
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

