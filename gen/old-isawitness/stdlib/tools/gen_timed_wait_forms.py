#!/usr/bin/env python3
# Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
"""Generate the decoder bindings and full step witnesses for WFET and WFIT."""

from argparse import ArgumentParser
from pathlib import Path

from gen_reg_data import Field, HEADER, STD, encoding, inventory, register_binding
from gen_system_forms import BRANCH_EXC_SYS
from module_header import module_renderer

OUTPUT = STD / "Forms/System/TimedWaitForms.lean"
lean_module_source = module_renderer("encode_inj", "encode_mask", "encode_onto", "fullBody", "undefinedExit")
PRELUDE = """
import IsaWitness.Std.Decode.FixedBits
import IsaWitness.Std.Forms.System.TimedWaitBody
import IsaWitness.Std.UserView.EffectsAuto
import IsaWitness.Std.Kit.EodCases

/-! Exact timed WFx decoder and execution witnesses. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.Register
open IsaWitness.Std.Decode
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.System
"""


def emit(name, interrupt):
    mnemonic = name.lower()
    form = f"{mnemonic}_aarch64_instrs_system_sysinstwithreg_{mnemonic}"
    decoder = f"decode_{form}"
    execute = f"execute_aarch64_instrs_system_sysinstwithreg_{mnemonic}"
    mask, value, see = inventory(form)
    fields = (Field("rd", 0, 5),)
    args = ((0, 5, "rd"),)
    return f"""
namespace {name}

{encoding(form, mask, value, fields)}
{register_binding(decoder, see, mask, value, fields, args, dispatcher_source=BRANCH_EXC_SYS)}
private def undefinedExit : Prog := .raise (fun _ => .Error_Undefined ())

private def fullBody (bti : Bool) (x : Fields) : Prog :=
  .test (fun s => featureAt s.regs .FEAT_WFxT)
    (EodCases.eodW bti (TimedWaitBody.prog {interrupt} x.rd))
    (EodCases.eodW bti undefinedExit)

private theorem fullBody_reads (bti : Bool) (x : Fields) :
    (fullBody bti x).Reads TimedWaitBody.reads := by
  have btiRead : ∀ l ∈ BtiStep.btiReads, l ∈ TimedWaitBody.reads := by
    intro l h
    exact List.mem_append_left _ (List.mem_append_right _ h)
  exact .test (fun _ _ agree => FeatureGate.feature_agree .FEAT_WFxT agree (by decide))
    (EodCases.eodW_reads btiRead _ (TimedWaitBody.prog_reads _ _))
    (EodCases.eodW_reads btiRead _ (.raise (fun _ _ _ => rfl)))

private theorem fullDecodeEq : EodCases.DecodeEq form encode fullBody [] := by
  intro bti real _ x pc s ready hb
  rw [(binding x).dispatch real pc s (BtiStep.ready_see form s ready)]
  let pre : State := {{ s with regs := Register.SEE.set form.seeIndex s.regs }}
  change {decoder} x.rd pre = (fullBody bti x).run pre
  cases hf : featureAt pre.regs .FEAT_WFxT
  · simp only [{decoder}, HaveFeatWFxT, feature_run, hf, bind, EStateM.bind, Bool.not_false,
      ↓reduceIte, fullBody, Prog.run_test, Bool.false_eq_true]
    exact EodCases.eod_bind bti (sailThrow (.Error_Undefined ())) undefinedExit pre
      hb ready.aarch64 ready.aa64el0 rfl
  · simp only [{decoder}, HaveFeatWFxT, feature_run, hf, bind, EStateM.bind, Bool.not_true,
      ↓reduceIte, fullBody, Prog.run_test, Sail.Int.toNatChecked]
    exact EodCases.eod_bind bti ({execute} x.rd.toNat) (TimedWaitBody.prog {interrupt} x.rd) pre
      hb ready.aarch64 ready.aa64el0 (TimedWaitBody.prog_run {interrupt} x.rd pre).symm

noncomputable def fullSpec : FormSpec form :=
  EodCases.spec fullBody [] TimedWaitBody.reads (by exact fullBody_reads) encode encode_mask encode_inj
    (fun w hw _ => encode_onto w hw) (by decide) rfl

theorem fullStep : StepTheorem fullSpec := EodCases.spec_step fullDecodeEq

noncomputable def fullEffects : FormEffects fullSpec where
  writes := [.bInt .SEE]
  writes_ok := by effects_cases
  calls := [.branchTargetException, .timedWait]
  calls_ok := by effects_cases
  choices := [514]
  choices_ok := by effects_cases
  raises := true
  raises_ok impossible := Bool.noConfusion impossible

noncomputable def fullWitness : FormWitness form := ⟨fullSpec, fullStep, fullEffects⟩

#isaw_lint fullSpec
#print axioms fullStep

end {name}
"""


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=OUTPUT)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    source = lean_module_source(
        HEADER + PRELUDE + emit("Wfet", "false") + emit("Wfit", "true")
        + "\nend IsaWitness.Std.Forms.System\n"
    )
    if args.check:
        assert args.output.read_text() == source, args.output
    else:
        args.output.write_text(source)


if __name__ == "__main__":
    main()
