#!/usr/bin/env python3
# Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
"""Generate the exact SYSP decoder and 128-bit dispatch witness."""

from argparse import ArgumentParser
from pathlib import Path

from gen_reg_data import Field, HEADER, STD
from gen_system_complete import ENCODING_HELPERS
from gen_system_immediate import emit_binding
from module_header import module_renderer

OUTPUT = STD / "Forms/System/Sysp.lean"
FORM = "sysp_aarch64_instrs_system_sysops_128"
lean_module_source = module_renderer(*ENCODING_HELPERS, "fullBody", "finish", "undefinedExit",
                                      "oddPair", "pairRegister", "access", "dispatch")


def generate():
    fields = (Field("rt", 0, 5), Field("op2", 5, 3), Field("crm", 8, 4),
              Field("crn", 12, 4), Field("op1", 16, 3))
    decoder = tuple((field.low, field.width, field.name) for field in fields) + ((21, 1, None),)
    source = f"""{HEADER}
import IsaWitness.Std.Decode.FixedBits
import IsaWitness.Std.Forms.System.Core
import IsaWitness.Std.UserView.EffectsAuto
import IsaWitness.Std.Kit.EodCases
import IsaWitness.Std.Kit.FeatureGate

/-! Exact paired system access, preserving the feature and register-pair checks. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.Register
open IsaWitness.Std.Decode
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.System.Sysp

{emit_binding(FORM, fields, decoder)}
private def oddPair (rt : BitVec 5) : Bool :=
  (BitVec.setWidth 1 (BitVec.join1 [BitVec.access rt 0]) == 1#1) && (rt != 31#5)

private theorem oddPair_eq (rt : BitVec 5) :
    oddPair rt = ((BitVec.setWidth 1 (BitVec.join1 [BitVec.access rt 0]) == 1#1) && (rt != 31#5)) := rfl

private def pairRegister (rt : BitVec 5) : Nat :=
  let t : Int := rt.toNat
  Sail.Int.toNatChecked (if t == 31 then 31 else t +i 1)

private def access (x : Fields) : Call Unit :=
  .sys (.accessCheck 1#2 x.op1 x.crn x.crm x.op2 x.rt 0#1)

private def dispatch (x : Fields) : Call Unit :=
  .sys (.instr128 1 (Sail.Int.toNatChecked x.op1.toNat) (Sail.Int.toNatChecked x.crn.toNat)
    (Sail.Int.toNatChecked x.crm.toNat) (Sail.Int.toNatChecked x.op2.toNat)
    (Sail.Int.toNatChecked x.rt.toNat) (pairRegister x.rt))

private def finish (x : Fields) : Prog := (beforeCall access (callBody dispatch)).prog x

private noncomputable def modelFinish (x : Fields) : SailM Unit := do
  (access x).run
  (dispatch x).run

private theorem finish_run (x : Fields) (s : State) : (finish x).run s = modelFinish x s := by
  unfold finish modelFinish
  rw [beforeCall_run]
  have dispatchRun (t : State) : ((callBody dispatch).prog x).run t = (dispatch x).run t :=
    callBody_run dispatch x t
  simp only [bind, EStateM.bind, dispatchRun]

private def undefinedExit : Prog := .raise (fun _ => .Error_Undefined ())

def reads : List Loc := .field .FeatureImpl :: BtiStep.btiReads

private def fullBody (bti : Bool) (x : Fields) : Prog :=
  .test (fun s => featureAt s.regs .FEAT_SYSINSTR128)
    (EodCases.eodW bti (if oddPair x.rt then undefinedExit else finish x))
    (EodCases.eodW bti undefinedExit)

private theorem fullBody_reads (bti : Bool) (x : Fields) : (fullBody bti x).Reads reads := by
  have eodRead : ∀ l ∈ BtiStep.btiReads, l ∈ reads := fun _ h => List.mem_cons_of_mem _ h
  have undefReads : undefinedExit.Reads reads := .raise (fun _ _ _ => rfl)
  have finishReads : (finish x).Reads reads :=
    .call (fun _ _ _ => rfl) (fun _ => .call (fun _ _ _ => rfl) (fun _ => .done))
  unfold fullBody
  have selectedReads : (if oddPair x.rt then undefinedExit else finish x).Reads reads := by
    cases h : oddPair x.rt
    · simpa only [h, Bool.false_eq_true, ↓reduceIte] using finishReads
    · simpa only [h, ↓reduceIte] using undefReads
  exact .test (fun _ _ agree => FeatureGate.feature_agree .FEAT_SYSINSTR128 agree (by decide))
    (EodCases.eodW_reads eodRead _ selectedReads) (EodCases.eodW_reads eodRead _ undefReads)

private theorem fullDecodeEq : EodCases.DecodeEq form encode fullBody [] := by
  intro bti real _ x pc s ready hb
  rw [(binding x).dispatch real pc s (BtiStep.ready_see form s ready)]
  let pre : State := {{ s with regs := Register.SEE.set form.seeIndex s.regs }}
  change decode_{FORM} x.rt x.op2 x.crm x.crn x.op1 0#1 pre = (fullBody bti x).run pre
  cases hf : featureAt pre.regs .FEAT_SYSINSTR128
  · simp only [decode_{FORM}, HaveSysInstr128, feature_run, hf, bind, EStateM.bind,
      Bool.not_false, ↓reduceIte, fullBody, Prog.run_test, Bool.false_eq_true]
    exact EodCases.eod_bind bti (sailThrow (.Error_Undefined ())) undefinedExit pre
      hb ready.aarch64 ready.aa64el0 rfl
  · cases hp : oddPair x.rt
    · simp only [decode_{FORM}, HaveSysInstr128, feature_run, hf, bind, EStateM.bind,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, fullBody, Prog.run_test, ← oddPair_eq, hp]
      exact EodCases.eod_bind bti (modelFinish x) (finish x) pre
        hb ready.aarch64 ready.aa64el0 (finish_run x pre).symm
    · simp only [decode_{FORM}, HaveSysInstr128, feature_run, hf, bind, EStateM.bind,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, fullBody, Prog.run_test, ← oddPair_eq, hp]
      exact EodCases.eod_bind bti (sailThrow (.Error_Undefined ())) undefinedExit pre
        hb ready.aarch64 ready.aa64el0 rfl

noncomputable def fullSpec : FormSpec form :=
  EodCases.spec fullBody [] reads (by exact fullBody_reads) encode encode_mask encode_inj
    (fun w hw _ => encode_onto w hw) (by decide) rfl

theorem fullStep : StepTheorem fullSpec := EodCases.spec_step fullDecodeEq

noncomputable def fullEffects : FormEffects fullSpec where
  writes := [.bInt .SEE]
  writes_ok := by effects_cases
  calls := [.branchTargetException, .sys, .sysInstr128]
  calls_ok := by effects_cases
  choices := []
  choices_ok := by effects_cases
  raises := true
  raises_ok impossible := Bool.noConfusion impossible

noncomputable def fullWitness : FormWitness form := ⟨fullSpec, fullStep, fullEffects⟩

#isaw_lint fullSpec
#print axioms fullStep
end IsaWitness.Std.Forms.System.Sysp
"""
    return lean_module_source(source)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=OUTPUT)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    source = generate()
    if args.check:
        assert args.output.read_text() == source, args.output
    else:
        args.output.write_text(source)


if __name__ == "__main__":
    main()
