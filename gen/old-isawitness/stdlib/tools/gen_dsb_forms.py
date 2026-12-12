#!/usr/bin/env python3
# Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
"""Generate the exact DSB and DSB nXS form witnesses."""

from argparse import ArgumentParser
from pathlib import Path

from gen_reg_data import Field, HEADER, STD, encoding, inventory, register_binding
from gen_system_forms import BRANCH_EXC_SYS
from module_header import module_renderer

OUTPUT = STD / "Forms/System/DsbForms.lean"
FORM = "dsb_aarch64_instrs_system_barriers_dsb"
lean_module_source = module_renderer(
    "encode_inj", "encode_mask", "encode_onto", "exec", "body", "undefinedExit", "domain",
    "aliasOf", "parameters",
)


def generate():
    fields = (Field("crm", 8, 4),)
    args = ((5, 2, None), (8, 4, "crm"))
    mask, value, see = inventory(FORM)
    nxs_form = FORM + "_nxs"
    nxs_fields = (Field("imm2", 10, 2),)
    nxs_mask, nxs_value, nxs_see = inventory(nxs_form)
    return lean_module_source(f"""{HEADER}
import IsaWitness.Std.Decode.FixedBits
import IsaWitness.Std.Forms.System.DsbBody
import IsaWitness.Std.Kit.EodCases
import IsaWitness.Std.Kit.FeatureGate
import IsaWitness.Std.UserView.EffectsAuto

/-! Exact DSB options, nXS feature check, pre-EOD draws and barrier effects. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.Register
open IsaWitness.Std.Decode
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.System

namespace Dsb

{encoding(FORM, mask, value, fields)}
{register_binding("decode_" + FORM, see, mask, value, fields, args, dispatcher_source=BRANCH_EXC_SYS)}
private def domain (crm : BitVec 4) : MBReqDomain :=
  match BitVec.setWidth 2 (Sail.BitVec.extractLsb crm 3 2) with
  | 0b00 => .MBReqDomain_OuterShareable
  | 0b01 => .MBReqDomain_Nonshareable
  | 0b10 => .MBReqDomain_InnerShareable
  | _ => .MBReqDomain_FullSystem

private def parameters (crm : BitVec 4) : MBReqDomain × MBReqTypes :=
  match BitVec.setWidth 2 (Sail.BitVec.extractLsb crm 1 0) with
  | 0b00 => (.MBReqDomain_FullSystem, .MBReqTypes_All)
  | 0b01 => (domain crm, .MBReqTypes_Reads)
  | 0b10 => (domain crm, .MBReqTypes_Writes)
  | _ => (domain crm, .MBReqTypes_All)

private def aliasOf (crm : BitVec 4) : DSBAlias :=
  match crm with
  | 0b0000 => .DSBAlias_SSBB
  | 0b0100 => .DSBAlias_PSSBB
  | _ => .DSBAlias_DSB

private noncomputable def model (x : Fields) : SailM Unit :=
  execute_aarch64_instrs_system_barriers_dsb (aliasOf x.crm) (parameters x.crm).1 false (parameters x.crm).2

private def exec : BtiStep.ExecSpec Fields where
  prog x := DsbBody.prog (aliasOf x.crm) (parameters x.crm).1 false (parameters x.crm).2
  reads := DsbBody.reads
  prog_reads _ := DsbBody.prog_reads _ _ _ _
  bti_reads _ h := List.mem_append_right _ h

private theorem exec_eq : ReadyBtiStep.ExecEq model exec := by
  intro _ s ready
  exact (DsbBody.prog_run _ _ _ _ s ready).symm

private theorem decode_eq : RangedBtiStep.DecodeEq encode model form [4098, 4099, 4100] := by
  intro real _ x pc s ready
  rw [(binding x).dispatch real pc s (BtiStep.ready_see form s ready)]
  simp only [decode_dsb_aarch64_instrs_system_barriers_dsb, aliasOf, parameters, domain, model,
    Sail.BitVec.castWidth_eq, Sail.BitVec.extractLsb, BitVec.extractLsb, Nat.reduceSub, Nat.reduceAdd,
    BtiStep.bumpsState, List.foldl, bumpState, bind, EStateM.bind, PreSail.occLabel,
    modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, pure, EStateM.pure,
    get, getThe, MonadStateOf.get, EStateM.get]
  rfl

noncomputable def spec : FormSpec form :=
  BtiStep.spec exec [4098, 4099, 4100] encode encode_mask encode_inj
    (fun w hw _ => encode_onto w hw) (by decide) rfl

theorem step : StepTheorem spec := ReadyBtiStep.spec_step decode_eq exec_eq

noncomputable def effects : FormEffects spec where
  writes := [.bInt .SEE]
  writes_ok := by effects_cases
  calls := [.branchTargetException, .barrier, .failDsbTransaction]
  calls_ok := by effects_cases
  choices := []
  choices_ok := by effects_cases
  raises := false
  raises_ok := by intro _; effects_cases

noncomputable def witness : FormWitness form := ⟨spec, step, effects⟩

#isaw_lint spec
#print axioms step
end Dsb

namespace DsbNxs

{encoding(nxs_form, nxs_mask, nxs_value, nxs_fields)}
{register_binding("decode_" + nxs_form, nxs_see, nxs_mask, nxs_value, nxs_fields, ((10, 2, "imm2"),), dispatcher_source=BRANCH_EXC_SYS)}
private def domain (imm2 : BitVec 2) : MBReqDomain :=
  match imm2 with
  | 0b00 => .MBReqDomain_OuterShareable
  | 0b01 => .MBReqDomain_Nonshareable
  | 0b10 => .MBReqDomain_InnerShareable
  | _ => .MBReqDomain_FullSystem

private def undefinedExit : Prog := .raise (fun _ => .Error_Undefined ())

private def body (bti : Bool) (x : Fields) : Prog :=
  .test (fun s => featureAt s.regs .FEAT_XS)
    (.bump 4101 (EodCases.eodW bti (DsbBody.prog .DSBAlias_DSB (domain x.imm2) true .MBReqTypes_All)))
    (EodCases.eodW bti undefinedExit)

private theorem body_reads (bti : Bool) (x : Fields) : (body bti x).Reads DsbBody.reads := by
  have eodRead : ∀ l ∈ BtiStep.btiReads, l ∈ DsbBody.reads := fun _ h => List.mem_append_right _ h
  exact .test (fun _ _ agree => FeatureGate.feature_agree .FEAT_XS agree (by decide))
    (.bump (EodCases.eodW_reads eodRead _ (DsbBody.prog_reads _ _ _ _)))
    (EodCases.eodW_reads eodRead _ (.raise (fun _ _ _ => rfl)))

private theorem decode_eq : EodCases.DecodeEq form encode body [] := by
  intro bti real _ x pc s ready hb
  rw [(binding x).dispatch real pc s (BtiStep.ready_see form s ready)]
  let pre : State := {{ s with regs := Register.SEE.set form.seeIndex s.regs }}
  change decode_dsb_aarch64_instrs_system_barriers_dsb_nxs x.imm2 pre = (body bti x).run pre
  cases hf : featureAt pre.regs .FEAT_XS
  · simp only [decode_dsb_aarch64_instrs_system_barriers_dsb_nxs, HaveFeatXS, feature_run, hf, bind,
      EStateM.bind, Bool.not_false, ↓reduceIte, body, Prog.run_test, Bool.false_eq_true]
    exact EodCases.eod_bind bti (sailThrow (.Error_Undefined ())) undefinedExit pre hb
      ready.aarch64 ready.aa64el0 rfl
  · let atEod := bumpState 4101 pre
    have cfg : ReadyBtiStep.ExecutionConfig atEod.regs := ReadyBtiStep.preparedConfig ready form.seeIndex [4101]
    simp only [decode_dsb_aarch64_instrs_system_barriers_dsb_nxs, HaveFeatXS, feature_run, hf, bind,
      EStateM.bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte, body, Prog.run_test, Prog.run_bump,
      occLabel_run, undefined_MBReqDomain, internal_pick_at, PreSail.internal_pick_at, PreSail.chooseAt,
      get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure]
    exact EodCases.eod_bind bti _ _ atEod hb cfg.aarch64 cfg.aa64el0
      (DsbBody.prog_run .DSBAlias_DSB (domain x.imm2) true .MBReqTypes_All atEod cfg).symm

noncomputable def spec : FormSpec form :=
  EodCases.spec body [] DsbBody.reads (by exact body_reads) encode encode_mask encode_inj
    (fun w hw _ => encode_onto w hw) (by decide) rfl

theorem step : StepTheorem spec := EodCases.spec_step decode_eq

noncomputable def effects : FormEffects spec where
  writes := [.bInt .SEE]
  writes_ok := by effects_cases
  calls := [.branchTargetException, .barrier, .failDsbTransaction]
  calls_ok := by effects_cases
  choices := []
  choices_ok := by effects_cases
  raises := true
  raises_ok impossible := Bool.noConfusion impossible

noncomputable def witness : FormWitness form := ⟨spec, step, effects⟩

#isaw_lint spec
#print axioms step
end DsbNxs
end IsaWitness.Std.Forms.System
""")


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
