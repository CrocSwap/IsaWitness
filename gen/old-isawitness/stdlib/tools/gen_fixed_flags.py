#!/usr/bin/env python3
# Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
"""Generate exact CFINV, AXFLAG and XAFLAG form witnesses."""
from argparse import ArgumentParser

from gen_reg_data import HEADER, MODEL, STD, inventory, register_binding

KINDS = (
    ("Cfinv", "FEAT_FlagM", "HaveFlagManipulateExt", None,
     "{ r.PSTATE with C := Complement.complement r.PSTATE.C }"),
    ("Axflag", "FEAT_FlagM2", "HaveFlagFormatExt", None,
     "{ r.PSTATE with N := 0#1, Z := r.PSTATE.Z ||| r.PSTATE.V,"
     "        C := r.PSTATE.C &&& Complement.complement r.PSTATE.V, V := 0#1 }"),
    ("Xaflag", "FEAT_FlagM2", "HaveFlagFormatExt", 703,
     "{ r.PSTATE with N := Complement.complement r.PSTATE.C &&& Complement.complement r.PSTATE.Z,"
     "        Z := r.PSTATE.Z &&& r.PSTATE.C, C := r.PSTATE.C ||| r.PSTATE.Z,"
     "        V := Complement.complement r.PSTATE.C &&& r.PSTATE.Z }"),
)


def form_source(name, feature, gate, floor, flags, dispatcher):
    form = f"{name.lower()}_aarch64_instrs_integer_flags_{name.lower()}"
    mask, word, see = inventory(form, floor=floor)
    decode = f"decode_{form}"
    exec_model = f"execute_aarch64_instrs_integer_flags_{name.lower()}"
    selected = f"""  have matchWord : (encode x == {word:#x}#32) = true := by
    change ({word:#x}#32 == {word:#x}#32) = true
    decide
"""
    binding = register_binding(decode, see, mask, word, (), ((8, 4, None),),
                               floor=floor, extra_setup=selected, extra_facts=("matchWord",), dispatcher_source=(dispatcher, "__DecodeA64_BranchExcSys"))
    constructor = "BtiStep.spec" if floor is None else "RangedBtiStep.spec"
    step = "FeatureGate.step" if floor is None else "RangedBtiStep.spec_step"
    readiness = "(BtiStep.ready_see form s ready)"
    floor_arg = ""
    if floor is not None:
        readiness = f"skipped {readiness}"
        floor_arg = f" {floor}"
    prior = "" if floor is None else f"""  have skipped : (Register.SEE.get s.regs <b {floor}) = false :=
    decide_eq_false (Int.not_lt.mpr (ready.seeGe {floor} rfl))
"""
    crm = (word >> 8) & 15
    return f"""namespace {name}

abbrev form : Form := .«{form}»

abbrev Fields := Unit

def encode (_ : Fields) : BitVec 32 := {word:#x}#32

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  change {word:#x}#32 &&& {mask:#x}#32 = {word:#x}#32
  decide

theorem encode_inj : Function.Injective encode := fun _ _ _ => Subsingleton.elim _ _

theorem encode_onto (word : BitVec 32) (h : word &&& form.mask = form.value) :
    ∃ x, encode x = word := by
  change word &&& BitVec.allOnes 32 = {word:#x}#32 at h
  refine ⟨(), ?_⟩
  simpa only [encode, BitVec.and_allOnes] using h.symm

{binding}
def write (r : Regs) : Regs :=
  {{ r with PSTATE := {flags} }}

theorem write_frame : Footprint.Frames [.nzcv] write := by
  intro r
  simp [Footprint.restore, Loc.copy, write]

theorem write_agree (r u : Regs) (h : Agree (.nzcv :: BtiStep.btiReads) r u) :
    Agree [.nzcv] (write r) (write u) := by
  have flags := congrArg Regs.PSTATE (h .nzcv (List.Mem.head _))
  have hn := congrArg ProcState.N flags
  have hz := congrArg ProcState.Z flags
  have hc := congrArg ProcState.C flags
  have hv := congrArg ProcState.V flags
  change r.PSTATE.N = u.PSTATE.N at hn
  change r.PSTATE.Z = u.PSTATE.Z at hz
  change r.PSTATE.C = u.PSTATE.C at hc
  change r.PSTATE.V = u.PSTATE.V at hv
  intro reg hreg
  simp only [List.mem_singleton] at hreg
  subst reg
  simp [Loc.copy, write, hn, hz, hc, hv]

def base : BtiStep.ExecSpec Unit where
  prog _ := .setRegs (fun _ => write) [.nzcv] (fun _ => write_frame) .done
  reads := .nzcv :: BtiStep.btiReads
  prog_reads _ := .setRegs (fun _ _ r u _ h => write_agree r u h) .done
  bti_reads _ h := List.mem_cons_of_mem _ h

abbrev exec : BtiStep.ExecSpec Unit := FeatureProgram.wrap .{feature} base

private noncomputable def body : Unit → SailM Unit :=
  FeatureProgram.body .{feature} {exec_model}

private theorem raw_eq : BtiStep.ExecEq {exec_model} base := by
  intro x s _
  simp only [base, Prog.run_setRegs, Prog.run_done, {exec_model},
    bind, EStateM.bind, PreSail.readReg_apply, PreSail.writeReg_apply,
    Register.PSTATE_get, Register.PSTATE_set, write] <;> rfl

private theorem decode_eq : RangedBtiStep.DecodeEq encode body form [] := by
  intro real _ x pc s ready
{prior}  rw [(binding x).dispatch real pc s {readiness}]
  let st : State := {{ s with regs := Register.SEE.set {see} s.regs }}
  change {decode} {crm}#4 st =
    EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => body x) st
  cases x
  unfold body FeatureProgram.body
  rw [← FeatureGate.move_after_end _ st _ _ ready.aarch64 ready.aa64el0]
  cases hb : featureAt st.regs .{feature} <;>
    simp only [{decode}, {gate}, feature_run, bind, EStateM.bind, hb,
      Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

noncomputable def spec : FormSpec form :=
  {constructor} exec [] encode encode_mask encode_inj
    (fun w h _ => encode_onto w h){floor_arg} (by decide) rfl

theorem step : StepTheorem spec := {step} decode_eq (FeatureProgram.exec_eq .{feature} raw_eq)

noncomputable def effects : FormEffects spec where
  writes := [.nzcv, .bInt Bank_Int.SEE]
  writes_ok := by effects_cases
  calls := [.branchTargetException]
  calls_ok := by effects_cases
  choices := []
  choices_ok := by effects_cases
  raises := true
  raises_ok impossible := Bool.noConfusion impossible

noncomputable def witness : FormWitness form := ⟨spec, step, effects⟩

#isaw_lint spec
#print axioms step
#print axioms witness

end {name}
"""


def main():
    parser = ArgumentParser(description="Generate the fixed-word integer flag forms.")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    output = STD / "Forms/FlagManipulate/Fixed.lean"
    dispatcher = MODEL.with_name("M1553.lean")
    src = f"""{HEADER}
module
public import IsaWitness.Std.Decode.FixedBits
public import IsaWitness.Std.Kit.FeatureProgram
public import IsaWitness.Std.UserView.EffectsAuto

@[expose] public section

/-! The fixed-word flag operations CFINV, AXFLAG and XAFLAG. Generated by tools/gen_fixed_flags.py. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Decode IsaWitness.Std.UserView
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096

namespace IsaWitness.Std.Forms.FlagManipulate
{''.join(form_source(*kind, dispatcher) for kind in KINDS)}
end IsaWitness.Std.Forms.FlagManipulate
end
"""
    if args.check:
        if output.read_text() != src:
            raise SystemExit(f"Stale generated file: {output}")
    else:
        output.write_text(src)


if __name__ == '__main__':
    main()
