/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.System.Registers
public import IsaWitness.Std.Forms.System.Immediate
import all IsaWitness.Std.Forms.System.Registers
import all IsaWitness.Std.Forms.System.Immediate
import all IsaWitness.Std.Forms.System.Registers.Defs
import all IsaWitness.Std.Forms.System.Immediate.Defs

/-!
# Keyed witnesses for the EL0 user system registers and DC ZVA (decision 238)

`Mrs.keyedWitness`, `Msr.keyedWitness` and `Sys.keyedWitness` are the inventory witnesses of the three forms with
the user-register / DC ZVA selectors interpreted:
* `MRS` at a `UserSysReg` key (`TPIDR_EL0`, `TPIDRRO_EL0`, `NZCV`, `FPCR`, `FPSR`, `DCZID_EL0`) runs
  `Call.userSys (.read r t)`;
* `MSR` (register) at a writable `UserSysReg` key runs `Call.userSys (.write r t)`;
* `SYS` at the DC ZVA selector runs `Call.userSys (.dcZva t)`.
Every other selector keeps the full body (`Call.sys`), exactly as `fullWitness`. Each witness is built with
`EodCases.spec` over a body that branches on the selector, so `FormSpec.covers` and the witness fields come from the
same construction as `fullWitness`; the decode equation reuses the per-selector step proofs (`keyed_access`,
`selected_run`) and the full-body proofs.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.Register
set_option autoImplicit false

public section

namespace IsaWitness.Std.Forms.System

namespace Mrs

/-- `MRS` body: the keyed user-register read at a `UserSysReg` selector, the full body elsewhere. -/
def keyedBody (bti : Bool) (x : Fields) : Prog :=
  match userRegister (selector x) with
  | some r => EodCases.eodW bti ((execSpec r).prog x)
  | none => fullBody bti x

private theorem keyedBody_reads (b : Bool) (x : Fields) : (keyedBody b x).Reads BtiStep.btiReads := by
  unfold keyedBody
  split
  · exact EodCases.eodW_reads (fun _ h => h) b ((execSpec _).prog_reads x)
  · exact fullBody_reads b x

private theorem keyedDecodeEq : EodCases.DecodeEq form encode keyedBody [] := by
  intro b real _ x pc s ready hb
  rw [decode_eq real x pc s ready]
  let atDecode : State := { s with regs := Register.SEE.set form.seeIndex s.regs }
  unfold keyedBody
  split
  · rename_i r hr
    have selected := userRegister_selector hr
    have execRun : (access x >>= fun _ => execute x) atDecode = ((execSpec r).prog x).run atDecode := by
      rw [show ((execSpec r).prog x).run atDecode = (r.access x.rt true) atDecode from callBody_run _ _ _]
      rw [keyed_access r x selected]
    exact EodCases.eod_bind b _ _ atDecode hb ready.aarch64 ready.aa64el0 execRun
  · exact EodCases.eod_bind b (do access x; execute x) (fullExec.prog x) atDecode
      hb ready.aarch64 ready.aa64el0 (fullExec_run x atDecode).symm

@[expose] noncomputable def keyedSpec : FormSpec form :=
  EodCases.spec keyedBody [] BtiStep.btiReads (by exact keyedBody_reads) encode encode_mask encode_inj
    (fun w hw _ => encode_onto w hw) (by decide) rfl

theorem keyedStep : StepTheorem keyedSpec := EodCases.spec_step keyedDecodeEq

@[expose] noncomputable def keyedEffects : FormEffects keyedSpec where
  writes := [.bInt .SEE]
  writes_ok := by effects_cases
  calls := [.branchTargetException, .sys, .userSys]
  calls_ok := by effects_cases
  choices := []
  choices_ok := by effects_cases
  raises := false
  raises_ok := by intro _; effects_cases

/-- **Keyed `MRS` witness** (decision 238). -/
@[expose] noncomputable def keyedWitness : FormWitness form :=
  ⟨keyedSpec, keyedStep, keyedEffects⟩

#isaw_lint keyedSpec
end Mrs

namespace Msr

/-- `MSR` (register) body: the keyed user-register write at a writable `UserSysReg` selector, the full body
elsewhere (read-only keys such as `TPIDRRO_EL0` and `DCZID_EL0` keep the model's trapping path). -/
def keyedBody (bti : Bool) (x : Fields) : Prog :=
  match userRegister (selector x) with
  | some r => if r.writable then EodCases.eodW bti ((execSpec r).prog x) else fullBody bti x
  | none => fullBody bti x

private theorem keyedBody_reads (b : Bool) (x : Fields) : (keyedBody b x).Reads BtiStep.btiReads := by
  unfold keyedBody
  split
  · split
    · exact EodCases.eodW_reads (fun _ h => h) b ((execSpec _).prog_reads x)
    · exact fullBody_reads b x
  · exact fullBody_reads b x

private theorem keyedDecodeEq : EodCases.DecodeEq form encode keyedBody [] := by
  intro b real _ x pc s ready hb
  rw [decode_eq real x pc s ready]
  let atDecode : State := { s with regs := Register.SEE.set form.seeIndex s.regs }
  have full : EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => (do access x; execute x : SailM Unit)) atDecode =
      (fullBody b x).run atDecode :=
    EodCases.eod_bind b (do access x; execute x) (fullExec.prog x) atDecode
      hb ready.aarch64 ready.aa64el0 (fullExec_run x atDecode).symm
  unfold keyedBody
  split
  · rename_i r hr
    split
    · have selected := userRegister_selector hr
      have execRun : (access x >>= fun _ => execute x) atDecode = ((execSpec r).prog x).run atDecode := by
        rw [show ((execSpec r).prog x).run atDecode = (r.access x.rt false) atDecode from callBody_run _ _ _]
        rw [keyed_access r x selected]
      exact EodCases.eod_bind b _ _ atDecode hb ready.aarch64 ready.aa64el0 execRun
    · exact full
  · exact full

@[expose] noncomputable def keyedSpec : FormSpec form :=
  EodCases.spec keyedBody [] BtiStep.btiReads (by exact keyedBody_reads) encode encode_mask encode_inj
    (fun w hw _ => encode_onto w hw) (by decide) rfl

theorem keyedStep : StepTheorem keyedSpec := EodCases.spec_step keyedDecodeEq

@[expose] noncomputable def keyedEffects : FormEffects keyedSpec where
  writes := [.bInt .SEE]
  writes_ok := by effects_cases
  calls := [.branchTargetException, .sys, .userSys]
  calls_ok := by effects_cases
  choices := []
  choices_ok := by effects_cases
  raises := false
  raises_ok := by intro _; effects_cases

/-- **Keyed `MSR` (register) witness** (decision 238). -/
@[expose] noncomputable def keyedWitness : FormWitness form :=
  ⟨keyedSpec, keyedStep, keyedEffects⟩

#isaw_lint keyedSpec
end Msr

namespace Sys

/-- `SYS` body: DC ZVA at its selector, the full body elsewhere. -/
def keyedBody (bti : Bool) (x : Fields) : Prog :=
  if x.op1 = 3#3 ∧ x.crn = 7#4 ∧ x.crm = 4#4 ∧ x.op2 = 1#3 then EodCases.eodW bti (dcZvaBody.prog x)
  else fullBody bti x

private theorem keyedBody_reads (b : Bool) (x : Fields) : (keyedBody b x).Reads BtiStep.btiReads := by
  unfold keyedBody
  split
  · exact EodCases.eodW_reads (fun _ h => h) b (dcZvaBody.prog_reads x)
  · exact fullBody_reads b x

private theorem keyedDecodeEq : EodCases.DecodeEq form encode keyedBody [] := by
  intro b real _ x pc s ready hb
  rw [decode_eq real x pc s (BtiStep.ready_see form s ready)]
  let atDecode : State := { s with regs := Register.SEE.set form.seeIndex s.regs }
  unfold keyedBody
  split
  · rename_i hz
    exact EodCases.eod_bind b _ _ atDecode hb ready.aarch64 ready.aa64el0 (selected_run x hz atDecode)
  · unfold body
    exact EodCases.eod_bind b (do access x; execute x) (fullExec.prog x) atDecode
      hb ready.aarch64 ready.aa64el0 (fullExec_run x atDecode).symm

@[expose] noncomputable def keyedSpec : FormSpec form :=
  EodCases.spec keyedBody [] BtiStep.btiReads (by exact keyedBody_reads) encode encode_mask encode_inj
    (fun w hw _ => encode_onto w hw) (by decide) rfl

theorem keyedStep : StepTheorem keyedSpec := EodCases.spec_step keyedDecodeEq

@[expose] noncomputable def keyedEffects : FormEffects keyedSpec where
  writes := [.bInt .SEE]
  writes_ok := by effects_cases
  calls := [.branchTargetException, .sys, .userSys]
  calls_ok := by effects_cases
  choices := []
  choices_ok := by effects_cases
  raises := false
  raises_ok := by intro _; effects_cases

/-- **Keyed `SYS` witness** (decision 238): DC ZVA interpreted. -/
@[expose] noncomputable def keyedWitness : FormWitness form :=
  ⟨keyedSpec, keyedStep, keyedEffects⟩

#isaw_lint keyedSpec
end Sys

end IsaWitness.Std.Forms.System

end
