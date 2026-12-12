/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.HintErrorCalls
public import IsaWitness.Std.Cycle.Proof.S3UserSysCallsT
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenArmPS
import all IsaWitness.Std.Cycle.Proof.S3TakenQ
import all IsaWitness.Std.Cycle.Proof.S3WithWriteV2
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2

/-!
# Error calls of the PSTATE writes (burn-5, pipeline A40 system ErrorCalls)

`MSR <pstatefield>, #imm` (`Call.sys (.writePState ..)`, `Call.userSys (.msrImm ..)`) is terminal. Under the scope
clause the field is SSBS, DIT, TCO, DAIFSet or DAIFClr (`FEAT_SME` is off at an execution state). Each of these is
a pure PSTATE read-modify-write, and the access check is a no-op without TME, so the call always returns.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

private theorem field_of_scope {W : Footprint} {r u : State} (hi : ExecInvP W r u) {field : PSTATEField}
    (hQ : field ∈ [PSTATEField.PSTATEField_SSBS, .PSTATEField_DIT, .PSTATEField_TCO, .PSTATEField_DAIFSet,
      .PSTATEField_DAIFClr] ∨ featureAt u.regs .FEAT_SME = true) :
    field ∈ [PSTATEField.PSTATEField_SSBS, .PSTATEField_DIT, .PSTATEField_TCO, .PSTATEField_DAIFSet,
      .PSTATEField_DAIFClr] := by
  rcases hQ with h | h
  · exact h
  · rw [SysGen.noSME_of_execW hi.1.1.1] at h; cases h

private theorem cpsr_ok {field : PSTATEField} (operand : BitVec 4)
    (hf : field ∈ [PSTATEField.PSTATEField_SSBS, .PSTATEField_DIT, .PSTATEField_TCO, .PSTATEField_DAIFSet,
      .PSTATEField_DAIFClr]) (u : State) :
    ∃ v t, execute_aarch64_instrs_system_register_cpsr field operand u = .ok v t := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩

theorem writePState_errorOK {W : Footprint} {r u : State} (field : PSTATEField) (operand : BitVec 4)
    (hi : ExecInvP W r u) (hq : ErrorCallQ u (.sys (.writePState field operand))) :
    RunOK2 (fun _ => True) (fun v => projRegs v = projRegs r) (TakenRegs r)
      ((Call.sys (.writePState field operand)).run u) := by
  have hQ : PartTakenQ u (.sys (.writePState field operand)) := hq.scope
  exact runOK2_true_of_ok (cpsr_ok operand (field_of_scope hi hQ) u)

theorem msrImm_errorOK {W : Footprint} {r u : State} (op1 : BitVec 3) (crm : BitVec 4) (op2 : BitVec 3)
    (field : PSTATEField) (operand : BitVec 4)
    (hi : ExecInvP W r u) (hq : ErrorCallQ u (.userSys (.msrImm op1 crm op2 field operand))) :
    RunOK2 (fun _ => True) (fun v => projRegs v = projRegs r) (TakenRegs r)
      ((Call.userSys (.msrImm op1 crm op2 field operand)).run u) := by
  have hQ : PartTakenQ u (.userSys (.msrImm op1 crm op2 field operand)) := hq.scope
  obtain ⟨v, t, e⟩ := cpsr_ok operand (field_of_scope hi hQ) u
  refine runOK2_true_of_ok ⟨v, t, ?_⟩
  show (do AArch64_CheckSystemAccess 0#2 op1 4#4 crm op2 31#5 0#1
           execute_aarch64_instrs_system_register_cpsr field operand : SailM Unit) u = _
  simp only [bind, EStateM.bind, checkSystemAccess_run hi.1]
  exact e

end
end IsaWitness.Std.Cycle.Proof
