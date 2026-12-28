/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.SvcOnly.SystemReg
public import IsaWitness.Release.SvcOnly.SystemDc
public import IsaWitness.Cycle.Export.S3SysCallsSub

@[expose] public section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Release.Export.FormInventory IsaWitness.Release.Export.InstructionFacts
open IsaWitness.Release.Export.Faults
open IsaWitness.ModelIface.Model
namespace IsaWitness.Release.Export.SvcOnly
set_option autoImplicit false
set_option maxHeartbeats 1200000
local instance : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
private theorem field_of_scope {W : Footprint} {r u : State} (hi : ExecInvW W r u)
    {field : PSTATEField}
    (hQ : field ∈ [PSTATEField.PSTATEField_SSBS, .PSTATEField_DIT, .PSTATEField_TCO,
      .PSTATEField_DAIFSet, .PSTATEField_DAIFClr] ∨ featureAt u.regs .FEAT_SME = true) :
    field ∈ [PSTATEField.PSTATEField_SSBS, .PSTATEField_DIT, .PSTATEField_TCO,
      .PSTATEField_DAIFSet, .PSTATEField_DAIFClr] := by
  rcases hQ with h | h
  · exact h
  · have hNoSme : featureAt u.regs .FEAT_SME = false := hi.1.1.2.1.1.1.2.2.2.1
    rw [hNoSme] at h; cases h

private theorem cpsr_ok {field : PSTATEField} (operand : BitVec 4)
    (hf : field ∈ [PSTATEField.PSTATEField_SSBS, .PSTATEField_DIT, .PSTATEField_TCO,
      .PSTATEField_DAIFSet, .PSTATEField_DAIFClr]) (u : State) :
    ∃ v t, execute_aarch64_instrs_system_register_cpsr field operand u = .ok v t := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩


theorem systemOps {W : Footprint} {x u : State} (gap : GapCtx fullInventory W x)
    (cfg : CfgScope x) (op : SysOp) (hi : ExecInvW W x u) (hq : ErrorCallQ u (.sys op)) :
    callPost W x u (.sys op) := by
  have sc := IsaWitness.ModelIface.Step.Export.S3SysCallsSub.facts
  have weak : ∀ v, ExecInvW W x v → ExecW x v := fun _ h => h.1.1
  cases op with
  | accessCheck op0 op1 crn crm op2 rt dir =>
    refine ⟨fun _ => ?_, fun h => h.elim⟩
    have hc := IsaWitness.ModelIface.ModelFacts.Kit.SysTableCore.Facts.checkSystemAccess_off
      op0 op1 crn crm op2 rt dir u hi.1.1.2.1.1.2.1
    change RunOK2 _ _ _ (AArch64_CheckSystemAccess op0 op1 crn crm op2 rt dir u)
    rw [hc]
    exact hi
  | writePState field operand =>
    refine ⟨fun h => absurd trivial h, fun _ => ?_⟩
    have hf := field_of_scope hi (field := field) hq.scope
    have res := s3V2Leaves_of_remaining.sys_writePState_runOK2 field operand hi (.inl hf)
    obtain ⟨v, t, ok⟩ := cpsr_ok operand hf u
    change (Call.sys (.writePState field operand)).run u = .ok v t at ok
    rw [ok] at res ⊢
    exact res
  | read a b c d e t =>
    exact ⟨fun h => absurd trivial h, fun _ => sysRead_nonSvc gap cfg hi a b c d e t hq⟩
  | write a b c d e t =>
    exact ⟨fun h => absurd trivial h, fun _ => sysWrite_nonSvc gap cfg hi a b c d e t hq⟩
  | instr a b c d e t =>
    exact ⟨fun _ => instr_nonSvc gap hi a b c d e t hq, fun h => h.elim⟩
  | instrR a b c d e t =>
    have ho : SysScope (.instrR a b c d e t) := hq.scope
    exact ⟨fun _ => systemStepOK (sc.instrR_step weak trap024_nonSvc
      (fun _ hv ne => absurd hv.1.1.1.1.user.el0 ne) (SysErrorCalls.gcsDisabled gap)
      a b c d e t ho.2.2 u hi), fun h => h.elim⟩
  | read128 a b c d e t t2 =>
    have ho : SysImpOut a c := hq.scope
    exact ⟨fun _ => systemStepOK (sc.read128_step weak trap024_nonSvc
      a b c d e t t2 ho u hi), fun h => h.elim⟩
  | write128 a b c d e t t2 =>
    have ho : SysImpOut a c := hq.scope
    exact ⟨fun _ => systemStepOK (sc.write128_step weak trap024_nonSvc
      a b c d e t t2 ho u hi), fun h => h.elim⟩
  | instr128 a b c d e t t2 =>
    have ho : SysImpOut a c := hq.scope
    exact ⟨fun _ => systemStepOK (sc.instr128_step weak trap024_nonSvc
      a b c d e t t2 ho u hi), fun h => h.elim⟩

end IsaWitness.Release.Export.SvcOnly
