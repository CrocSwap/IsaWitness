/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Arch.Interface.Exception.Iesb
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.AbortSyndromeRuns

@[expose] public noncomputable section
namespace IsaWitness.Std.SveV1
open Sail ArmFull ArmFull.Functions Exception
set_option autoImplicit false

def SveAccessReceipt (regs : Regs) (z : State) : Prop :=
  ∃ (target : BitVec 2) (record : ExceptionRecord) (before : State),
    before.regs = regs ∧
    (record.exceptype = .Exception_SVEAccessTrap ∨
      record.exceptype = .Exception_AdvSIMDFPAccessTrap ∨
      (target = EL2 ∧ record.exceptype = .Exception_Uncategorized)) ∧
    record.pavalid = false ∧ target ≠ EL0 ∧ z.regs.PSTATE.EL = target ∧
    AArch64_TakeException target record regs._PC 0 before =
      .error (.User (.Error_ExceptionTaken ())) z ∧
    Exception.Iesb.Receipt Exception.Iesb.entrySub target record regs._PC 0 before z

def SveGateReceipt (regs : Regs) (z : State) : Prop :=
  SveAccessReceipt regs z ∨
  ∃ (el : BitVec 2) (record : ExceptionRecord) (before : State),
    before.regs = regs ∧ (el = 1#2 ∨ el = 2#2) ∧
    record.exceptype = .Exception_BranchTarget ∧
    Exception.Iesb.Receipt Exception.Iesb.entrySub el record regs._PC 0 before z

def SveAbortTrace (va : BitVec 64) (acc : AccessDescriptor) (r : Regs)
    (final : State) : Prop :=
  ∃ (fault : FaultRecord) (s hook recorded : State) (record : ExceptionRecord) (target : BitVec 2),
    s.regs = r ∧ TranslationFaultShape fault ∧ fault.access = acc ∧
    AArch64_Abort va fault s = .error (.User (.Error_ExceptionTaken ())) final ∧
    hook.regs = r ∧ take_exception (some fault) hook = .ok () recorded ∧
    record.exceptype = .Exception_DataAbort ∧ (target = EL1 ∨ target = EL2) ∧
    AArch64_TakeException target record r._PC 0 recorded =
      .error (.User (.Error_ExceptionTaken ())) final ∧
    final.regs.PSTATE.EL = target ∧ Iesb.Receipt Iesb.entrySub target record r._PC 0 recorded final

end IsaWitness.Std.SveV1
