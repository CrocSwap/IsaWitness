/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Arch.Exception.Internal.EntryIesb
public section
namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions IsaWitness.Std
set_option autoImplicit false

/-- An SVE or floating-point access check entered an exception at the
current instruction. The routed floating-point trap can be uncategorized. -/
@[expose] def SveAccessReceipt (regs : Regs) (z : State) : Prop :=
  ∃ (target : BitVec 2) (record : ExceptionRecord) (before : State),
    before.regs = regs ∧
    (record.exceptype = .Exception_SVEAccessTrap ∨
      record.exceptype = .Exception_AdvSIMDFPAccessTrap ∨
      (target = EL2 ∧ record.exceptype = .Exception_Uncategorized)) ∧
    record.pavalid = false ∧ target ≠ EL0 ∧ z.regs.PSTATE.EL = target ∧
    AArch64_TakeException target record regs._PC 0 before =
      .error (.User (.Error_ExceptionTaken ())) z ∧
    Exception.Iesb.Receipt Exception.Iesb.entrySub target record regs._PC 0 before z

end IsaWitness.Chip.GB10
end
