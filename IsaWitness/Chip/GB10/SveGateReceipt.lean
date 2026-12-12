/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveAccessReceipt
public section
namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions IsaWitness.Std

/-- A taken exception before execution has either an access-check
receipt or a branch-target entry with the same instruction address. -/
@[expose] def SveGateReceipt (regs : Regs) (z : State) : Prop :=
  SveAccessReceipt regs z ∨
  ∃ (el : BitVec 2) (record : ExceptionRecord) (before : State),
    before.regs = regs ∧ (el = 1#2 ∨ el = 2#2) ∧
    record.exceptype = .Exception_BranchTarget ∧
    Exception.Iesb.Receipt Exception.Iesb.entrySub el record regs._PC 0 before z

end IsaWitness.Chip.GB10
end
