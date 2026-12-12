/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveGateReceipt
import all IsaWitness.Std.Arch.Exception.Internal.EntryIesb
import all IsaWitness.Std.Arch.Exception.Internal.Entry

public section
namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Exception
set_option autoImplicit false

/-- Access and branch-target exceptions save the PC of the faulting instruction
in the return register selected by the new exception level. -/
theorem sve_gate_return {r : Regs} {z : State} (gate : SveGateReceipt r z) :
    z.regs.PSTATE.EL ≠ EL0 ∧ z.regs.bank_BitVec_64 (elrOf z.regs.PSTATE.EL) = r._PC ∧
    ∃ (before : State) (rec : ExceptionRecord), before.regs = r ∧
      (rec.exceptype = .Exception_BranchTarget ∨ rec.exceptype = .Exception_SVEAccessTrap ∨
        rec.exceptype = .Exception_AdvSIMDFPAccessTrap ∨
        (z.regs.PSTATE.EL = EL2 ∧ rec.exceptype = .Exception_Uncategorized)) ∧
      Iesb.Receipt Iesb.entrySub z.regs.PSTATE.EL rec r._PC 0 before z := by
  rcases gate with ⟨el,rec,before,same,kind,_,ne,level,_,receipt⟩ |
    ⟨el,rec,before,same,levels,kind,receipt⟩
  · rw [level]
    refine ⟨ne,?_,before,rec,same,.inr kind,receipt⟩
    obtain ⟨_,_,_,saved,_⟩ := receipt
    exact saved
  · have copy := receipt
    obtain ⟨_,_,_,saved,_,ps,_⟩ := copy
    have level : z.regs.PSTATE.EL = el := by
      simp only [ps,entryPState,apply_ite ProcState.EL,ite_self]
    rw [level]
    refine ⟨?_,saved,before,rec,same,.inl kind,receipt⟩
    rcases levels with rfl | rfl <;> decide

end IsaWitness.Chip.GB10
end
