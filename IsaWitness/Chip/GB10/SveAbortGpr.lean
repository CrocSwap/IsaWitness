/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.Chip.GB10.SveEntryGprFrame
public import IsaWitness.Chip.GB10.St1bBiFinishTrace
public import IsaWitness.Chip.GB10.Ld1bBiFinishAbortTrace
public import IsaWitness.Chip.GB10.SveGateReturn
public import IsaWitness.Chip.GB10.SveAbortTrace
import all IsaWitness.Std.Arch.Exception.Internal.EntryIesb

public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Exception
set_option autoImplicit false

/-- Exception entry retains the GPR bank from the pre-fault register file, including
the case where the memory fault hook has appended an event. -/
theorem sve_trap_gpr {r : Regs} {z : State}
    (trap : SveGateReceipt r z ∨ ∃ va acc, SveAbortTrace va acc r z) :
    z.regs.gpr = r.gpr := by
  have entry : ∃ (before : State) (rec : ExceptionRecord), before.regs = r ∧
      Iesb.Receipt Iesb.entrySub z.regs.PSTATE.EL rec r._PC 0 before z := by
    rcases trap with gate | ⟨_,_,fault,_,hook,recorded,rec,el,_,_,_,_,same,log,_,_,_,level,receipt⟩
    · obtain ⟨_,_,before,rec,same,_,receipt⟩ := sve_gate_return gate
      exact ⟨before,rec,same,receipt⟩
    · have recordedRegs : recorded.regs = hook.regs := by cases log; rfl
      rw [level]
      exact ⟨recorded,rec,recordedRegs.trans same,receipt⟩
  obtain ⟨before,rec,same,receipt⟩ := entry
  rw [sve_entry_gpr receipt,same]

theorem sve_byte_gpr {vl : Nat} {u z : State}
    (fault : (∃ x, Ld1bRegistry.AbortTrace x vl u z) ∨ (∃ x, St1bBiFault x vl u z)) :
    z.regs.gpr = u.regs.gpr := by
  rcases fault with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,trace⟩ |
    ⟨_,_,_,_,vr,_,_,_,_,_,_,_,_,_,_,_,_,trace⟩
  · exact sve_trap_gpr (.inr ⟨_,_,trace⟩)
  · rw [vr] at trace
    exact sve_trap_gpr (.inr ⟨_,_,trace⟩)
end IsaWitness.Chip.GB10
end
