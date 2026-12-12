/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveGateReturn
public import IsaWitness.Chip.GB10.SveAbortTrace
import all IsaWitness.Std.Arch.Exception.Internal.EntryIesb

public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Exception
set_option autoImplicit false

/-- Exception entry retains NZCV from the pre-fault register file, including
the case where the memory fault hook has appended an event. -/
theorem sve_trap_flags {r : Regs} {z : State}
    (trap : SveGateReceipt r z ∨ ∃ va acc, SveAbortTrace va acc r z) :
    z.regs.PSTATE.N = r.PSTATE.N ∧ z.regs.PSTATE.Z = r.PSTATE.Z ∧
    z.regs.PSTATE.C = r.PSTATE.C ∧ z.regs.PSTATE.V = r.PSTATE.V := by
  have entry : ∃ (before : State) (rec : ExceptionRecord), before.regs = r ∧
      Iesb.Receipt Iesb.entrySub z.regs.PSTATE.EL rec r._PC 0 before z := by
    rcases trap with gate | ⟨_,_,fault,_,hook,recorded,rec,el,_,_,_,_,same,log,_,_,_,level,receipt⟩
    · obtain ⟨_,_,before,rec,same,_,receipt⟩ := sve_gate_return gate
      exact ⟨before,rec,same,receipt⟩
    · have recordedRegs : recorded.regs = hook.regs := by cases log; rfl
      rw [level]
      exact ⟨recorded,rec,recordedRegs.trans same,receipt⟩
  obtain ⟨before,rec,same,_,_,_,_,_,ps,_⟩ := entry
  rw [ps,same]
  exact ⟨rfl,rfl,rfl,rfl⟩

end IsaWitness.Chip.GB10
end
