/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bBiFinishTrace
public import IsaWitness.Chip.GB10.Ld1bBiFinishAbortTrace
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
set_option autoImplicit false

theorem sve_abort_return {addr : BitVec 64} {a : AccessDescriptor} {r : Regs} {z : State}
    (trace : SveAbortTrace addr a r z) :
    (z.regs.PSTATE.EL = EL1 ∨ z.regs.PSTATE.EL = EL2) ∧
    z.regs.bank_BitVec_64 (Exception.elrOf z.regs.PSTATE.EL) = r._PC := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,levels,_,el,receipt⟩ := trace
  obtain ⟨_,_,_,saved,_⟩ := receipt
  rw [el]
  exact ⟨levels,saved⟩

/-- The decoder saves the faulting instruction PC for either byte operation,
independently of the earlier active lanes and of the subsequent epilogue. -/
theorem sve_byte_return {vl : Nat} {u z : State}
    (fault : (∃ x, Ld1bRegistry.AbortTrace x vl u z) ∨ (∃ x, St1bBiFault x vl u z)) :
    (z.regs.PSTATE.EL = EL1 ∨ z.regs.PSTATE.EL = EL2) ∧
    z.regs.bank_BitVec_64 (Exception.elrOf z.regs.PSTATE.EL) = u.regs._PC := by
  rcases fault with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,trace⟩ |
    ⟨_,_,_,_,vr,_,_,_,_,_,_,_,_,_,_,_,_,trace⟩
  · exact sve_abort_return trace
  · rw [vr] at trace
    exact sve_abort_return trace
end IsaWitness.Chip.GB10
end
