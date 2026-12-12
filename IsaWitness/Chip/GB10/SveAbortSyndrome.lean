/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bBiFinishTrace
public import IsaWitness.Chip.GB10.Ld1bBiFinishAbortTrace
import all IsaWitness.Std.Arch.Exception.Internal.EntryIesb
import all IsaWitness.Std.Arch.Exception.Internal.Entry
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Exception
set_option autoImplicit false

/-- The actual data-abort entry supplies the syndrome written to the
target ESR and the instruction PC saved to the same level's ELR. -/
theorem sve_abort_syndrome {va : BitVec 64} {a : AccessDescriptor} {r : Regs} {z : State}
    (trace : SveAbortTrace va a r z) :
    let el := z.regs.PSTATE.EL
    (el = EL1 ∨ el = EL2) ∧ z.regs.bank_BitVec_64 (elrOf el) = r._PC ∧
    ∃ (before : State) (rec : ExceptionRecord) (q : EntryQ),
      rec.exceptype = .Exception_DataAbort ∧ before.regs = r ∧
      AArch64_TakeException el rec r._PC 0 before = .error (.User (.Error_ExceptionTaken ())) z ∧
      q.Reads el rec 0 before ∧ z.regs.bank_BitVec_64 (esrOf el) = esrValue q rec := by
  obtain ⟨_,_,hook,before,rec,el,_,_,_,_,same,log,kind,levels,actual,target,receipt⟩ := trace
  obtain ⟨q,_,reads,saved,_,_,_,report,_⟩ := receipt
  have regs : before.regs = hook.regs := by cases log; rfl
  have reported : reports rec = true := by simp only [reports,kind]; rfl
  dsimp only
  rw [target]
  exact ⟨levels,saved,before,rec,q,kind,regs.trans same,actual,reads,report reported⟩

theorem sve_byte_syndrome {vl : Nat} {u z : State}
    (fault : (∃ x, Ld1bRegistry.AbortTrace x vl u z) ∨ (∃ x, St1bBiFault x vl u z)) :
    let el := z.regs.PSTATE.EL
    (el = EL1 ∨ el = EL2) ∧ z.regs.bank_BitVec_64 (elrOf el) = u.regs._PC ∧
    ∃ (before : State) (rec : ExceptionRecord) (q : EntryQ),
      rec.exceptype = .Exception_DataAbort ∧ before.regs = u.regs ∧
      AArch64_TakeException el rec u.regs._PC 0 before = .error (.User (.Error_ExceptionTaken ())) z ∧
      q.Reads el rec 0 before ∧ z.regs.bank_BitVec_64 (esrOf el) = esrValue q rec := by
  rcases fault with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,trace⟩ |
    ⟨_,_,_,_,vr,_,_,_,_,_,_,_,_,_,_,_,_,trace⟩
  · exact sve_abort_syndrome trace
  · rw [vr] at trace
    exact sve_abort_syndrome trace

end IsaWitness.Chip.GB10
end
