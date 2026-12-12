/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveTakenBank
public import IsaWitness.Chip.GB10.SveTakenEnd
public import IsaWitness.Chip.GB10.SveAbortSyndrome
public import IsaWitness.Chip.GB10.SveEndMemory
import all IsaWitness.Std.Arch.Exception.Internal.EntryIesb
import all IsaWitness.Std.Arch.Exception.Internal.Entry
import all IsaWitness.Std.Cycle.OutcomeDefs
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.UserView
set_option autoImplicit false

/-- The vector PC, reported syndrome and saved status all refer to
the same data-abort record and survive the taken cycle epilogue. -/
theorem sve_abort_end_syndrome {va : BitVec 64} {a : AccessDescriptor} {r : Regs} {z final : State}
    (trace : SveAbortTrace va a r z)
    (phase : CycleEpilogueReady z) (branch : z.regs.__BranchTaken = true)
    (done : userEnd z = .ok () final) :
    let el := final.regs.PSTATE.EL
    (el = EL1 ∨ el = EL2) ∧ final.mem = z.mem ∧
    final.regs.bank_BitVec_64 (elrOf el) = r._PC ∧
    ∃ (before : State) (rec : ExceptionRecord) (q : EntryQ) (d : EntryDraws),
      rec.exceptype = .Exception_DataAbort ∧ before.regs = r ∧
      AArch64_TakeException el rec r._PC 0 before = .error (.User (.Error_ExceptionTaken ())) z ∧
      q.Reads el rec 0 before ∧ final.regs._PC = q.pc ∧
      final.regs.bank_BitVec_64 (esrOf el) = esrValue q rec ∧
      final.regs.bank_BitVec_64 (spsrOf el) = entrySpsr q rec d := by
  obtain ⟨_,_,hook,before,rec,el,_,_,_,_,same,log,kind,levels,actual,target,receipt⟩ := trace
  obtain ⟨q,d,reads,saved,status,_,pc,report,_⟩ := receipt
  have regs : before.regs = hook.regs := by cases log; rfl
  have reported : reports rec = true := by simp only [reports,kind]; rfl
  obtain ⟨endPC,endEL,_⟩ := sve_taken_end phase branch done
  have bank := sve_taken_bank phase branch done
  dsimp only
  rw [bank,endEL,target,endPC]
  exact ⟨levels,(sve_end_memory phase done).1,saved,before,rec,q,d,kind,
    regs.trans same,actual,reads,pc,report reported,status⟩

end IsaWitness.Chip.GB10
end
