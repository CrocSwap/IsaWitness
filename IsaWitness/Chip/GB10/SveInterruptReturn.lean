/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveStageOnePreempt
import all IsaWitness.Std.Arch.Exception.Internal.EntryIesb
import all IsaWitness.Std.Arch.Exception.Internal.Entry
public import IsaWitness.Chip.GB10.SvePollReceipt
public import IsaWitness.Chip.GB10.SveObservedNone
import all IsaWitness.Std.UserView.Frame.Internal.BttCycle
import all IsaWitness.Std.UserView.CycleBttAssemblyDefs
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Exception.SvcDecode IsaWitness.Chip
set_option autoImplicit false
open IsaWitness.Std.Cycle IsaWitness.Std.UserView.Btt IsaWitness.Std.Exception.Iesb

open IsaWitness.Std.Exception

/-- The preemption vector and saved PC use the actual final exception level.
EntryQ.Reads accounts for target VBAR and branch-address processing. -/
theorem gb10_sve_interrupt_return {real : Type} [SailReal real]
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor} {w : BitVec 32}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (absent : cycleA64Word s = none) :
    final.regs.PSTATE.EL ≠ EL0 ∧ BttNotReset final.regs ∧
    final.regs.bank_BitVec_64 (elrOf final.regs.PSTATE.EL) = s.regs._PC ∧
    ∃ (rec : ExceptionRecord) (off : Int) (cls : ExceptionClass) (q : EntryQ) (d : EntryDraws),
      (cls = .irq ∨ cls = .fiq ∨ cls = .serror) ∧
      cls = ExceptionClass.ofException rec.exceptype ∧
      q.Reads final.regs.PSTATE.EL rec off s ∧ final.regs._PC = q.pc ∧
      final.regs.bank_BitVec_64 (spsrOf final.regs.PSTATE.EL) = entrySpsr q rec d ∧
      Exception.reportsFar rec.exceptype = false := by
  obtain ⟨ne,reset,el,rec,off,cls,kind,eq,_,target,receipt,far,_⟩ :=
    gb10_sve_stage_one_preempt H matched aligned view ok absent
  obtain ⟨q,d,reads,saved,ps,_,pc,_⟩ := receipt
  refine ⟨ne,reset,?_,rec,off,cls,q,d,kind,eq,?_,pc,?_,far⟩ <;> rw [target] <;> assumption

end IsaWitness.Chip.GB10
end
