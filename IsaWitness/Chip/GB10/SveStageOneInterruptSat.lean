/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveInterruptHyp
public import IsaWitness.Chip.GB10.SveInterruptCheck
public import IsaWitness.Chip.GB10.SveInterruptView
public import IsaWitness.Chip.GB10.SveObservedNone
public import IsaWitness.Chip.GB10.SvePollReceipt
import all IsaWitness.Std.UserView.Fetch.Internal.CycleFetchWord
import all IsaWitness.Std.Cycle.OutcomeDefs

public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Exception.SvcDecode IsaWitness.Chip
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Exception SveWordExample
set_option autoImplicit false

/-- The CNTB word is mapped, but pending interrupt entry preempts the instruction. -/
theorem sve_stage_one_interrupt_sat {real : Type} [SailReal real] :
    ∃ s c acc req t, SveFetchHyp s c acc ∧ MatchesChipFull gb10 s.regs ∧
      fetchWord? s s.regs._PC = some 0x0420e3e6#32 ∧ cycleA64Word s = none ∧
      cycleDraws s = .ok req s ∧
      TakePendingInterrupts req s = .error (.User (.Error_ExceptionTaken ())) t ∧
      (__TopLevel (real := real) () : SailM Unit) s = .ok () t ∧
      ∃ (el : BitVec 2) (rec : ExceptionRecord) (off : Int) (cls : ExceptionClass),
      (cls = .irq ∨ cls = .fiq ∨ cls = .serror) ∧
      cls = ExceptionClass.ofException rec.exceptype ∧
      (el = 1#2 ∨ el = 2#2 ∨ el = 3#2) ∧
      t.regs.PSTATE.EL = el ∧
      Iesb.Receipt { Iesb.entrySub with spe := Iesb.entrySub.spe ++ [.bBitVec_64 .HCR_EL2] }
        el rec s.regs._PC off s t ∧
      Exception.reportsFar rec.exceptype = false ∧
      (Register._EDSCR.get t.regs).extractLsb' 0 6 ∈ ([1#6, 2#6] : List (BitVec 6)) := by
  obtain ⟨c,acc,H⟩ := irq_fetch
  obtain ⟨_,matched,mapped⟩ := irq_view
  obtain ⟨req,t,draw,skip | taken⟩ := gb10_sve_poll H matched
  · exact (irq_poll_not_false draw skip).elim
  exact ⟨irqState,c,acc,req,t,H,matched,mapped,sve_taken_no_word H draw taken,draw,taken,
    topLevel_eq_interruptEntry H.ready.cfg.debugOff draw taken,gb10_sve_poll_receipt H matched taken⟩

end IsaWitness.Chip.GB10
end
