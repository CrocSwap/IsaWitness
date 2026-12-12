/- SPDX-License-Identifier: Apache-2.0 -/
module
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

/-- A readable word missing from the observer was preempted. Its
interrupt receipt relates the initial state to the actual top-level final
state, with the interrupted PC as the return address. -/
theorem gb10_sve_stage_one_preempt {real : Type} [SailReal real]
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor} {w : BitVec 32}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (absent : cycleA64Word s = none) :
    final.regs.PSTATE.EL ≠ EL0 ∧ BttNotReset final.regs ∧
    ∃ (el : BitVec 2) (rec : ExceptionRecord) (off : Int) (cls : ExceptionClass),
      (cls = .irq ∨ cls = .fiq ∨ cls = .serror) ∧
      cls = ExceptionClass.ofException rec.exceptype ∧
      (el = 1#2 ∨ el = 2#2 ∨ el = 3#2) ∧
      final.regs.PSTATE.EL = el ∧
      Exception.Iesb.Receipt { Exception.Iesb.entrySub with spe := Exception.Iesb.entrySub.spe ++ [.bBitVec_64 .HCR_EL2] }
        el rec s.regs._PC off s final ∧
      Exception.reportsFar rec.exceptype = false ∧
      (Register._EDSCR.get final.regs).extractLsb' 0 6 ∈ ([1#6, 2#6] : List (BitVec 6)) := by
  obtain ⟨req,t,draw,taken,actual⟩ :=
    (gb10_sve_observed_none (real := real) H matched aligned view).1 absent
  rw [ok] at actual
  cases actual
  have kept := toKeeps (tpiK req) s H.hnoReset
  rw [taken] at kept
  have receipt := gb10_sve_poll_receipt H matched taken
  refine ⟨?_,kept,receipt⟩
  obtain ⟨el,_,_,_,_,_,levels,target,_⟩ := receipt
  rw [target]
  rcases levels with rfl | rfl | rfl <;> decide

end IsaWitness.Chip.GB10
end
