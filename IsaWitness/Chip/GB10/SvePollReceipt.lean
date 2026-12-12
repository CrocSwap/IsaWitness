/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveFetchHyp
public import IsaWitness.Chip.GB10.Discharge
public import IsaWitness.Std.Cycle.Proof.S3PartInterrupt
import all IsaWitness.Std.Cycle.Proof.S3PartInterrupt
import all IsaWitness.Std.Cycle.Proof.S3InterruptTransport
import all IsaWitness.Std.Cycle.Proof.S3Parts
import all IsaWitness.Chip.GB10.CycleInterruptNoME
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Cycle.Internal.CycleNoME
import all IsaWitness.Std.UserView.Fetch.Internal.CycleFetchWord
import all IsaWitness.Std.UserView.Entry.Internal.CycleInterruptNoME
import all IsaWitness.Std.UserView.Entry.Internal.CycleEntryNoME
import all IsaWitness.Std.Cycle.Proof.PilotAddImm
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.UserView IsaWitness.Std.Exception
set_option autoImplicit false

/-- Class, target EL and transported entry receipt for a poll that preempts
the instruction. The receipt accounts for virtual SError clearing VSE. -/
theorem gb10_sve_poll_receipt {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {req : InterruptReq} (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (taken : TakePendingInterrupts req s = .error (.User (.Error_ExceptionTaken ())) t) :
    ∃ (el : BitVec 2) (rec : ExceptionRecord) (off : Int) (cls : ExceptionClass),
      (cls = .irq ∨ cls = .fiq ∨ cls = .serror) ∧
      cls = ExceptionClass.ofException rec.exceptype ∧
      (el = 1#2 ∨ el = 2#2 ∨ el = 3#2) ∧
      t.regs.PSTATE.EL = el ∧
      Iesb.Receipt { Iesb.entrySub with spe := Iesb.entrySub.spe ++ [.bBitVec_64 .HCR_EL2] }
        el rec s.regs._PC off s t ∧
      Exception.reportsFar rec.exceptype = false ∧
      (Register._EDSCR.get t.regs).extractLsb' 0 6 ∈ ([1#6, 2#6] : List (BitVec 6)) := by
  have phase := (cycleExecReady_iff s).2 ⟨userReadyCycle_to_stepReady H.ready H.hnoReset,H.nonSecure⟩
  have cfg : CycleInterruptEntryConfig s.regs :=
    ⟨H.syncCfg.1,featureAt_of_commonFeature (matchesChip_of_full matched) (by decide),
      H.syncCfg.2.1,featureAt_of_commonFeature (matchesChip_of_full matched) (by decide)⟩
  rcases takePendingInterrupts_transported s req phase cfg (edscrOk_of_off H.ready.cfg.debugOff) with
    ⟨_,skip,_⟩ | ⟨u,el,rec,off,cls,hit,receipt⟩
  · rw [taken] at skip
    cases skip
  · rw [taken] at hit
    cases hit
    exact ⟨el,rec,off,cls,receipt⟩

end IsaWitness.Chip.GB10
end
