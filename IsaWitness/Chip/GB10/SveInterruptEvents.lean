/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveStageOnePreempt
public import IsaWitness.Std.Cycle.Proof.IrqNoDataV3
import IsaWitness.Std.Cycle.Proof.FetchNoDataV3
import IsaWitness.Std.Cycle.Proof.S3CycleEvents
import IsaWitness.Std.UserView.Leak.Internal.Leak.OrderedCutV3Defs
import IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.EntryEvents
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

open Leak Exception.SvcDecode

theorem sve_poll_events {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {req : InterruptReq} (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (taken : TakePendingInterrupts req s = .error (.User (.Error_ExceptionTaken ())) t) :
    EventsPrefix s t ∧ NoSveData s t ∧ dataVATraceV3 (eventDelta s t) = [] := by
  have phase := (cycleExecReady_iff s).2 ⟨userReadyCycle_to_stepReady H.ready H.hnoReset,H.nonSecure⟩
  have cfg : CycleInterruptEntryConfig s.regs :=
    ⟨H.syncCfg.1,featureAt_of_commonFeature (matchesChip_of_full matched) (by decide),
      H.syncCfg.2.1,featureAt_of_commonFeature (matchesChip_of_full matched) (by decide)⟩
  exact takePending_noDataV3 phase cfg taken

/-- A preempted cycle with a readable instruction issues no data accesses. -/
theorem gb10_sve_interrupt_events {real : Type} [SailReal real]
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor} {w : BitVec 32}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (absent : cycleA64Word s = none) :
    EventsPrefix s final ∧ NoSveData s final ∧ dataVATraceV3 (eventDelta s final) = [] := by
  obtain ⟨req,t,draw,taken,actual⟩ :=
    (gb10_sve_observed_none (real := real) H matched aligned view).1 absent
  rw [ok] at actual
  cases actual
  exact sve_poll_events H matched taken

end IsaWitness.Chip.GB10
end
