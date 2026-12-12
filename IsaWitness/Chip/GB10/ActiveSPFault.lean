/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Fetch.Internal.FetchBacking
public import IsaWitness.Std.UserView.Entry.Internal.SynchronousEntry
import all IsaWitness.Std.Arch.Exception.Internal.EntryLiveness
public import IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Fetch.Internal.Fetch
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import IsaWitness.Std.UserView.Cycle.Internal.CycleEntryEpilogue
import IsaWitness.Std.UserView.Cycle.Internal.CycleFrameBase
import IsaWitness.Std.Arch.Exception.Internal.EntryIesbObserved
import all IsaWitness.Std.UserView.Fetch.Internal.FetchEntryLiveness
import all IsaWitness.Std.UserView.Entry.Internal.SynchronousEntry
import IsaWitness.Std.Arch.Exception.Internal.AbortHandoff
import IsaWitness.Std.Arch.Exception.Internal.EntryInterruptRoutes
import IsaWitness.Std.UserView.Decode.Handoff.Internal.BtiEntryCtx
import IsaWitness.Std.Arch.Exception.Internal.TranslateFault
public import IsaWitness.Std.UserView.Entry.Internal.CycleEntryNoME
import all IsaWitness.Std.UserView.Entry.Internal.CycleEntryNoME
public import IsaWitness.Std.Cycle.Proof.S3Parts
import all IsaWitness.Std.Cycle.Proof.S3Parts
import IsaWitness.Std.Cycle.Kit.Receipt.Internal.Transport
import IsaWitness.Std.Cycle.Proof.EntrySyncEnd
import IsaWitness.Std.Cycle.Proof.S3Interrupt
import IsaWitness.Std.Arch.Exception.SpAlignEntry

public import IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
public import IsaWitness.Std.Cycle.Proof.S3SpAlign
import IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.EntryEvents

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Mem IsaWitness.Std.Regime
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Exception.Drive
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
namespace IsaWitness.Chip.GB10.ActiveSP
set_option autoImplicit false
set_option maxRecDepth 16000
public section

theorem fault (s : IsaWitness.Std.State) (inv : ExecInvW [] s s) :
    ∃ t, AArch64_SPAlignmentFault () s = .error (.User (.Error_ExceptionTaken ())) t ∧
      ExceptionOutcomeFrom [] .alignment s t ∧ t.events = s.events := by
  obtain ⟨phase, ⟨controls, enc⟩, kernel, _⟩ := inv.1.1
  obtain ⟨t, taken, outcome, _⟩ := spAlignmentFault_entry s phase controls kernel
    (thisInstrA64_iff.1 enc)
  change AArch64_SPAlignmentFault () s = _ at taken
  refine ⟨t, taken, outcome, ?_⟩
  obtain ⟨step, security⟩ := (cycleExecReady_iff s).1 phase
  obtain ⟨action, entry, ⟨rec, kind, _, _, noPa, hact⟩, same, runEq⟩ :=
    spAlignmentFault_handoff_with_record s step.user.el0 step.user.noAArch32Above.2.2
  let target := undefTarget (el2Enabled s).1 ((Register.HCR_EL2.get s.regs).getLsbD 27)
  have ctx := branchTargetEntry_ctx s entry same step.user step.off security.1 controls.2.1
  have quiet := catchQuiet_of_off s entry step.off same
  rw [runEq, hact] at taken
  exact (takeException_events target rec s.regs._PC 0 entry t ctx quiet
    (.Error_ExceptionTaken ()) taken).trans same.2.2.2

end
end IsaWitness.Chip.GB10.ActiveSP
