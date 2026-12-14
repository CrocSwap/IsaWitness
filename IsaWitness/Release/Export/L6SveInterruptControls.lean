/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.SveV1.M
public import IsaWitness.ModelIface.Arch.Export.L6EntryCuts
public import IsaWitness.Cycle.Export.SveV1.C
import IsaWitness.ModelIface.Step.Export.S3Undef
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Arch.Export.S3Interrupt
import IsaWitness.ModelIface.Arch.Export.EntryIesbObserved
public import IsaWitness.Release.Export.L6SpAlignProjection
public import IsaWitness.Release.Export.SveV1.P.Outcome
public import IsaWitness.ModelIface.Step.Export.SveV1.C
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Arch.Export.S3TakeExcSveSme
import IsaWitness.ModelIface.Arch.Export.S4
import IsaWitness.ModelIface.Core.Export.ModelFacts

public section
open Sail ArmFull ArmFull.Functions
namespace IsaWitness.Std.SveV1
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.Regime IsaWitness.Std.SimdAccess
attribute [local instance] stepSupplier
set_option autoImplicit false

open IsaWitness.Chip IsaWitness.Chip.GB10
variable {s t : State}

theorem interruptControls {c : Translate.Cfg} {acc : AccessDescriptor} {req : InterruptReq}
    (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (taken : TakePendingInterrupts req s = .error (.User (.Error_ExceptionTaken ())) t) :
    ∃ (before : State) (el : BitVec 2) (rec : ExceptionRecord) (off : Int),
      Iesb.EntryCtx el before ∧ CatchQuiet before ∧
      AArch64_TakeException el rec s.regs._PC off before =
        .error (.User (.Error_ExceptionTaken ())) t ∧
      before.regs._Z = s.regs._Z ∧ before.events = s.events ∧
      CycleSynchronousEntryConfig before.regs ∧ before.regs.PSTATE.EL = EL0 ∧
      SimdLength.lengthAt before.regs = 128 := by
  obtain ⟨live, nmi, tme, ras⟩ := H.interruptCfg matched
  obtain ⟨entry, el, rec, off, ctx, quiet, run, frame, log⟩ :=
    IsaWitness.ModelIface.Arch.S3Interrupt.takePending_frame H.execReady.1.user
      H.ready.cfg.debugOff live nmi tme ras taken
  refine ⟨entry, el, rec, off, ctx, quiet, run, ?_⟩
  rcases frame with eq | ⟨_, eq⟩ <;> rw [eq] <;>
    exact ⟨rfl, log, H.syncCfg, H.execReady.1.user.el0, matchedLength matched⟩

end IsaWitness.Std.SveV1
