/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleSErrorEntry
public import IsaWitness.ModelIface.Step.Decode.Handoff.Internal.TakeException
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.UndefEntry
public import IsaWitness.Arch.Interface.Exception.Drive
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.UndefEntry
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Abt
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Drive
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Entry
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Irq
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Svc
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Tools.Pilot.BitFieldSummary
public import IsaWitness.ModelIface.Core.Tools.Pilot.DemandedProjection
public import IsaWitness.ModelIface.Core.Tools.Pilot.Driver
public import IsaWitness.ModelIface.Core.Tools.Pilot.Driver.Defs
public import IsaWitness.ModelIface.Core.Tools.Pilot.ExceptLoop
public import IsaWitness.ModelIface.Core.Tools.Pilot.FiniteControl
public import IsaWitness.ModelIface.Core.Tools.Pilot.InvariantLoop
public import IsaWitness.ModelIface.Core.Tools.Pilot.Log
public import IsaWitness.ModelIface.Core.Tools.Pilot.LoopFrame
public import IsaWitness.ModelIface.Core.Tools.Pilot.ModelInterfaceGenerator
public import IsaWitness.ModelIface.Core.Tools.Pilot.PureInterface
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepCert
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepRuntime
public import IsaWitness.ModelIface.Core.Tools.Pilot.StructuredFacts
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.AbortHandoff
public import IsaWitness.ModelIface.Arch.Interface.Defs.Debug.Defs.OffStmt
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.OffStmt
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.AbortSyndromeRuns
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Walk
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Feat
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Walk
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Walk
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Det
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Draws
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Facts
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Run
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Wf
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Det
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Draws
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Endian
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Facts
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.TopFrame
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Internal.Props
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Run
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Wf
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Internal.Wf
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.WpDet
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.ObservationFrame.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.ObservationFrame
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.ObservationFrame.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.RmwFrame
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.SourceLoopFrames.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SourceLoopFrames
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SourceLoopFrames.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.SuccessFrame.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SuccessFrame
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SuccessFrame.Defs
public import IsaWitness.ModelIface.Core.Tools.FootprintFrame
public import IsaWitness.ModelIface.Core.Tools.NoReturn
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrameLeaves
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Closure.CS
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Closure.CSKeep
public import IsaWitness.ModelIface.Core.Interface.S1
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Tactic
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.UserView.LocAlg.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Comm
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Copy
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Comm.Field

import IsaWitness.ModelIface.Step.Cycle.Internal.CycleSError
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Regime

namespace IsaWitness.Std.UserView
set_option autoImplicit false

/-- An actual A64 entry cannot report SError, even when it takes a model-error outcome. -/
theorem noSError_of_a64ExceptionEntry (target : BitVec 2) (record : ExceptionRecord)
    (ret : BitVec 64) (offset : Int) (s : State) (nonReset : BttNotReset s.regs)
    (a64 : s.regs.PSTATE.nRW = 0#1) :
    AvoidsSErrorAt (AArch64_TakeException target record ret offset) s := by
  intro b t error
  have impossible := (Decode.takeException_user_eq target record ret offset s
    (.Error_SError b) t nonReset a64 error).1
  cases impossible

/-- Carry the mode and branch type through a source-proved exception handoff. -/
theorem noSError_of_a64ExceptionHandoff {action : SailM Unit} {s : State}
    (handoff : Lead action s (fun next => ∃ target record ret offset,
      next = AArch64_TakeException target record ret offset))
    (nonReset : BttNotReset s.regs) (a64 : s.regs.PSTATE.nRW = 0#1) :
    AvoidsSErrorAt action s := by
  obtain ⟨next, before, ⟨target, record, ret, offset, rfl⟩, frame, equation⟩ := handoff
  intro b t error
  rw [equation] at error
  exact noSError_of_a64ExceptionEntry target record ret offset before
    (by rw [frame.1]; exact nonReset) (by rw [frame.1]; exact a64) b t error

/-- The actual undefined-instruction entry uses the classified A64 entry path. -/
theorem a64Undef_noSError (s : State) (user : Debug.UserCtx s) (nonReset : BttNotReset s.regs) :
    AvoidsSErrorAt (AArch64_UndefinedFault ()) s := by
  have route := undefEntry s (el2Enabled s).1 ((Register.HCR_EL2.get s.regs).getLsbD 27)
    user.el0 (rq_el2Enabled s user.noAArch32Above.2.2) rfl
  obtain ⟨next, before, ⟨record, _, _, exactCall⟩, frame, equation⟩ := route
  refine noSError_of_a64ExceptionHandoff ?_ nonReset user.aarch64
  exact ⟨next, before, ⟨_, record, _, _, exactCall⟩, frame, equation⟩

/-- The actual cycle uses the checked Undefined handler. The remaining
exception-class exclusions belong to fetch, decode and pending interrupts. -/
theorem cycleTry_noSError_of_selected_decode {real : Type} [SailReal real]
    {P I Selected : State → Prop}
    (ready : LatchedCycleInv P I CycleEpilogueReady Selected)
    (pending : ∀ req t, P t → AvoidsSErrorAt (TakePendingInterrupts req) t)
    (fetch : ∀ t, P t → FetchScope t → fetchWord? t t.regs._PC = none →
      AvoidsSErrorAt (__FetchInstr t.regs._PC : SailM (__InstrEnc × BitVec 32)) t)
    (decode : ∀ t, I t → Selected t → ThisInstrA64 t.regs →
      AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get t.regs))
          t) :
    NoSErrorStep (real := real) P := by
  apply cycleTry_noSError_of_latched_cuts (real := real) ready pending
  apply userBody_noSError_of_selected_decode (real := real) ready fetch decode
  · intro enc word ex s phase incoming
    have live := ready.stepReady phase
    exact a64ExecHandler_noSError_of_undef enc word ex s live.user
      (a64Undef_noSError s live.user live.btt) incoming
  · exact fun _ h => h

/-- The actual cycle uses the checked Undefined handler. The remaining
exception-class exclusions belong to fetch, decode and pending interrupts. -/
theorem cycleTry_noSError_of_latched_decode {real : Type} [SailReal real] {P I : State → Prop}
    (ready : CycleInv P I CycleEpilogueReady)
    (pending : ∀ req t, P t → AvoidsSErrorAt (TakePendingInterrupts req) t)
    (fetch : ∀ t, P t → FetchScope t → fetchWord? t t.regs._PC = none →
      AvoidsSErrorAt (__FetchInstr t.regs._PC : SailM (__InstrEnc × BitVec 32)) t)
    (decode : ∀ t, I t → ThisInstrA64 t.regs →
      AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get t.regs))
          t) :
    NoSErrorStep (real := real) P :=
  cycleTry_noSError_of_selected_decode ready.atLatch pending fetch (fun t live _ => decode t live)

/-- The actual cycle uses the checked Undefined handler. The remaining
exception-class exclusions belong to fetch, decode and pending interrupts. -/
theorem cycleTry_noSError_of_phase_cuts {real : Type} [SailReal real] {P I : State → Prop}
    (ready : CycleInv P I CycleEpilogueReady)
    (pending : ∀ req t, P t → AvoidsSErrorAt (TakePendingInterrupts req) t)
    (fetch : ∀ t, P t → FetchScope t → fetchWord? t t.regs._PC = none →
      AvoidsSErrorAt (__FetchInstr t.regs._PC : SailM (__InstrEnc × BitVec 32)) t)
    (decode : ∀ w t, I t → AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 w) t) :
    NoSErrorStep (real := real) P :=
  cycleTry_noSError_of_latched_decode ready pending fetch (fun t phase _ => decode _ t phase)

end IsaWitness.Std.UserView
end
