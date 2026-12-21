/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Cycle.CycleUsableDefs
public import IsaWitness.ModelIface.Step.Cycle.CycleStmt
public import IsaWitness.ModelIface.Step.Interface.Ready
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.Off.Pmu
public import IsaWitness.ModelIface.Arch.Interface.Defs.Debug.Defs.OffStmt
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.OffStmt
public import IsaWitness.Arch.Interface.Exception.Drive
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Drive
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.RestoreAlg
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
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
public import IsaWitness.ModelIface.Core.Tools.Pilot.BitFieldSummary
public import IsaWitness.ModelIface.Core.Tools.Pilot.DemandedProjection
public import IsaWitness.ModelIface.Core.Tools.Pilot.Driver
public import IsaWitness.ModelIface.Core.Tools.Pilot.Driver.Defs
public import IsaWitness.ModelIface.Core.Tools.Pilot.ExceptLoop
public import IsaWitness.ModelIface.Core.Tools.Pilot.FiniteControl
public import IsaWitness.ModelIface.Core.Tools.Pilot.InvariantLoop
public import IsaWitness.ModelIface.Core.Tools.Pilot.Log
public import IsaWitness.ModelIface.Core.Tools.Pilot.LoopFrame
public import IsaWitness.ModelIface.Core.Tools.Pilot.LoopOk
public import IsaWitness.ModelIface.Core.Tools.Pilot.ModelInterfaceGenerator
public import IsaWitness.ModelIface.Core.Tools.Pilot.PureInterface
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepCert
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepRuntime
public import IsaWitness.ModelIface.Core.Tools.Pilot.StructuredFacts
public import IsaWitness.ModelIface.Core.Tools.FootprintFrame
public import IsaWitness.ModelIface.Core.Tools.FootprintProjection
public import IsaWitness.ModelIface.Core.Tools.NoReturn
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrameLeaves
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Closure.CS
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Closure.CSKeep
public import IsaWitness.ModelIface.Core.Interface.S1
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Tactic
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.UserView.LocAlg.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Comm
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Copy
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Comm.Field
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.UserView
open IsaWitness.Std.UserView.StepInt
open IsaWitness.Std
set_option autoImplicit false
/-- `x` run from `t` does not end in a model-internal error (it ends normally or with an
    architectural exception). -/
def NoME {α : Type} (x : SailM α) (t : State) : Prop := (Outcome.of (x t)).isSome

/-- `x` keeps `I` on every result state (normal or error). -/
def Pres {α : Type} (I : State → Prop) (x : SailM α) : Prop :=
  ∀ t, I t → I (Kit.Core.ObservationFrame.stateOf (x t))

/-- A successful action and a caught nonterminal exception retain the instruction phase.
Once Sail has taken an exception, execution resumes only at the cycle epilogue. -/
def CycleOutcomeReady {α : Type} (I E : State → Prop)
    (result : EStateM.Result (Sail.Error exception) State α) : Prop :=
  match result with
  | .error (.User e) t => if IsExceptionTaken e then E t else I t
  | .error _ t | .ok _ t => I t

/-- The instruction phase is preserved up to the transition to the cycle epilogue. -/
def PresCycleReady {α : Type} (I E : State → Prop) (x : SailM α) : Prop :=
  ∀ t, I t → CycleOutcomeReady I E (x t)

/-- **Cycle readiness carried (hypothesis bundle, L1 item 8 "complete per-cycle off-frame
    coverage").** An
invariant `P` before instruction fetch, an execution invariant `I`, and epilogue readiness `E`.
The pre-fetch frames keep `P` and supply fetch scope. A successful fetch supplies `I`, which the
    instruction
frames carry through execution. Taken exceptions enter `E`. The off-frames end without a model
    error. -/
def CycleInv (P I E : State → Prop) : Prop :=
  (∀ t, I t → Debug.Off t) ∧
  (∀ t, I t → Debug.UserCtx t) ∧
  (∀ t, I t → CycleReady t.regs) ∧
  (∀ t, I t → BttNotReset t.regs) ∧
  (∀ t, P t → I t) ∧
  (∀ t req u, P t → cycleDraws t = .ok req u → P u) ∧
  (∀ req t u, P t → TakePendingInterrupts req t = .ok false u → P u) ∧
  (Pres P userPrefix) ∧
  (Pres P userFetchAddr) ∧
  (∀ t pc u, P t → userFetchAddr t = .ok pc u → FetchScope u) ∧
  (∀ pc t, P t → CycleOutcomeReady I E ((__FetchInstr pc : SailM (__InstrEnc × BitVec 32)) t)) ∧
  (∀ enc w, Pres I (userMid enc w)) ∧
  (∀ enc w t, I t → NoME (userMid enc w) t) ∧
  (∀ (real : Type) [SailReal real] w, PresCycleReady I E
   (__DecodeExecute (real := real) .__A64 w : SailM Unit)) ∧
  (Pres I (PMUEvent PMU_EVENT_INST_RETIRED)) ∧
  (∀ t, I t → E t) ∧
  (∀ enc w ex t, I t → E (Kit.Core.ObservationFrame.stateOf (execHandler enc w ex t))) ∧
  (∀ t, E t → NoME userEnd t)

def ExcEntryNoME (I : State → Prop) : Prop :=
  (∀ enc w ex t, I t → NoME (execHandler enc w ex) t) ∧
  (∀ t, I t → FetchScope t → fetchWord? t t.regs._PC = none → NoME
   (__FetchInstr t.regs._PC : SailM (__InstrEnc × BitVec 32)) t)

/-- Interrupt entry has no model error: the pending-interrupt hook (`Exception.interruptHook`
    reduces it to the six
entries). The top-level SError entry is not needed: no step throws an SError (`NoSErrorStep`), so
`__TopLevel`'s
SError handler is never run.
    (P2 restatement, boss-approved: the former `∀ b t, NoME (topHandler (.Error_SError b)) t`
was too strong at an arbitrary state.) -/
def IntEntryNoME (I : State → Prop) : Prop :=
  ∀ req t, I t → NoME (TakePendingInterrupts req) t

section
variable {real : Type} [SailReal real]
/-- `__TopLevel`'s body under its SError catch (`topLevel_userBody`). -/
def cycleTry (req : InterruptReq) : SailM Unit := do
  let taken ← TakePendingInterrupts req
  if !taken then (do
    let w ← readReg Register.Branchtypetaken
    if BEq.beq w BranchType.BranchType_RESET then (do
      CheckResetCatch ()
      writeReg Register.Branchtypetaken BranchType.BranchType_UNKNOWN)
    else pure ()
    (userBody (real := real) : SailM Unit))
  else pure ()

/-- **Named obligation `noSError` (L1 #6 P2; not proved, owner: pipeline's User-only closure
    generator).** From a
pre-fetch state, after the cycle draws, the body never throws an SError. True because the only
    thrower,
`ThrowSError` inside `TakeUnmaskedPhysicalSErrorInterrupts`, never fires with `PSTATE.nRW = 0`
(`Exception.serror_preserves_of_a64`). -/
def NoSErrorStep (P : State → Prop) : Prop :=
  ∀ s req t1, P s → (cycleDraws : SailM InterruptReq) s = .ok req t1 →
    ∀ b t, cycleTry (real := real) req t1 ≠ .error (.User (.Error_SError b)) t

end
end IsaWitness.Std.UserView
