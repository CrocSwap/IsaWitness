/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Fetch.Internal.FetchTranslateObservation
public import IsaWitness.ModelIface.Step.Fetch.Internal.FetchData
import IsaWitness.ModelIface.Step.Fetch.Internal.FetchReadGuards
import IsaWitness.ModelIface.Step.Fetch.Internal.FetchTranslateObservation
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntryInterruptLevel
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.EntryInterruptLevel
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.CatchSplit
public import IsaWitness.Arch.Interface.Exception.Drive
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.EntryInterruptRoutes
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.EntryLiveness
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.EntryReportRuns
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.IntHook
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.RdFrames
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.RestoreCompose
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Run
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Seg
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Seg4Split
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Spsr
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Tail
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Vo
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Feat
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Abt
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Catch
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.CatchSplit
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Drive
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Entry
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.EntryIesb
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntryIesbControl
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.EntryIesbControl
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntryIesbSuffix
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntryInterruptRoutes
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntryLiveness
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntryReportRuns
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Head5
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.IntHook
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.IntHook
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Irq
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Obs
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Only
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Pre
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.PreEq
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.RestoreAlg
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Run
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Seg
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Seg4Split
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Seg5
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Seg5Eq
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Spsr
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Svc
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Trace
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Vo
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Draw
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Choice.Internal.DeadDraw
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
public import IsaWitness.ModelIface.Core.Tools.Pilot.ModelInterfaceGenerator
public import IsaWitness.ModelIface.Core.Tools.Pilot.PureInterface
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepCert
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepRuntime
public import IsaWitness.ModelIface.Core.Tools.Pilot.StructuredFacts
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdReg
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdReg
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdReg.Defs
public import IsaWitness.ModelIface.Core.Tools.NoReturn
public import IsaWitness.ModelIface.Core.Tools.NoUser
public import IsaWitness.ModelIface.Core.Tools.NoUser.Defs
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrameLeaves
public import IsaWitness.ModelIface.Core.Tools.ReadCongr
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.Choice.Defs.DeadDraw
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Choice.Defs.DeadDraw
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.Tools.ReadCongr.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Tools.ReadCongr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.UserView.LocAlg.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Comm
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Copy
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Comm.Field
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Run
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Draws
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Run
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Draws
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Internal.Props
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Kit.Core.ObservationFrame IsaWitness.Std.Kit.Tools.NoUser
open IsaWitness.Std.UserView.Decode.CacheWalk
namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 4000000

def FetchOutcome {α : Type} (s : State) (action : SailM α) (post : α → Prop) : Prop :=
  match action s with
  | .ok value t => fetchGuards t = fetchGuards s ∧ post value
  | .error (.User e) t =>
    (e = .Error_ExceptionTaken () ∧ t.regs.PSTATE.EL ≠ EL0) ∨
      (∃ iesb, e = .Error_SError iesb)
  | .error _ _ => True

theorem fetchOutcomeBind {α β : Type} {s : State} {step : SailM α}
    {tail : α → SailM β} {p : α → Prop} {q : β → Prop}
    (first : FetchOutcome s step p)
    (next : ∀ value cut, fetchGuards cut = fetchGuards s → p value → FetchOutcome cut (tail value)
     q) :
    FetchOutcome s (EStateM.bind step tail) q := by
  cases h : step s with
  | error e t =>
    simp only [FetchOutcome, EStateM.bind, h] at first ⊢
    cases e <;> exact first
  | ok v cut =>
    simp only [FetchOutcome, h] at first
    have rest := next v cut first.1 first.2
    simp only [FetchOutcome, EStateM.bind, h]
    cases outcome : tail v cut with
    | error err t =>
      cases err <;> first | exact True.intro | simpa only [FetchOutcome, outcome] using rest
    | ok value t =>
      simp only [FetchOutcome, outcome] at rest
      exact ⟨rest.1.trans first.1, rest.2⟩

private theorem fetchOutcomeMap {α β : Type} {s : State} {step : SailM α} {f : α → β}
    (actual : FetchOutcome s step (fun _ => True)) :
    FetchOutcome s (f <$> step) (fun _ => True) := by
  cases h : step s with
  | error err t =>
    cases err <;> simp only [FetchOutcome, Functor.map, EStateM.map, h] at actual ⊢
    all_goals first | exact True.intro | exact actual
  | ok value t => simpa only [FetchOutcome, Functor.map, EStateM.map, h] using actual

theorem fetchOutcomeOfSteady {α : Type} {s : State} {action : SailM α} {p : α → Prop}
    (steady : FetchSteady s action p) : FetchOutcome s action p := by
  obtain ⟨frame, post⟩ := steady
  cases observed : action s with
  | ok v t =>
    simp only [FetchOutcome, observed]
    exact ⟨by simpa only [observed, stateOf] using frame, by simpa only [observed] using post⟩
  | error e t =>
    cases e <;> simp only [FetchOutcome, observed] at post ⊢
    all_goals first | exact True.intro | exact post.elim

theorem fetchOutcomePure {α : Type} (s : State) (value : α) :
    FetchOutcome s (pure value : SailM α) (fun _ => True) :=
  fetchOutcomeOfSteady (fetchSteadyPure s value)

private theorem fetchOutcomeFromRun {α : Type} {s t : State} {a : SailM α} {p : α → Prop}
    {value : α} (actual : a s = .ok value t) (same : fetchGuards t = fetchGuards s)
    (post : p value) : FetchOutcome s a p :=
  fetchOutcomeOfSteady (fetchSteadyRun actual same post)

theorem fetchOutcomeOfEntry {s : State} {a : SailM Unit}
    (entry : ElevatedUser a) (ready : ReadyAt s)
    (frame : ∀ t, a s = .ok () t → fetchGuards t = fetchGuards s) :
    FetchOutcome s a (fun _ => True) := by
  cases h : a s with
  | ok v t =>
    cases v
    simp only [FetchOutcome, h]
    exact ⟨frame t h, trivial⟩
  | error e t =>
    cases e <;> simp only [FetchOutcome, h]
    all_goals first | exact True.intro | exact Or.inl (entry s _ t ready h)

theorem fetchAssert (s : State) (condition : Bool) (message : String) :
    FetchOutcome s (ArmFull.assert condition message) (fun _ => True) := by
  cases condition <;> first | exact ⟨rfl, trivial⟩ | trivial

theorem noActiveReady_of_fetchGuards {s t : State}
    (same : fetchGuards t = fetchGuards s) : ReadyAt s → ReadyAt t :=
  ready_same (congrArg Prod.fst same)

private theorem fetchOutcomeIf {α β : Type} {s : State} {condition : Bool} {yes no : SailM α}
    {tail : α → SailM β} {p : α → Prop} {q : β → Prop}
    (first : FetchOutcome s (if condition then yes else no) p)
    (next : ∀ value cut, fetchGuards cut = fetchGuards s → p value → FetchOutcome cut (tail value)
     q) :
    FetchOutcome s (if condition then EStateM.bind yes tail else EStateM.bind no tail) q := by
  cases condition <;> exact fetchOutcomeBind first next

private theorem fetchOutcomeConditionalUnit {α : Type} {s : State} {c : Bool} {yes : SailM Unit}
    {tail : SailM α} {p : α → Prop}
    (step : c = true → FetchOutcome s yes (fun _ => True))
    (next : ∀ cut, fetchGuards cut = fetchGuards s → FetchOutcome cut tail p) :
    FetchOutcome s (if c then EStateM.bind yes (fun _ => tail) else tail) p := by
  cases c
  · exact next s rfl
  · exact fetchOutcomeBind (step rfl) (fun _ cut frame _ => next cut frame)

theorem fetchOutcomeBranch {α : Type} {s : State} {c : Bool} {yes no : SailM α}
    {p : α → Prop} (left : c = true → FetchOutcome s yes p)
    (right : c = false → FetchOutcome s no p) : FetchOutcome s (if c then yes else no) p := by
  cases c
  · exact right rfl
  · exact left rfl

theorem fetchModeA64 {s : State} (ready : ReadyAt s) :
    FetchOutcome s (UsingAArch32 ()) (fun mode => mode = false) := by
  rcases usingAArch32_nrw0 s ready.1 with width | ⟨_, impossible⟩
  · exact fetchOutcomeFromRun width rfl rfl
  · simp only [FetchOutcome, impossible]

theorem fetchFeature (state : State) (feat : Feature) :
    FetchOutcome state (IsFeatureImplemented feat) (fun _ => True) :=
  fetchOutcomeFromRun (feature_run feat state) rfl trivial

theorem outcome_of_frameOk {α : Type} (s : State) {action : SailM α}
    (frame : FrameOk action) : FetchOutcome s action (fun _ => True) := by
  obtain ⟨value, t, actual, same⟩ := frame s
  exact fetchOutcomeFromRun actual
    (congrArg (fun r => fetchGuards {s with regs := r}) same.1) trivial

end IsaWitness.Std.Exception
end
