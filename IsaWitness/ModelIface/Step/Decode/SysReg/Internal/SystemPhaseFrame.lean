/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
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
public import IsaWitness.ModelIface.Core.Tools.Pilot.PureInterface
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepCert
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepRuntime
public import IsaWitness.ModelIface.Core.Tools.Pilot.StructuredFacts
public import IsaWitness.ModelIface.Core.Tools.NoReturn
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrameLeaves
public import IsaWitness.ModelIface.Core.Tools.NoUser
public import IsaWitness.ModelIface.Core.Tools.NoUser.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.GPR
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.DecoderOutcomeCompose
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.FpDecoderReady
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.Outcome
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleNoME
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
namespace IsaWitness.Std.UserView.Decode.SystemPhase
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

open IsaWitness.Std.Kit.Core.ObservationFrame IsaWitness.Std.Kit.Tools.NoUser

def regsOf (s : State) : Regs := s.regs
def cleanException : ArmFull.exception → Prop
  | .Error_See _ | .Error_SError _ => False
  | _ => True

source_projection_frame rctx_regsOf : fun (value : BitVec 64) (r : RestrictType) =>
  AArch64_RestrictPrediction value r using regsOf
source_no_user rctx_clean : fun (value : BitVec 64) (r : RestrictType) =>
  AArch64_RestrictPrediction value r allowing cleanException

theorem framedClean_outcome {α : Type} (a : SailM α) (s : State) (phase : CycleExecReady s)
    (frame : Preserves regsOf a) (clean : NoUserBut cleanException a) : DecoderOutcome a s := by
  have phaseAfter : CycleExecReady (stateOf (a s)) := Decode.cycleExecReady_sameRegs (frame s) phase
  refine ⟨fun b u bad => clean s (.Error_SError b) u bad, ?_, ?_⟩
  · cases h : a s with
    | ok => trivial
    | error err t =>
      cases err with
      | User e =>
        have good := clean s e t h
        cases e <;> first | rfl | exact False.elim good
      | _ => trivial
  · cases h : a s with
    | ok v t =>
      apply cycleOutcomeReady_ok_iff.2
      simpa only [h, stateOf] using phaseAfter
    | error err t =>
      have valid : CycleExecReady t := by simpa only [h, stateOf] using phaseAfter
      cases err with
      | User e =>
        simp only [CycleOutcomeReady]
        split <;> first | exact valid | exact exec_to_end valid
      | _ => exact valid

/-- Normal returns preserve the incoming register file. Every outcome carries its cycle phase and
    excludes SError and SEE. -/
def FramedAction {α : Type} (base : State) (a : SailM α) : Prop :=
  ∀ s, s.regs = base.regs →
    DecoderOutcome a s ∧ ∀ v t, a s = .ok v t → t.regs = s.regs

theorem ofFrame {α : Type} (base : State) (a : SailM α) (phase : CycleExecReady base)
    (frame : Preserves regsOf a) (clean : NoUserBut cleanException a) : FramedAction base a := by
  intro s same
  refine ⟨framedClean_outcome _ s (Decode.cycleExecReady_sameRegs same phase) frame clean, ?_⟩
  intro v t actual
  have kept := frame s
  simpa only [actual, stateOf, regsOf] using kept

theorem framedBind {α β : Type} (base : State) (a : SailM α) (next : α → SailM β)
    (first : FramedAction base a) (rest : ∀ v, FramedAction base (next v)) :
    FramedAction base (EStateM.bind a next) := by
  intro s same
  obtain ⟨dec, kept⟩ := first s same
  refine ⟨decoderOutcome_bind a next s dec (fun v t actual _ =>
    (rest v t ((kept v t actual).trans same)).1), ?_⟩
  intro w u success
  cases h : a s with
  | ok v t =>
    have rt := kept v t h
    have final : next v t = .ok w u := by simpa only [EStateM.bind, h] using success
    exact ((rest v t (rt.trans same)).2 w u final).trans rt
  | error err t => simp only [EStateM.bind, h] at success; cases success

theorem framedPure {α : Type} (base : State) (v : α) (phase : CycleExecReady base) :
    FramedAction base (pure v : SailM α) := by
  intro s same
  refine ⟨cycleDecodeOutcome_of_ok rfl (Decode.cycleExecReady_sameRegs same phase), ?_⟩
  intro w t actual
  exact congrArg (·.regs) (EStateM.Result.ok.inj actual).2.symm

theorem framedRead {α : Type} (base : State) (reg : RegisterRef Regs α)
    (phase : CycleExecReady base) :
    FramedAction base (readReg reg : SailM α) := by
  intro s same
  exact framedPure base (reg.get s.regs) phase s same

/-- A successful source query may consume oracle sites while preserving all registers. -/
theorem framedQuery {α : Type} (base : State) (a : SailM α) (phase : CycleExecReady base)
    (runs : ∀ s, ∃ v t, a s = .ok v t ∧ t.regs = s.regs) : FramedAction base a := by
  intro s same
  obtain ⟨v, t, actual, kept⟩ := runs s
  refine ⟨cycleDecodeOutcome_of_ok actual (Decode.cycleExecReady_sameRegs (kept.trans same) phase), ?_⟩
  intro w u other
  rw [actual] at other
  exact (congrArg (·.regs) (EStateM.Result.ok.inj other).2.symm).trans kept

theorem framedEL2Enabled (base : State) (phase : CycleExecReady base) : FramedAction base
    (EL2Enabled ()) :=
  framedQuery base _ phase fun s => ⟨_, _, Regime.el2Enabled_run s, Regime.el2Enabled_regs s⟩

theorem framedHaveEL (base : State) (el : BitVec 2) (phase : CycleExecReady base) : FramedAction
    base (HaveEL el) :=
  framedQuery base _ phase fun s => ⟨_, _, Exception.haveEL_run el s, rfl⟩

theorem framedXRead (base : State) (rt : BitVec 5) (phase : CycleExecReady base) :
    FramedAction base (X_read rt.toNat 64) :=
  framedQuery base _ phase fun s => ⟨_, _,
                                     IsaWitness.Std.Regs.x_read64_total_spec rt.toNat s rt.isLt,
                                         rfl⟩

theorem framedFeature (base : State) (f : Feature) (phase : CycleExecReady base) :
    FramedAction base (IsFeatureImplemented f) :=
  framedQuery base _ phase fun s => ⟨_, _, Exception.isFeatureImplemented_run f s, rfl⟩

theorem framedIte {α : Type} {base : State} {p : Prop} [Decidable p] {a b : SailM α}
    (yes : FramedAction base a) (no : FramedAction base b) :
    FramedAction base (if p then a else b) := by split <;> assumption
end IsaWitness.Std.UserView.Decode.SystemPhase
end
