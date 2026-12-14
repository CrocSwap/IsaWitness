/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

public import IsaWitness.ModelIface.Step.Fetch.Internal.FetchPrelude
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Head5

import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
namespace IsaWitness.Std.UserView

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000
set_option Elab.async false

private def executionWidth (s : State) := s.regs.PSTATE.nRW

source_success_projection_frame checkSoftwareStepWidth : CheckSoftwareStep () using executionWidth



open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Translate.Proof

set_option autoImplicit false
set_option maxRecDepth 16000

private def fetchFrame (s : State) :=
  (s.regs, s.mem, s.events, s.choiceState, s.cycleCount, s.sailOutput, s.tags)

source_success_projection_frame step_createIFetch_frame :
  (fun (_ : Unit) => CreateAccDescIFetch ()) using fetchFrame

private theorem afterQuietSuccess {α β : Type} {action : SailM α} {next : α → SailM β}
    {start finish : State} {value : β}
    (quiet : IsaWitness.Std.Translate.Proof.Quiet action)
    (outcome : (action >>= next) start = .ok value finish) :
    ∃ input, next input start = .ok value finish := by
  obtain ⟨input, source⟩ := quiet start
  exact ⟨input, by simpa only [bind, EStateM.bind, source] using outcome⟩

/-- A successful fetch from AArch64 state returns the A64 encoding.
The result does not need the scoped translation's liveness assumptions. -/
theorem fetchInstr_encoding_of_success {s t : State} {pc : BitVec 64}
    {enc : __InstrEnc} {word : BitVec 32} (initial : s.regs.PSTATE.nRW = 0#1)
    (actual : (__FetchInstr pc : SailM (__InstrEnc × BitVec 32)) s = .ok (enc, word) t) :
    enc = .__A64 := by
  unfold __FetchInstr at actual
  obtain ⟨_, body⟩ := afterQuietSuccess (Quiet.bv _ _) actual
  obtain ⟨_, body⟩ := afterQuietSuccess (Quiet.bv _ _) body
  obtain ⟨_, body⟩ := afterQuietSuccess (Quiet.boolAt _) body
  obtain ⟨_, body⟩ := afterQuietSuccess (by unfold undefined___InstrEnc; quiet_tac) body
  obtain ⟨_, body⟩ := afterQuietSuccess (Quiet.bv _ _) body
  obtain ⟨_, created, descriptor, body⟩ := IsaWitness.Std.Exception.bind_ok body
  let guarded : State := {created with regs := Register.BTypeCompatible.set false created.regs}
  have bit : SetBTypeCompatible false created = .ok () guarded := rfl
  rw [IsaWitness.Std.Regime.bind_okS bit] at body
  obtain ⟨_, advanced, step, body⟩ := IsaWitness.Std.Exception.bind_ok body
  have afterDescriptor : created.regs.PSTATE.nRW = 0#1 :=
    (congrArg (fun fields => fields.1.PSTATE.nRW)
      (step_createIFetch_frame () _ _ _ descriptor)).trans initial
  have afterStep : advanced.regs.PSTATE.nRW = 0#1 :=
    (checkSoftwareStepWidth _ _ _ step).trans afterDescriptor
  have read : (readReg Register.PSTATE : SailM ProcState) advanced =
    .ok advanced.regs.PSTATE advanced := rfl
  rw [IsaWitness.Std.Regime.bind_okS read] at body
  simp only [afterStep, beq_self_eq_true, ite_true] at body
  obtain ⟨_, _, _, body⟩ := IsaWitness.Std.Exception.bind_ok body
  obtain ⟨_, _, _, body⟩ := IsaWitness.Std.Exception.bind_ok body
  obtain ⟨_, _, _, body⟩ := IsaWitness.Std.Exception.bind_ok body
  obtain ⟨_, _, _, body⟩ := IsaWitness.Std.Exception.bind_ok body
  simp only [pure, EStateM.pure, EStateM.Result.ok.injEq, Prod.mk.injEq] at body
  exact body.1.1.symm


end IsaWitness.Std.UserView
end
