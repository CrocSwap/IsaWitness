/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleAssembly
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleSError
public import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.Outcome
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleNoME
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleSError
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.Outcome
import IsaWitness.ModelIface.Step.Agreement.Internal.CycleReads
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section

open Sail ArmFull
open IsaWitness.Std
namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false
set_option maxHeartbeats 350000

/-- An actual payload state with the same register file retains the execution-phase guards. -/
theorem cycleExecReady_sameRegs {s t : State} (regs : t.regs = s.regs)
    (ready : CycleExecReady s) : CycleExecReady t := by
  obtain ⟨step, security⟩ := (cycleExecReady_iff s).1 ready
  exact (cycleExecReady_iff t).2 ⟨CycleReads.stepReady_same_regs regs step, regs.symm ▸ security⟩

/-- A successful model action carries its ordinary-state readiness and cannot retry or throw SError.
    -/
theorem cycleDecodeOutcome_of_ok {α : Type} {I E : State → Prop} {action : SailM α}
    {s t : State} {value : α} (actual : action s = .ok value t) (ready : I t) :
    AvoidsSErrorAt action s ∧ NoSee (action s) ∧ CycleOutcomeReady I E (action s) := by
  refine ⟨avoidsSErrorOfOk actual, ?_⟩
  rw [actual]
  exact ⟨True.intro, (cycleOutcomeReady_ok_iff).2 ready⟩

/-- ExceptionTaken carries readiness only for the cycle epilogue at the actual final state. -/
theorem cycleDecodeOutcome_of_taken {α : Type} {I E : State → Prop} {action : SailM α}
    {s t : State} (actual : action s = .error (.User (.Error_ExceptionTaken ())) t) (ready : E t) :
    AvoidsSErrorAt action s ∧ NoSee (action s) ∧ CycleOutcomeReady I E (action s) := by
  refine ⟨?_, ?_⟩
  · intro b finish thrown
    rw [actual] at thrown
    cases thrown
  · rw [actual]
    exact ⟨rfl, ready⟩

/-- Undefined is handled by the cycle and therefore requires execution readiness at the actual raise
    state. -/
theorem cycleDecodeOutcome_of_undefined {α : Type} {I E : State → Prop} {action : SailM α}
    {s t : State} (actual : action s = .error (.User (.Error_Undefined ())) t) (ready : I t) :
    AvoidsSErrorAt action s ∧ NoSee (action s) ∧ CycleOutcomeReady I E (action s) := by
  refine ⟨?_, ?_⟩
  · intro b finish thrown
    rw [actual] at thrown
    cases thrown
  · rw [actual]
    exact ⟨rfl, ready⟩

end IsaWitness.Std.UserView.Decode
end
