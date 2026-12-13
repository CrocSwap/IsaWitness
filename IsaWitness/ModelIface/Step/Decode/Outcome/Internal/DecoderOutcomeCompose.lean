/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.FpDecoderReady
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.FpDecoderReady
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleNoME
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleSError
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.Outcome
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode

namespace IsaWitness.Std.UserView.Decode

set_option autoImplicit false

theorem decoderOutcome_ready_of_ok {α : Type} {a : SailM α} {s t : State} {v : α}
    (checked : DecoderOutcome a s) (actual : a s = .ok v t) : CycleExecReady t := by
  have ready := checked.2.2
  rw [actual] at ready
  exact (cycleOutcomeReady_ok_iff).1 ready

theorem decoderOutcome_bind {α β : Type} (a : SailM α) (next : α → SailM β) (s : State)
    (first : DecoderOutcome a s)
    (rest : ∀ v t, a s = .ok v t → CycleExecReady t → DecoderOutcome (next v) t) :
    DecoderOutcome (EStateM.bind a next) s := by
  cases actual : a s with
  | ok v t =>
    exact decoderOutcome_of_eq (by simp only [EStateM.bind, actual])
      (rest v t actual (decoderOutcome_ready_of_ok first actual))
  | error e t =>
    have clean := first.2.1
    have ready := first.2.2
    rw [actual] at clean ready
    refine ⟨?_, ?_, ?_⟩
    · intro b u bad
      apply first.1 b u
      rw [actual]
      have equality : EStateM.Result.error e t =
          (EStateM.Result.error (.User (.Error_SError b)) u :
            EStateM.Result (Sail.Error exception) State β) := by
        simpa only [EStateM.bind, actual] using bad
      obtain ⟨rfl, rfl⟩ := EStateM.Result.error.inj equality
      rfl
    · rw [EStateM.bind, actual]
      cases e <;> exact clean
    · rw [EStateM.bind, actual]
      cases e <;> exact ready



end IsaWitness.Std.UserView.Decode
end
