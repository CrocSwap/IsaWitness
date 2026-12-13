/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Tools.LoopFrame

@[expose] public section
noncomputable section

-- CORE: success of an IntRange loop from an invariant that every iteration keeps and under which every iteration
-- succeeds. Companion of the frame laws in Kit.Pilot.LoopFrame (which say nothing about success).

namespace IsaWitness.Std.Kit.StepRuntime

theorem intRange_loop_ok {ε σ β : Type} (P : σ → Prop) (range : IntRange)
    (body : (index : Int) → index ∈ range → β → EStateM ε σ (ForInStep β))
    (bodyOk : ∀ index membership value state, P state →
      ∃ step current, body index membership value state = .ok step current ∧ P current)
    (value : β) (index : Int) (aligned : (index - range.start) % range.step = 0) :
    ∀ state, P state → ∃ result final,
      IntRange.forIn'.loop range body value index aligned state = .ok result final ∧ P final := by
  induction value, index, aligned using IntRange.forIn'.loop.induct range with
  | case1 value index aligned member ih =>
    intro state hs
    rw [IntRange.forIn'.loop.eq_1]
    simp only [dite_eq_left member]
    obtain ⟨step, current, outcome, hc⟩ := bodyOk index member value state hs
    cases step with
    | done value =>
      exact ⟨value, current, by simp [Bind.bind, Pure.pure, EStateM.bind, EStateM.pure, outcome], hc⟩
    | yield value =>
      obtain ⟨result, final, run, hf⟩ := ih value current hc
      exact ⟨result, final, by simpa [Bind.bind, EStateM.bind, outcome] using run, hf⟩
  | case2 value index aligned outside =>
    intro state hs
    rw [IntRange.forIn'.loop.eq_1]
    exact ⟨value, state, by simp [dite_eq_right outside, Pure.pure, EStateM.pure], hs⟩

theorem nativeIntRangeLoop_ok {ε σ β : Type} (P : σ → Prop) (range : IntRange) (initial : β)
    (body : (index : Int) → index ∈ range → β → EStateM ε σ (ForInStep β))
    (bodyOk : ∀ index membership value state, P state →
      ∃ step current, body index membership value state = .ok step current ∧ P current)
    (state : σ) (hs : P state) :
    ∃ result final, nativeIntRangeLoop range initial body state = .ok result final ∧ P final := by
  simpa only [nativeIntRangeLoop, IntRange.forIn'] using
    intRange_loop_ok P range body bodyOk initial range.start (by simp) state hs

end IsaWitness.Std.Kit.StepRuntime
