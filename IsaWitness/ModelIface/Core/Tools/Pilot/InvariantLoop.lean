/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
-- CORE: Generic range-loop simulation transports bodies under a projection/restore relation;
-- induction handles early exits and exceptions without any machine configuration assumption.
public import IsaWitness.ModelIface.Core.Tools.Pilot.ExceptLoop

@[expose] public section
namespace IsaWitness.Std.Kit.StepRuntime

theorem intRange_loop_transport_frame {ε σ β ρ : Type}
    (project : σ → ρ) (restore : ρ → σ → σ)
    (restoreSelf : ∀ state, restore (project state) state = state)
    (range : IntRange)
    (original native : (i : Int) → i ∈ range → β → EStateM ε σ (ForInStep β))
    (initial : σ)
    (bodyEq : ∀ i member value current,
      original i member value (restore (project initial) current) = native i member value current)
    (bodyFrame : ∀ i member value current,
      SuccessFrame project initial (native i member value current))
    (value : β) (index : Int)
    (aligned : (index - range.start) % range.step = 0) :
    ∀ state, project state = project initial →
      IntRange.forIn'.loop range original value index aligned state =
        IntRange.forIn'.loop range native value index aligned state := by
  induction value, index, aligned using IntRange.forIn'.loop.induct range with
  | case1 value index aligned member ih =>
    intro state invariant
    have restored : restore (project initial) state = state := by
      rw [← invariant]; exact restoreSelf state
    have same := bodyEq index member value state
    rw [restored] at same
    conv => lhs; rw [IntRange.forIn'.loop.eq_1]
    conv => rhs; rw [IntRange.forIn'.loop.eq_1]
    simp only [dite_eq_left member]
    cases outcome : native index member value state with
    | error error current =>
      simp [Bind.bind, Pure.pure, EStateM.bind, same, outcome]
    | ok step current =>
      have frame := bodyFrame index member value state
      simp only [outcome, SuccessFrame] at frame
      cases step with
      | done value => simp [Bind.bind, Pure.pure, EStateM.bind, EStateM.pure, same, outcome]
      | yield value =>
        simpa [Bind.bind, Pure.pure, EStateM.bind, EStateM.pure, same, outcome] using
          ih value current frame
  | case2 value index aligned outside =>
    intro state invariant
    conv => lhs; rw [IntRange.forIn'.loop.eq_1]
    conv => rhs; rw [IntRange.forIn'.loop.eq_1]
    simp [dite_eq_right outside]

theorem intRangeLoop_transport_frame {ε σ β ρ : Type}
    (project : σ → ρ) (restore : ρ → σ → σ)
    (restoreSelf : ∀ state, restore (project state) state = state)
    (range : IntRange) (value : β)
    (original native : (i : Int) → i ∈ range → β → EStateM ε σ (ForInStep β))
    (initial : σ)
    (bodyEq : ∀ i member value current,
      original i member value (restore (project initial) current) = native i member value current)
    (bodyFrame : ∀ i member value current,
      SuccessFrame project initial (native i member value current)) :
    IntRange.forIn' range value original initial = nativeIntRangeLoop range value native
        initial := by
  exact intRange_loop_transport_frame project restore restoreSelf range original native initial
    bodyEq bodyFrame value range.start (by simp) initial rfl

end IsaWitness.Std.Kit.StepRuntime

namespace IsaWitness.Std.Kit.StepRuntime
theorem exceptIntRange_loop_transport_frame {δ ε σ β ρ : Type}
    (project : σ → ρ) (restore : ρ → σ → σ)
    (restoreSelf : ∀ state, restore (project state) state = state)
    (range : IntRange)
    (original native : (i : Int) → i ∈ range → β → ExceptT ε (EStateM δ σ) (ForInStep β))
    (initial : σ)
    (bodyEq : ∀ i member value current,
      original i member value (restore (project initial) current) = native i member value current)
    (bodyFrame : ∀ i member value current,
      SuccessFrame project initial (native i member value current))
    (value : β) (index : Int)
    (aligned : (index - range.start) % range.step = 0) :
    ∀ state, project state = project initial →
      IntRange.forIn'.loop range original value index aligned state =
        IntRange.forIn'.loop range native value index aligned state := by
  induction value, index, aligned using IntRange.forIn'.loop.induct range with
  | case1 value index aligned member ih =>
    intro state invariant
    have restored : restore (project initial) state = state := by
      rw [← invariant]; exact restoreSelf state
    have same := bodyEq index member value state
    rw [restored] at same
    conv => lhs; rw [IntRange.forIn'.loop.eq_1]
    conv => rhs; rw [IntRange.forIn'.loop.eq_1]
    simp only [dite_eq_left member]
    cases outcome : native index member value state with
    | error error current =>
      simp [Bind.bind, Pure.pure, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, ExceptT.pure,
          EStateM.bind, same, outcome]
    | ok result current =>
      have frame := bodyFrame index member value state
      simp only [outcome, SuccessFrame] at frame
      cases result with
      | error error =>
        simp [Bind.bind, Pure.pure, ExceptT.bind, ExceptT.bindCont, ExceptT.mk,
          ExceptT.pure, EStateM.bind, EStateM.pure, same, outcome]
      | ok step =>
        cases step with
        | done value =>
          simp [Bind.bind, Pure.pure, ExceptT.bind, ExceptT.bindCont, ExceptT.mk,
            ExceptT.pure, EStateM.bind, EStateM.pure, same, outcome]
        | yield value =>
          simpa [Bind.bind, Pure.pure, ExceptT.bind, ExceptT.bindCont, ExceptT.mk,
            ExceptT.pure, EStateM.bind, EStateM.pure, same, outcome] using
            ih value current frame
  | case2 value index aligned outside =>
    intro state invariant
    conv => lhs; rw [IntRange.forIn'.loop.eq_1]
    conv => rhs; rw [IntRange.forIn'.loop.eq_1]
    simp [dite_eq_right outside]

theorem exceptIntRangeLoop_transport_frame {δ ε σ β ρ : Type}
    (project : σ → ρ) (restore : ρ → σ → σ)
    (restoreSelf : ∀ state, restore (project state) state = state)
    (range : IntRange) (value : β)
    (original native : (i : Int) → i ∈ range → β → ExceptT ε (EStateM δ σ) (ForInStep β))
    (initial : σ)
    (bodyEq : ∀ i member value current,
      original i member value (restore (project initial) current) = native i member value current)
    (bodyFrame : ∀ i member value current,
      SuccessFrame project initial (native i member value current)) :
    IntRange.forIn' range value original initial = nativeExceptIntRangeLoop range value native
        initial := by
  exact exceptIntRange_loop_transport_frame project restore restoreSelf range original native
      initial
    bodyEq bodyFrame value range.start (by simp) initial rfl

end IsaWitness.Std.Kit.StepRuntime

namespace IsaWitness.Std.Kit.StepRuntime
theorem intRange_loop_frame_fixed {ε σ β ρ : Type}
    (project : σ → ρ) (range : IntRange)
    (body : (index : Int) → index ∈ range → β → EStateM ε σ (ForInStep β))
    (initial : σ)
    (bodyFrame : ∀ index membership value state,
      SuccessFrame project initial (body index membership value state))
    (value : β) (index : Int)
    (aligned : (index - range.start) % range.step = 0) :
    ∀ state, project state = project initial → SuccessFrame project initial
      (IntRange.forIn'.loop range body value index aligned state) := by
  induction value, index, aligned using IntRange.forIn'.loop.induct range with
  | case1 value index aligned member ih =>
    intro state invariant
    rw [IntRange.forIn'.loop.eq_1]
    simp only [dite_eq_left member]
    cases outcome : body index member value state with
    | error error current =>
      simp [Bind.bind, Pure.pure, EStateM.bind, EStateM.pure, outcome, SuccessFrame]
    | ok step current =>
      have frame := bodyFrame index member value state
      simp only [outcome, SuccessFrame] at frame
      cases step with
      | done value =>
        simpa [Bind.bind, Pure.pure, EStateM.bind, outcome, EStateM.pure, SuccessFrame] using frame
      | yield value =>
        have final := ih value current frame
        simpa [Bind.bind, Pure.pure, EStateM.bind, EStateM.pure, outcome] using final
  | case2 value index aligned outside =>
    intro state invariant
    rw [IntRange.forIn'.loop.eq_1]
    simpa [dite_eq_right outside, Pure.pure, EStateM.pure, SuccessFrame] using invariant

theorem exceptIntRange_loop_frame_fixed {δ ε σ β ρ : Type}
    (project : σ → ρ) (range : IntRange)
    (body : (i : Int) → i ∈ range → β → ExceptT ε (EStateM δ σ) (ForInStep β))
    (initial : σ)
    (bodyFrame : ∀ i membership value state,
      SuccessFrame project initial (body i membership value state))
    (value : β) (index : Int)
    (aligned : (index - range.start) % range.step = 0) :
    ∀ state, project state = project initial → SuccessFrame project initial
      (IntRange.forIn'.loop range body value index aligned state) := by
  induction value, index, aligned using IntRange.forIn'.loop.induct range with
  | case1 value index aligned member ih =>
    intro state invariant
    rw [IntRange.forIn'.loop.eq_1]
    simp only [dite_eq_left member]
    cases outcome : body index member value state with
    | error error current =>
      simp [Bind.bind, Pure.pure, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, ExceptT.pure,
          EStateM.bind,
        EStateM.pure, outcome, SuccessFrame]
    | ok result current =>
      have frame := bodyFrame index member value state
      simp only [outcome, SuccessFrame] at frame
      cases result with
      | error error =>
        simpa [Bind.bind, Pure.pure, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, ExceptT.pure,
            EStateM.bind,
          EStateM.pure, outcome, SuccessFrame] using frame
      | ok step =>
        cases step with
        | done value =>
          simpa [Bind.bind, Pure.pure, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, ExceptT.pure,
              EStateM.bind,
            EStateM.pure, outcome, SuccessFrame] using frame
        | yield value =>
          have final := ih value current frame
          simpa [Bind.bind, Pure.pure, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, ExceptT.pure,
              EStateM.bind,
            EStateM.pure, outcome] using final
  | case2 value index aligned outside =>
    intro state invariant
    rw [IntRange.forIn'.loop.eq_1]
    simpa [dite_eq_right outside, Pure.pure, ExceptT.mk, ExceptT.pure, EStateM.pure, SuccessFrame]
        using invariant


theorem nativeIntRangeLoop_frame_fixed {ε σ β ρ : Type}
    (project : σ → ρ) (range : IntRange) (value : β)
    (body : (i : Int) → i ∈ range → β → EStateM ε σ (ForInStep β))
    (initial state : σ)
    (bodyFrame : ∀ i member value current, SuccessFrame project initial
        (body i member value current))
    (invariant : project state = project initial) :
    SuccessFrame project initial (nativeIntRangeLoop range value body state) := by
  exact intRange_loop_frame_fixed project range body initial bodyFrame value range.start
      (by simp) state invariant

theorem nativeExceptIntRangeLoop_frame_fixed {δ ε σ β ρ : Type}
    (project : σ → ρ) (range : IntRange) (value : β)
    (body : (i : Int) → i ∈ range → β → ExceptT ε (EStateM δ σ) (ForInStep β))
    (initial state : σ)
    (bodyFrame : ∀ i member value current, SuccessFrame project initial
        (body i member value current))
    (invariant : project state = project initial) :
    SuccessFrame project initial (nativeExceptIntRangeLoop range value body state) := by
  exact exceptIntRange_loop_frame_fixed project range body initial bodyFrame value range.start
      (by simp) state invariant

end IsaWitness.Std.Kit.StepRuntime

namespace IsaWitness.Std.Kit.StepRuntime

/-- Fuelled iteration with distinct outer errors, inner early returns and normal
completion. Every branch retains the exact state returned by its actual step;
zero fuel runs the supplied exhaustion action instead of silently succeeding. -/
def nativeFuelLoop {δ σ ρ α : Type} (fuel : Nat)
    (exhaust : EStateM δ σ (Except ρ α))
    (advance : α → EStateM δ σ (Except ρ (ForInStep α)))
    (initial : α) : EStateM δ σ (Except ρ α) :=
  match fuel with
  | 0 => exhaust
  | remaining + 1 => fun state =>
    match advance initial state with
    | .error error current => .error error current
    | .ok (.error returned) current => .ok (.error returned) current
    | .ok (.ok (.done value)) current => .ok (.ok value) current
    | .ok (.ok (.yield value)) current => nativeFuelLoop remaining exhaust advance value current

theorem nativeFuelLoop_zero {δ σ ρ α : Type}
    (exhaust : EStateM δ σ (Except ρ α))
    (advance : α → EStateM δ σ (Except ρ (ForInStep α))) (initial : α) :
    nativeFuelLoop 0 exhaust advance initial = exhaust := rfl

theorem nativeFuelLoop_succ {δ σ ρ α : Type} (fuel : Nat)
    (exhaust : EStateM δ σ (Except ρ α))
    (advance : α → EStateM δ σ (Except ρ (ForInStep α))) (initial : α) (state : σ) :
    nativeFuelLoop (fuel + 1) exhaust advance initial state =
      match advance initial state with
      | .error error current => .error error current
      | .ok (.error returned) current => .ok (.error returned) current
      | .ok (.ok (.done value)) current => .ok (.ok value) current
      | .ok (.ok (.yield value)) current => nativeFuelLoop fuel exhaust advance value current := rfl

end IsaWitness.Std.Kit.StepRuntime

namespace IsaWitness.Std.Kit.StepRuntime
-- CORE: Indexed fuel-loop induction tracks actual terminal states separately for
-- normal completion, early returns and outer errors, including exhaustion.
def FuelOutcomeAt {δ σ ρ α : Type}
    (normal : Nat → α → σ → Prop) (early : Nat → ρ → σ → Prop)
    (failed : Nat → δ → σ → Prop) (index : Nat)
    (result : EStateM.Result δ σ (Except ρ α)) : Prop :=
  match result with
  | .error error current => failed index error current
  | .ok (.error returned) current => early index returned current
  | .ok (.ok value) current => normal index value current

def FuelLoopPost {δ σ ρ α : Type}
    (normal : Nat → α → σ → Prop) (early : Nat → ρ → σ → Prop)
    (failed : Nat → δ → σ → Prop) (index fuel : Nat)
    (result : EStateM.Result δ σ (Except ρ α)) : Prop :=
  ∃ terminal, index ≤ terminal ∧ terminal ≤ index + fuel ∧
    FuelOutcomeAt normal early failed terminal result

def FuelIterationPost {δ σ ρ α : Type}
    (invariant normal : Nat → α → σ → Prop) (early : Nat → ρ → σ → Prop)
    (failed : Nat → δ → σ → Prop) (index : Nat)
    (result : EStateM.Result δ σ (Except ρ (ForInStep α))) : Prop :=
  match result with
  | .error error current => failed index error current
  | .ok (.error returned) current => early index returned current
  | .ok (.ok (.done value)) current => normal index value current
  | .ok (.ok (.yield value)) current => invariant index value current

theorem fuelLoopPost_widen {δ σ ρ α : Type}
    {normal : Nat → α → σ → Prop} {early : Nat → ρ → σ → Prop}
    {failed : Nat → δ → σ → Prop} {index fuel start budget : Nat}
    {result : EStateM.Result δ σ (Except ρ α)}
    (lower : start ≤ index) (upper : index + fuel ≤ start + budget)
    (post : FuelLoopPost normal early failed index fuel result) :
    FuelLoopPost normal early failed start budget result := by
  obtain ⟨terminal, lo, hi, outcome⟩ := post
  exact ⟨terminal, Nat.le_trans lower lo, Nat.le_trans hi upper, outcome⟩

theorem nativeFuelLoop_invariant {δ σ ρ α : Type}
    (exhaust : EStateM δ σ (Except ρ α))
    (advance : α → EStateM δ σ (Except ρ (ForInStep α)))
    (invariant normal : Nat → α → σ → Prop) (early : Nat → ρ → σ → Prop)
    (failed : Nat → δ → σ → Prop)
    (onExhaust : ∀ index value state, invariant index value state →
      FuelLoopPost normal early failed index 0 (exhaust state))
    (onStep : ∀ index value state, invariant index value state →
      FuelIterationPost invariant normal early failed (index + 1) (advance value state)) :
    ∀ fuel index value state, invariant index value state →
      FuelLoopPost normal early failed index fuel
        (nativeFuelLoop fuel exhaust advance value state) := by
  intro fuel
  induction fuel with
  | zero =>
    intro index value state initial
    exact onExhaust index value state initial
  | succ fuel ih =>
    intro index value state initial
    have next := onStep index value state initial
    rw [nativeFuelLoop_succ]
    cases outcome : advance value state with
    | error error current =>
      simp only [outcome, FuelIterationPost] at next
      exact ⟨index + 1, by omega, by omega, next⟩
    | ok result current =>
      cases result with
      | error returned =>
        simp only [outcome, FuelIterationPost] at next
        exact ⟨index + 1, by omega, by omega, next⟩
      | ok control =>
        cases control with
        | done value =>
          simp only [outcome, FuelIterationPost] at next
          exact ⟨index + 1, by omega, by omega, next⟩
        | yield value =>
          simp only [outcome, FuelIterationPost] at next
          exact fuelLoopPost_widen (by omega) (by omega) (ih (index + 1) value current next)

end IsaWitness.Std.Kit.StepRuntime

namespace IsaWitness.Std.Kit.StepRuntime
/-- One actual repeat-until iteration: run the body before testing the new
accumulator. ExceptT propagates inner early returns and all outer error states. -/
def exceptUntilIteration {δ σ ρ α : Type}
    (body : α → ExceptT ρ (EStateM δ σ) α)
    (condition : α → ExceptT ρ (EStateM δ σ) Bool)
    (initial : α) : EStateM δ σ (Except ρ (ForInStep α)) :=
  (do
    let value ← body initial
    let finished ← condition value
    pure (if finished then .done value else .yield value) : ExceptT ρ (EStateM δ σ) (ForInStep α))

theorem exceptUntilIteration_eq {δ σ ρ α : Type}
    (body : α → ExceptT ρ (EStateM δ σ) α)
    (condition : α → ExceptT ρ (EStateM δ σ) Bool)
    (initial : α) (state : σ) :
    exceptUntilIteration body condition initial state =
      match body initial state with
      | .error error current => .error error current
      | .ok (.error returned) current => .ok (.error returned) current
      | .ok (.ok value) current =>
        match condition value current with
        | .error error final => .error error final
        | .ok (.error returned) final => .ok (.error returned) final
        | .ok (.ok finished) final =>
          .ok (.ok (if finished then .done value else .yield value)) final := by
  cases bodyResult : body initial state with
  | error error current =>
    simp [exceptUntilIteration, Bind.bind, Pure.pure, Functor.map, ExceptT.mk, ExceptT.run,
        ExceptT.bindCont, ExceptT.bind, ExceptT.map, ExceptT.pure, EStateM.bind, EStateM.map,
            EStateM.pure, bodyResult]
  | ok result current =>
    cases result with
    | error returned =>
      simp [exceptUntilIteration, Bind.bind, Pure.pure, Functor.map, ExceptT.mk, ExceptT.run,
          ExceptT.bindCont, ExceptT.bind, ExceptT.map, ExceptT.pure, EStateM.bind, EStateM.map,
              EStateM.pure, bodyResult]
    | ok value =>
      cases stopResult : condition value current with
      | error error final =>
        simp [exceptUntilIteration, Bind.bind, Pure.pure, Functor.map, ExceptT.mk, ExceptT.run,
            ExceptT.bindCont, ExceptT.bind, ExceptT.map, ExceptT.pure, EStateM.bind, EStateM.map,
                EStateM.pure, bodyResult, stopResult]
      | ok result final =>
        cases result <;>
          simp [exceptUntilIteration, Bind.bind, Pure.pure, Functor.map, ExceptT.mk, ExceptT.run,
              ExceptT.bindCont, ExceptT.bind, ExceptT.map, ExceptT.pure, EStateM.bind, EStateM.map,
                  EStateM.pure, bodyResult, stopResult]

end IsaWitness.Std.Kit.StepRuntime

namespace IsaWitness.Std.Kit.StepRuntime
-- CORE: Derive normal terminal facts from the all-outcome indexed invariant;
-- no normal result is assumed for an iteration or for the entire loop.
theorem nativeFuelLoop_normal_post {δ σ ρ α : Type}
    (exhaust : EStateM δ σ (Except ρ α))
    (advance : α → EStateM δ σ (Except ρ (ForInStep α))) (post : α → σ → Prop)
    (exhaustNotNormal : ∀ state value final, exhaust state ≠ .ok (.ok value) final)
    (donePost : ∀ initial state value final,
      advance initial state = .ok (.ok (.done value)) final → post value final)
    (fuel : Nat) (initial : α) (state : σ) (value : α) (final : σ)
    (run : nativeFuelLoop fuel exhaust advance initial state = .ok (.ok value) final) :
    post value final := by
  have zero : ∀ (index : Nat) (value : α) (state : σ), True →
      FuelLoopPost (fun _ v s => post v s) (fun _ _ _ => True) (fun _ _ _ => True)
        index 0 (exhaust state) := by
    intro index value state _
    refine ⟨index, Nat.le_refl _, by omega, ?_⟩
    cases observed : exhaust state with
    | error error current => trivial
    | ok result current =>
      cases result with
      | error returned => trivial
      | ok value => exact False.elim (exhaustNotNormal state value current observed)
  have step : ∀ index value state, True →
      FuelIterationPost (fun _ _ _ => True) (fun _ v s => post v s)
        (fun _ _ _ => True) (fun _ _ _ => True) (index + 1) (advance value state) := by
    intro index initial state _
    cases observed : advance initial state with
    | error error current => trivial
    | ok result current =>
      cases result with
      | error returned => trivial
      | ok control =>
        cases control with
        | done value => exact donePost initial state value current observed
        | yield value => trivial
  have terminal := nativeFuelLoop_invariant exhaust advance (fun _ _ _ => True)
    (fun _ v s => post v s) (fun _ _ _ => True) (fun _ _ _ => True)
    zero step fuel 0 initial state True.intro
  obtain ⟨_, _, _, property⟩ := terminal
  simpa only [run, FuelOutcomeAt] using property

theorem exceptUntilIteration_done_condition {δ σ ρ α : Type}
    (body : α → ExceptT ρ (EStateM δ σ) α)
    (condition : α → ExceptT ρ (EStateM δ σ) Bool) (test : α → Bool)
    (conditionEq : ∀ value state, condition value state = .ok (.ok (test value)) state)
    (initial : α) (state : σ) (value : α) (final : σ)
    (run : exceptUntilIteration body condition initial state = .ok (.ok (.done value)) final) :
    test value = true := by
  rw [exceptUntilIteration_eq] at run
  cases observed : body initial state with
  | error error current => simp [observed] at run
  | ok result current =>
    cases result with
    | error returned => simp [observed] at run
    | ok next =>
      simp only [observed, conditionEq] at run
      cases stopped : test next with
      | false => simp [stopped] at run
      | true =>
        simp only [stopped, ite_true] at run
        cases run
        exact stopped

end IsaWitness.Std.Kit.StepRuntime
