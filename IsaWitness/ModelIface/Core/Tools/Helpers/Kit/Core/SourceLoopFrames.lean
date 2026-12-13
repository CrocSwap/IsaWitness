/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SourceLoopFrames.Defs
import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SourceLoopFrames.Defs
-- CORE: Symbolic fuel induction preserves a state projection through the actual
-- generic Sail until combinator, including early-return and fuel-error results.
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.ObservationFrame
public import ArmFull.SpecializationV1

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
namespace IsaWitness.Std.Kit.Core.SourceLoopFrames
open ObservationFrame
theorem until_except_preserves {ρ α π : Type} (project : State → π) (fuel : Nat)
    (condition : α → SailME ρ Bool) (initial : α) (body : α → SailME ρ α)
    (conditionFrame : ∀ value, Preserves project (condition value))
    (bodyFrame : ∀ value, Preserves project (body value)) :
    Preserves project (sailUntilFuelM fuel condition initial body : SailME ρ α) := by
  induction fuel generalizing initial with
  | zero =>
    intro state
    rfl
  | succ fuel ih =>
    simp only [sailUntilFuelM]
    apply except_bind_preserves project (body initial) _ (bodyFrame initial)
    intro value
    apply except_bind_preserves project (condition value) _ (conditionFrame value)
    intro finished
    cases finished with
    | false => exact ih value
    | true => exact pure_preserves project (Except.ok value)

theorem until_preserves {α π : Type} (project : State → π) (fuel : Nat)
    (condition : α → SailM Bool) (initial : α) (body : α → SailM α)
    (conditionFrame : ∀ value, Preserves project (condition value))
    (bodyFrame : ∀ value, Preserves project (body value)) :
    Preserves project (sailUntilFuelM fuel condition initial body : SailM α) := by
  induction fuel generalizing initial with
  | zero =>
    intro state
    rfl
  | succ fuel ih =>
    simp only [sailUntilFuelM]
    apply bind_preserves project (body initial) _ (bodyFrame initial)
    intro value
    apply bind_preserves project (condition value) _ (conditionFrame value)
    intro finished
    cases finished with
    | false => exact ih value
    | true => exact pure_preserves project value

theorem early_return_run_preserves {α π : Type} (project : State → π)
    (action : SailME α α) (frame : Preserves project action) :
    Preserves project (ArmFull.SailME.run action) := by
  unfold ArmFull.SailME.run PreSail.PreSailME.run
  apply bind_preserves project action _ frame
  intro result
  cases result with
  | ok value => exact pure_preserves project value
  | error error =>
    cases error with
    | inl error => exact throw_preserves project error
    | inr value => exact pure_preserves project value


theorem int_range_loop_preserves {ε σ β π : Type} (project : σ → π) (range : IntRange)
    (body : (index : Int) → index ∈ range → β → EStateM ε σ (ForInStep β))
    (bodyFrame : ∀ index member value, Preserves project (body index member value))
    (value : β) (index : Int) (aligned : (index - range.start) % range.step = 0) :
    Preserves project (IntRange.forIn'.loop range body value index aligned) := by
  induction value, index, aligned using IntRange.forIn'.loop.induct range with
  | case1 value index aligned member ih =>
    rw [IntRange.forIn'.loop.eq_1]
    simp only [dite_eq_left member]
    apply bind_preserves project (body index member value) _ (bodyFrame index member value)
    intro step
    cases step with
    | done value => exact pure_preserves project value
    | yield value => exact ih value
  | case2 value index aligned outside =>
    rw [IntRange.forIn'.loop.eq_1]
    simp only [dite_eq_right outside]
    exact pure_preserves project value

theorem int_range_loop_except_preserves {ε ε' σ β π : Type} (project : σ → π) (range : IntRange)
    (body : (index : Int) → index ∈ range → β → ExceptT ε' (EStateM ε σ) (ForInStep β))
    (bodyFrame : ∀ index member value, Preserves project (body index member value))
    (value : β) (index : Int) (aligned : (index - range.start) % range.step = 0) :
    Preserves project (IntRange.forIn'.loop (m := ExceptT ε' (EStateM ε σ)) range body value index
                                                    aligned) := by
  induction value, index, aligned using IntRange.forIn'.loop.induct range with
  | case1 value index aligned member ih =>
    rw [IntRange.forIn'.loop.eq_1]
    simp only [dite_eq_left member]
    apply except_bind_preserves project (body index member value) _ (bodyFrame index member value)
    intro step
    cases step with
    | done value => exact pure_preserves project (Except.ok (ε := ε') value)
    | yield value => exact ih value
  | case2 value index aligned outside =>
    rw [IntRange.forIn'.loop.eq_1]
    simp only [dite_eq_right outside]
    exact pure_preserves project (Except.ok (ε := ε') value)


theorem list_forM_preserves {ε σ α π : Type} (project : σ → π)
    (values : List α) (body : α → EStateM ε σ PUnit)
    (bodyFrame : ∀ value, Preserves project (body value)) :
    Preserves project (List.forM values body) := by
  induction values with
  | nil => exact pure_preserves project PUnit.unit
  | cons value values ih =>
    change Preserves project (EStateM.bind (body value) (fun _ => List.forM values body))
    apply bind_preserves project (body value) _ (bodyFrame value)
    intro ignored
    exact ih


theorem while_preserves {α π : Type} (project : State → π) (fuel : Nat)
    (condition : α → SailM Bool) (initial : α) (body : α → SailM α)
    (conditionFrame : ∀ value, Preserves project (condition value))
    (bodyFrame : ∀ value, Preserves project (body value)) :
    Preserves project (sailWhileFuelM fuel condition initial body : SailM α) := by
  induction fuel generalizing initial with
  | zero => intro state; rfl
  | succ fuel ih =>
    simp only [sailWhileFuelM]
    apply bind_preserves project (condition initial) _ (conditionFrame initial)
    intro keepGoing
    cases keepGoing with
    | false => exact pure_preserves project initial
    | true =>
      apply bind_preserves project (body initial) _ (bodyFrame initial)
      intro value
      exact ih value

theorem while_except_preserves {ρ α π : Type} (project : State → π) (fuel : Nat)
    (condition : α → SailME ρ Bool) (initial : α) (body : α → SailME ρ α)
    (conditionFrame : ∀ value, Preserves project (condition value))
    (bodyFrame : ∀ value, Preserves project (body value)) :
    Preserves project (sailWhileFuelM fuel condition initial body : SailME ρ α) := by
  induction fuel generalizing initial with
  | zero => intro state; rfl
  | succ fuel ih =>
    simp only [sailWhileFuelM]
    apply except_bind_preserves project (condition initial) _ (conditionFrame initial)
    intro keepGoing
    cases keepGoing with
    | false => exact pure_preserves project (Except.ok initial)
    | true =>
      apply except_bind_preserves project (body initial) _ (bodyFrame initial)
      intro value
      exact ih value

end IsaWitness.Std.Kit.Core.SourceLoopFrames
