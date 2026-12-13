/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.ObservationFrame.Defs
import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.ObservationFrame.Defs
-- CORE: Generic projection-preservation algebra for every result of a state/error monad.
-- No source operation, machine configuration, success, termination or deployment witness is
-- assumed.
public import Sail

@[expose] public noncomputable section
namespace IsaWitness.Std.Kit.Core.ObservationFrame
theorem pure_preserves {ε σ α ρ : Type} (project : σ → ρ) (value : α) :
    Preserves project (EStateM.pure value : EStateM ε σ α) := by
  intro state
  rfl

theorem throw_preserves {ε σ α ρ : Type} (project : σ → ρ) (error : ε) :
    Preserves project (EStateM.throw error : EStateM ε σ α) := by
  intro state
  rfl

theorem bind_preserves {ε σ α β ρ : Type} (project : σ → ρ)
    (action : EStateM ε σ α) (next : α → EStateM ε σ β)
    (first : Preserves project action) (rest : ∀ value, Preserves project (next value)) :
    Preserves project (EStateM.bind action next) := by
  intro state
  have before := first state
  cases outcome : action state with
  | error error current =>
    simpa only [EStateM.bind, outcome, stateOf] using before
  | ok value current =>
    have after := rest value current
    simp only [outcome, stateOf] at before
    simpa only [EStateM.bind, outcome] using after.trans before

theorem tryCatch_preserves {ε σ α ρ δ : Type} [EStateM.Backtrackable δ σ] (project : σ → ρ)
    (action : EStateM ε σ α) (handler : ε → EStateM ε σ α)
    (first : Preserves project action) (rest : ∀ error, Preserves project (handler error))
    (restoreFrame : ∀ initial current, project current = project initial →
      project (EStateM.Backtrackable.restore current (EStateM.Backtrackable.save initial)) = project
          initial) :
    Preserves project (EStateM.tryCatch action handler) := by
  intro state
  have before := first state
  cases outcome : action state with
  | ok value current =>
    simpa only [EStateM.tryCatch, outcome, stateOf] using before
  | error error current =>
    have after := rest error (EStateM.Backtrackable.restore current
                    (EStateM.Backtrackable.save state))
    simp only [outcome, stateOf] at before
    simpa only [EStateM.tryCatch, outcome] using after.trans (restoreFrame state current before)

theorem ite_preserves {ε σ α ρ : Type} (project : σ → ρ)
    (condition : Prop) [Decidable condition] (yes no : EStateM ε σ α)
    (left : Preserves project yes) (right : Preserves project no) :
    Preserves project (ite condition yes no) := by
  split
  · exact left
  · exact right

theorem dite_preserves {ε σ α ρ : Type} (project : σ → ρ)
    (condition : Prop) [Decidable condition]
    (yes : condition → EStateM ε σ α) (no : ¬condition → EStateM ε σ α)
    (left : ∀ h, Preserves project (yes h)) (right : ∀ h, Preserves project (no h)) :
    Preserves project (dite condition yes no) := by
  split
  · exact left _
  · exact right _

theorem success_projection {ε σ α ρ : Type} (project : σ → ρ)
    (action : EStateM ε σ α) (frame : Preserves project action)
    (before after : σ) (value : α) (actual : action before = .ok value after) :
    project after = project before := by
  simpa only [actual, stateOf] using frame before

theorem except_bind_preserves {ε ε' σ α β ρ : Type} (project : σ → ρ)
    (action : ExceptT ε' (EStateM ε σ) α) (next : α → ExceptT ε' (EStateM ε σ) β)
    (first : Preserves project action) (rest : ∀ value, Preserves project (next value)) :
    Preserves project (ExceptT.bind action next) := by
  unfold ExceptT.bind
  apply bind_preserves project action (ExceptT.bindCont next) first
  intro result
  cases result with
  | error error => exact pure_preserves project (Except.error (α := β) error)
  | ok value => exact rest value


theorem map_preserves {ε σ α β ρ : Type} (project : σ → ρ)
    (action : EStateM ε σ α) (f : α → β) (frame : Preserves project action) :
    Preserves project (EStateM.map f action) := by
  intro state
  have before := frame state
  cases outcome : action state with
  | ok value current => simpa only [EStateM.map, outcome, stateOf] using before
  | error error current => simpa only [EStateM.map, outcome, stateOf] using before

theorem except_lift_preserves {ε ε' σ α ρ : Type} (project : σ → ρ)
    (action : EStateM ε σ α) (frame : Preserves project action) :
    Preserves project (ExceptT.lift action : ExceptT ε' (EStateM ε σ) α) := by
  unfold ExceptT.lift
  exact map_preserves project action Except.ok frame


theorem except_map_preserves {ε ε' σ α β ρ : Type} (project : σ → ρ)
    (action : ExceptT ε' (EStateM ε σ) α) (f : α → β) (frame : Preserves project action) :
    Preserves project (ExceptT.map f action) := by
  unfold ExceptT.map
  apply bind_preserves project action _ frame
  intro result
  cases result with
  | error error => exact pure_preserves project (Except.error (α := β) error)
  | ok value => exact pure_preserves project (Except.ok (ε := ε') (f value))


theorem state_identity_preserves {ε σ α ρ : Type} (project : σ → ρ) (action : EStateM ε σ α)
    (identity : ∀ state, (∃ value, action state = .ok value state) ∨
      (∃ error, action state = .error error state)) : Preserves project action := by
  intro state
  rcases identity state with ⟨value, actual⟩ | ⟨error, actual⟩ <;>
    simp only [actual, stateOf]

end IsaWitness.Std.Kit.Core.ObservationFrame
