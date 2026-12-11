/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
-- CORE: Generic forward invariants for successful state-monad returns, and explicit
-- impossibility of successful return. Error states are never silently framed.
public import IsaWitness.Std.Kit.Core.SourceLoopFrames
@[expose] public section
namespace IsaWitness.Std.Kit.Core.SuccessInvariant
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
abbrev State := SequentialState Regs oracleChoiceSource
def Preserves {ε σ α : Type} (project : σ → Prop) (action : EStateM ε σ α) : Prop :=
  ∀ before value after, action before = .ok value after → project before → project after
def NeverReturns {ε σ α : Type} (action : EStateM ε σ α) : Prop :=
  ∀ before value after, action before ≠ .ok value after
theorem from_all {ε σ α : Type} (project : σ → Prop) (action : EStateM ε σ α)
    (frame : IsaWitness.Std.Kit.Core.ObservationFrame.Preserves project action) : Preserves project action :=
  fun before value after actual invariant =>
    Eq.mpr (IsaWitness.Std.Kit.Core.ObservationFrame.success_projection project action frame before after value actual) invariant
theorem pure_preserves {ε σ α : Type} (project : σ → Prop) (value : α) :
    Preserves project (EStateM.pure value : EStateM ε σ α) :=
  from_all project _ (IsaWitness.Std.Kit.Core.ObservationFrame.pure_preserves project value)
theorem throw_preserves {ε σ α : Type} (project : σ → Prop) (error : ε) :
    Preserves project (EStateM.throw error : EStateM ε σ α) :=
  from_all project _ (IsaWitness.Std.Kit.Core.ObservationFrame.throw_preserves project error)
theorem never_throw {ε σ α : Type} (error : ε) :
    NeverReturns (EStateM.throw error : EStateM ε σ α) := by
  intro before value after actual
  cases actual
theorem error_not_ok {ε σ α : Type} (error : ε) (state : σ) :
    ∀ value : α, ∀ after, EStateM.Result.error error state ≠ EStateM.Result.ok value after := by
  intro value after actual
  cases actual
theorem never_preserves {ε σ α : Type} (project : σ → Prop) (action : EStateM ε σ α)
    (never : NeverReturns action) : Preserves project action :=
  fun before value after actual => False.elim (never before value after actual)
theorem bind_preserves {ε σ α β : Type} (project : σ → Prop)
    (action : EStateM ε σ α) (next : α → EStateM ε σ β)
    (first : Preserves project action) (rest : ∀ value, Preserves project (next value)) :
    Preserves project (EStateM.bind action next) := by
  intro before result after actual
  cases outcome : action before with
  | error error current => simp [EStateM.bind, outcome] at actual
  | ok value current =>
    have nextActual : next value current = .ok result after := by
      simpa only [EStateM.bind, outcome] using actual
    exact fun invariant => rest value current result after nextActual (first before value current outcome invariant)
theorem never_bind_right {ε σ α β : Type}
    (action : EStateM ε σ α) (next : α → EStateM ε σ β)
    (rest : ∀ value, NeverReturns (next value)) :
    NeverReturns (EStateM.bind action next) := by
  intro before result after actual
  cases outcome : action before with
  | error error current => simp [EStateM.bind, outcome] at actual
  | ok value current =>
    apply rest value current result after
    simpa only [EStateM.bind, outcome] using actual
theorem never_bind_left {ε σ α β : Type}
    (action : EStateM ε σ α) (next : α → EStateM ε σ β)
    (first : NeverReturns action) :
    NeverReturns (EStateM.bind action next) := by
  intro before result after actual
  cases outcome : action before with
  | error error current => simp [EStateM.bind, outcome] at actual
  | ok value current => exact first before value current outcome
theorem ite_preserves {ε σ α : Type} (project : σ → Prop)
    (condition : Prop) [Decidable condition] (yes no : EStateM ε σ α)
    (left : Preserves project yes) (right : Preserves project no) :
    Preserves project (ite condition yes no) := by
  split
  · exact left
  · exact right
theorem dite_preserves {ε σ α : Type} (project : σ → Prop)
    (condition : Prop) [Decidable condition] (yes : condition → EStateM ε σ α)
    (no : ¬condition → EStateM ε σ α)
    (left : ∀ h, Preserves project (yes h)) (right : ∀ h, Preserves project (no h)) :
    Preserves project (dite condition yes no) := by
  split
  · exact left _
  · exact right _
theorem map_preserves {ε σ α β : Type} (project : σ → Prop)
    (action : EStateM ε σ α) (f : α → β) (frame : Preserves project action) :
    Preserves project (EStateM.map f action) := by
  intro before value after actual
  cases outcome : action before with
  | error error current => simp [EStateM.map, outcome] at actual
  | ok input current =>
    simp only [EStateM.map, outcome] at actual
    cases actual
    exact frame before input after outcome
theorem except_bind_preserves {ε ε' σ α β : Type} (project : σ → Prop)
    (action : ExceptT ε' (EStateM ε σ) α) (next : α → ExceptT ε' (EStateM ε σ) β)
    (first : Preserves project action) (rest : ∀ value, Preserves project (next value)) :
    Preserves project (ExceptT.bind action next) := by
  unfold ExceptT.bind
  apply bind_preserves project action _ first
  intro result
  cases result with
  | error error => exact pure_preserves project (Except.error (α := β) error)
  | ok value => exact rest value
theorem except_lift_preserves {ε ε' σ α : Type} (project : σ → Prop)
    (action : EStateM ε σ α) (frame : Preserves project action) :
    Preserves project (ExceptT.lift action : ExceptT ε' (EStateM ε σ) α) := by
  unfold ExceptT.lift
  exact map_preserves project action Except.ok frame
theorem except_map_preserves {ε ε' σ α β : Type} (project : σ → Prop)
    (action : ExceptT ε' (EStateM ε σ) α) (f : α → β) (frame : Preserves project action) :
    Preserves project (ExceptT.map f action) := by
  unfold ExceptT.map
  apply bind_preserves project action _ frame
  intro result
  cases result with
  | error error => exact pure_preserves project (Except.error (α := β) error)
  | ok value => exact pure_preserves project (Except.ok (ε := ε') (f value))
theorem state_identity_preserves {ε σ α : Type} (project : σ → Prop) (action : EStateM ε σ α)
    (identity : ∀ state, (∃ value, action state = .ok value state) ∨
      (∃ error, action state = .error error state)) : Preserves project action :=
  from_all project action (IsaWitness.Std.Kit.Core.ObservationFrame.state_identity_preserves project action identity)
theorem success_projection {ε σ α : Type} (project : σ → Prop)
    (action : EStateM ε σ α) (frame : Preserves project action)
    (before after : σ) (value : α) (actual : action before = .ok value after) :
    project before → project after := frame before value after actual
theorem until_except_preserves {ρ α : Type} (project : State → Prop) (fuel : Nat)
    (condition : α → SailME ρ Bool) (initial : α) (body : α → SailME ρ α)
    (conditionFrame : ∀ value, Preserves project (condition value))
    (bodyFrame : ∀ value, Preserves project (body value)) :
    Preserves project (sailUntilFuelM fuel condition initial body : SailME ρ α) := by
  induction fuel generalizing initial with
  | zero => exact from_all project _ (fun state => rfl)
  | succ fuel ih =>
    simp only [sailUntilFuelM]
    apply except_bind_preserves project (body initial) _ (bodyFrame initial)
    intro value
    apply except_bind_preserves project (condition value) _ (conditionFrame value)
    intro finished
    cases finished with
    | false => exact ih value
    | true => exact pure_preserves project (Except.ok value)

theorem until_preserves {α : Type} (project : State → Prop) (fuel : Nat)
    (condition : α → SailM Bool) (initial : α) (body : α → SailM α)
    (conditionFrame : ∀ value, Preserves project (condition value))
    (bodyFrame : ∀ value, Preserves project (body value)) :
    Preserves project (sailUntilFuelM fuel condition initial body : SailM α) := by
  induction fuel generalizing initial with
  | zero => exact from_all project _ (fun state => rfl)
  | succ fuel ih =>
    simp only [sailUntilFuelM]
    apply bind_preserves project (body initial) _ (bodyFrame initial)
    intro value
    apply bind_preserves project (condition value) _ (conditionFrame value)
    intro finished
    cases finished with
    | false => exact ih value
    | true => exact pure_preserves project value

theorem early_return_run_preserves {α : Type} (project : State → Prop)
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


theorem int_range_loop_preserves {ε σ β : Type} (project : σ → Prop) (range : IntRange)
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

theorem int_range_loop_except_preserves {ε ε' σ β : Type} (project : σ → Prop) (range : IntRange)
    (body : (index : Int) → index ∈ range → β → ExceptT ε' (EStateM ε σ) (ForInStep β))
    (bodyFrame : ∀ index member value, Preserves project (body index member value))
    (value : β) (index : Int) (aligned : (index - range.start) % range.step = 0) :
    Preserves project (IntRange.forIn'.loop (m := ExceptT ε' (EStateM ε σ)) range body value index aligned) := by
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


theorem list_forM_preserves {ε σ α : Type} (project : σ → Prop)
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


theorem while_preserves {α : Type} (project : State → Prop) (fuel : Nat)
    (condition : α → SailM Bool) (initial : α) (body : α → SailM α)
    (conditionFrame : ∀ value, Preserves project (condition value))
    (bodyFrame : ∀ value, Preserves project (body value)) :
    Preserves project (sailWhileFuelM fuel condition initial body : SailM α) := by
  induction fuel generalizing initial with
  | zero => exact from_all project _ (fun state => rfl)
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

theorem while_except_preserves {ρ α : Type} (project : State → Prop) (fuel : Nat)
    (condition : α → SailME ρ Bool) (initial : α) (body : α → SailME ρ α)
    (conditionFrame : ∀ value, Preserves project (condition value))
    (bodyFrame : ∀ value, Preserves project (body value)) :
    Preserves project (sailWhileFuelM fuel condition initial body : SailME ρ α) := by
  induction fuel generalizing initial with
  | zero => exact from_all project _ (fun state => rfl)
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



/-- An outer error remains an error through mapping; an inner Except error is
still an ordinary return and is deliberately not covered by this law. -/
theorem never_map {ε σ α β : Type} (action : EStateM ε σ α) (mapping : α → β)
    (never : NeverReturns action) : NeverReturns (EStateM.map mapping action) := by
  intro before value after actual
  cases outcome : action before with
  | error error current => simp [EStateM.map, outcome] at actual
  | ok input current => exact never before input current outcome
theorem never_except_lift {ε ε' σ α : Type} (action : EStateM ε σ α)
    (never : NeverReturns action) :
    NeverReturns (ExceptT.lift action : ExceptT ε' (EStateM ε σ) α) := by
  unfold ExceptT.lift
  exact never_map action Except.ok never
theorem never_except_map {ε ε' σ α β : Type}
    (action : ExceptT ε' (EStateM ε σ) α) (mapping : α → β)
    (never : NeverReturns action) : NeverReturns (ExceptT.map mapping action) := by
  unfold ExceptT.map
  exact never_bind_left action _ never
theorem never_except_bind_left {ε ε' σ α β : Type}
    (action : ExceptT ε' (EStateM ε σ) α) (next : α → ExceptT ε' (EStateM ε σ) β)
    (never : NeverReturns action) : NeverReturns (ExceptT.bind action next) := by
  unfold ExceptT.bind
  exact never_bind_left action _ never
/-- A lifted prefix cannot return an inner Except error, so a nonreturning
continuation suffices. This law intentionally requires lift, not arbitrary ExceptT. -/
theorem never_except_bind_lift {ε ε' σ α β : Type}
    (action : EStateM ε σ α) (next : α → ExceptT ε' (EStateM ε σ) β)
    (rest : ∀ value, NeverReturns (next value)) :
    NeverReturns (ExceptT.bind (m := EStateM ε σ) (ExceptT.lift (m := EStateM ε σ) action) next) := by
  intro before result after actual
  simp only [ExceptT.bind, ExceptT.lift, ExceptT.mk, EStateM.instMonad, Bind.bind, Functor.map] at actual
  cases outcome : action before with
  | error error current => simp [EStateM.bind, EStateM.map, outcome] at actual
  | ok value current =>
    apply rest value current result after
    simpa [ExceptT.bindCont, EStateM.bind, EStateM.map, outcome] using actual


/-- Excluding an inner Except error is essential before using a nonreturning
continuation: an early return would otherwise bypass that continuation. -/
def NoEarlyError {ε ε' σ α : Type} (action : ExceptT ε' (EStateM ε σ) α) : Prop :=
  ∀ before error after, action before ≠ .ok (.error error) after
theorem ok_not_inner_error {ε ε' σ α : Type} (value : α) (state : σ) :
    ∀ error after, (EStateM.Result.ok (Except.ok value) state : EStateM.Result ε σ (Except ε' α)) ≠
      .ok (.error error) after := by
  intro error after actual
  cases actual
theorem never_except_bind_right {ε ε' σ α β : Type}
    (action : ExceptT ε' (EStateM ε σ) α) (next : α → ExceptT ε' (EStateM ε σ) β)
    (noEarly : NoEarlyError action) (rest : ∀ value, NeverReturns (next value)) :
    NeverReturns (ExceptT.bind action next) := by
  intro before result after actual
  unfold ExceptT.bind ExceptT.mk at actual
  change EStateM.bind action (ExceptT.bindCont next) before = .ok result after at actual
  cases outcome : action before with
  | error error current => simp [EStateM.bind, outcome] at actual
  | ok value current =>
    cases value with
    | error error => exact noEarly before error current outcome
    | ok value =>
      apply rest value current result after
      simpa [EStateM.bind, ExceptT.bindCont, outcome] using actual

theorem state_implication_preserves {ε σ α : Type} (project : σ → Prop) (action : EStateM ε σ α)
    (step : ∀ before, project before → project (IsaWitness.Std.Kit.Core.ObservationFrame.stateOf (action before))) :
    Preserves project action := by
  intro before value after actual invariant
  have result := step before invariant
  simpa only [actual, IsaWitness.Std.Kit.Core.ObservationFrame.stateOf] using result
end IsaWitness.Std.Kit.Core.SuccessInvariant
