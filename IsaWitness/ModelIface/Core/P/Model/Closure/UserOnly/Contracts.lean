/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.Closure.UserOnly.Contracts.Defs
import IsaWitness.ModelIface.Core.P.Model.Closure.UserOnly.Contracts.Defs
public import IsaWitness.ModelIface.Core.P.Model.Closure.Core

@[expose] public noncomputable section

/-! Contracts for Sail actions whose only errors are architectural exceptions. The normal and
exceptional predicates retain the state facts needed by subsequent model guards. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.Kit.Closure.UserOnly

set_option autoImplicit false

theorem userOnly_iff {α : Type} (action : SailM α) :
    UserOnly action ↔ Runs (fun _ => True) (fun _ _ => True) (fun _ _ => True) action := by
  unfold UserOnly
  rfl

theorem runs_iff {α : Type} {start : St → Prop} {normal : α → St → Prop}
    {exceptional : exception → St → Prop} {action : SailM α} :
    Runs start normal exceptional action ↔
      ∀ state, start state → Allowed normal exceptional (action state) := by
  unfold Runs
  rfl

theorem ofAlwaysOk {α : Type} {action : SailM α}
    (success : ∀ s, ∃ value t, action s = .ok value t) : UserOnly action := by
  apply (userOnly_iff _).2
  intro s _
  obtain ⟨value, t, outcome⟩ := success s
  rw [outcome]
  trivial

theorem pureRuns {α : Type} {start : St → Prop} {normal : α → St → Prop}
    {exceptional : exception → St → Prop} (value : α)
    (establish : ∀ state, start state → normal value state) :
    Runs start normal exceptional (pure value) := establish

theorem bindRuns {α β : Type} {start : St → Prop} {middle : α → St → Prop}
    {normal : β → St → Prop} {exceptional : exception → St → Prop}
    {action : SailM α} {next : α → SailM β}
    (first : Runs start middle exceptional action)
    (rest : ∀ a, Runs (middle a) normal exceptional (next a)) :
    Runs start normal exceptional (action >>= next) := by
  intro s hs
  have step := first s hs
  change Allowed normal exceptional (EStateM.bind action next s)
  cases outcome : action s with
  | ok a t =>
    rw [outcome] at step
    simpa only [EStateM.bind, outcome] using rest a t step
  | error fault t =>
    rw [outcome] at step
    cases fault with
    | User reason => simpa only [EStateM.bind, outcome, Allowed] using step
    | _ => exact False.elim step

theorem throwRuns {α : Type} {start : St → Prop} {normal : α → St → Prop}
    {exceptional : exception → St → Prop} (reason : exception)
    (establish : ∀ state, start state → exceptional reason state) :
    Runs start normal exceptional (sailThrow reason : SailM α) := establish

theorem readRuns {α : Type} {start : St → Prop} {normal : α → St → Prop}
    {exceptional : exception → St → Prop} (r : RegisterRef Regs α)
    (establish : ∀ state, start state → normal (r.get state.regs) state) :
    Runs start normal exceptional (readReg r : SailM α) := establish

theorem writeRuns {α : Type} {start : St → Prop} {normal : PUnit → St → Prop}
    {exceptional : exception → St → Prop} (r : RegisterRef Regs α) (value : α)
    (establish : ∀ state, start state → normal ⟨⟩ { state with regs := r.set value state.regs }) :
    Runs start normal exceptional (writeReg r value : SailM PUnit) := establish

theorem assertRuns {start : St → Prop} {normal : Unit → St → Prop}
    {exceptional : exception → St → Prop} (guard : Bool) (message : String)
    (establish : ∀ state, start state → guard = true ∧ normal () state) :
    Runs start normal exceptional (ArmFull.assert guard message) := by
  intro s hs
  obtain ⟨accepted, post⟩ := establish s hs
  simpa only [ArmFull.assert, PreSail.assert, accepted, Bool.true_eq, ite_true,
    pure, EStateM.pure, Allowed] using post

theorem catchRuns {α : Type} {start : St → Prop} {normal : α → St → Prop}
    {caught exceptional : exception → St → Prop}
    (action : SailM α) (handler : exception → SailM α)
    (first : Runs start normal caught action)
    (handled : ∀ reason, Runs (caught reason) normal exceptional (handler reason)) :
    Runs start normal exceptional (sailTryCatch action handler) := by
  intro s hs
  have step := first s hs
  cases outcome : action s with
  | ok a t =>
    rw [outcome] at step
    simp only [ArmFull.sailTryCatch, PreSail.sailTryCatch, EStateM.tryCatch, outcome]
    exact step
  | error fault t =>
    rw [outcome] at step
    cases fault with
    | User reason =>
      simp only [ArmFull.sailTryCatch, PreSail.sailTryCatch, EStateM.tryCatch, outcome]
      exact handled reason t step
    | _ => exact False.elim step

/-- A live loop invariant excludes zero fuel. A false test establishes the output postcondition. -/
theorem whileRuns {α : Type} (inv afterTest : Nat → α → St → Prop)
    (normal : α → St → Prop) (exceptional : exception → St → Prop)
    (cond : α → SailM Bool) (body : α → SailM α)
    (live : ∀ value state, ¬ inv 0 value state)
    (test : ∀ fuel value, Runs (inv (fuel + 1) value)
      (fun keep state => if keep then afterTest fuel value state else normal value state)
      exceptional (cond value))
    (step : ∀ fuel value, Runs (afterTest fuel value) (inv fuel) exceptional (body value))
    (fuel : Nat) (value : α) :
    Runs (inv fuel value) normal exceptional (sailWhileFuelM fuel cond value body) := by
  induction fuel generalizing value with
  | zero =>
    intro s hs
    exact False.elim (live value s hs)
  | succ fuel ih =>
    rw [sailWhileFuelM]
    refine bindRuns (test fuel value) fun keep => ?_
    cases keep
    · exact pureRuns value (fun _ hs => hs)
    · exact bindRuns (step fuel value) ih

/-- The repeat-until body and test must either produce the result or establish the invariant
at strictly less remaining fuel. -/
theorem untilRuns {α : Type} (inv afterBody : Nat → α → St → Prop)
    (normal : α → St → Prop) (exceptional : exception → St → Prop)
    (cond : α → SailM Bool) (body : α → SailM α)
    (live : ∀ value state, ¬ inv 0 value state)
    (step : ∀ fuel value, Runs (inv (fuel + 1) value) (afterBody fuel) exceptional (body value))
    (test : ∀ fuel value, Runs (afterBody fuel value)
      (fun done state => if done then normal value state else inv fuel value state)
      exceptional (cond value))
    (fuel : Nat) (value : α) :
    Runs (inv fuel value) normal exceptional (sailUntilFuelM fuel cond value body) := by
  induction fuel generalizing value with
  | zero =>
    intro s hs
    exact False.elim (live value s hs)
  | succ fuel ih =>
    rw [sailUntilFuelM]
    refine bindRuns (step fuel value) fun next => ?_
    refine bindRuns (test fuel next) fun done => ?_
    cases done
    · exact ih next
    · exact pureRuns next (fun _ hs => hs)


end IsaWitness.Std.Kit.Closure.UserOnly
end
