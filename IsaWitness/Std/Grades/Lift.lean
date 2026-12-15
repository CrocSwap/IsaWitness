/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Grades.Interface.CT0

/-!
# Observer Coverage & Multi-Step CT0 Lifting Lemmas (D1634, Deliverable 1)

Proves:
1. `gradeSlot_eq_some_eraseValue`: every architectural event (including explicit
   stores and exceptions/faults) maps to `some (gradeEraseValue e)`.
2. `gradeCovered_all`: every event list is `GradeCovered`.
3. `ct0_of_twoRunStepP_seq`: inductive lift from policy-updating `TwoRunStepP`
   along a policy sequence `πs : Nat → SecPolicy` to multi-step `CT0`.
4. `ct0_of_twoRunStep`: fixed-policy specialization `TwoRunStep → CT0`.
-/
public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1
open IsaWitness.Std
namespace IsaWitness.Std.Grades
set_option autoImplicit false

theorem gradeSlot_eq_some_eraseValue (e : Event) :
    gradeSlot e = some (gradeEraseValue e) := by
  cases e <;> rfl

theorem gradeCovered_all (es : List Event) : GradeCovered es := by
  unfold GradeCovered
  intro hmem
  rw [List.mem_map] at hmem
  rcases hmem with ⟨e, _, he⟩
  rw [gradeSlot_eq_some_eraseValue] at he
  simp at he

theorem gradeCut_of_append {s t : State} {es : List Event}
    (happ : t.events.toList = s.events.toList ++ es) : GradeCut s t es :=
  ⟨happ, gradeCovered_all es⟩

/-- Inductive lift from a sequence of policy-updating `TwoRunStepP` steps
    `πs k → πs (k + 1)` to `n`-step trace equality. -/
theorem traceEq_of_twoRunStepP_seq {step : StepRel} {πs : Nat → SecPolicy}
    {inv : State → Prop}
    (hstep : ∀ k, TwoRunStepP step (πs k) (πs (k + 1)) inv) :
    ∀ (n k : Nat) (s₁ s₂ t₁ t₂ : State) (obs₁ obs₂ : TraceObs),
      inv s₁ → inv s₂ → LowEq (πs k) s₁ s₂ →
      RunN step n s₁ t₁ obs₁ → RunN step n s₂ t₂ obs₂ →
      obs₁ = obs₂ := by
  intro n
  induction n with
  | zero =>
    intro k s₁ s₂ t₁ t₂ obs₁ obs₂ _ _ _ hr₁ hr₂
    cases hr₁; cases hr₂; rfl
  | succ n ih =>
    intro k s₁ s₂ t₁ t₂ obs₁ obs₂ hi₁ hi₂ hlow hr₁ hr₂
    cases hr₁ with
    | succ hs₁ hr₁' =>
      cases hr₂ with
      | succ hs₂ hr₂' =>
        have ⟨hobs, hlow', him₁, him₂⟩ := hstep k _ _ _ _ hi₁ hi₂ hlow hs₁ hs₂
        have htail := ih (k + 1) _ _ _ _ _ _ him₁ him₂ hlow' hr₁' hr₂'
        rw [hobs, htail]

/-- **Multi-step CT0 lift**: fixed-policy `TwoRunStep` implies `CT0`. -/
theorem ct0_of_twoRunStep {step : StepRel} {π : SecPolicy} {inv : State → Prop}
    (hstep : TwoRunStep step π inv) : CT0 step π inv := by
  intro n s₁ s₂ t₁ t₂ obs₁ obs₂ hi₁ hi₂ hlow hr₁ hr₂
  exact traceEq_of_twoRunStepP_seq (πs := fun _ => π) (fun _ => hstep)
    n 0 s₁ s₂ t₁ t₂ obs₁ obs₂ hi₁ hi₂ hlow hr₁ hr₂

end IsaWitness.Std.Grades
