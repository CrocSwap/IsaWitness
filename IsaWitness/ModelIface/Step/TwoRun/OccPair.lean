/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.CycleChoice

/-!
# `ModelIface.Step.TwoRun.OccPair`: two-run choice agreement with unrelated data values (G4 TPI)

`CPair V Rv p q`: from two states agreeing on the registers `V` and with equal `choiceState` and
`choiceOcc`, two successful runs of `p` and `q` end agreeing on `V` and with equal `choiceState` and
`choiceOcc`, and their values are `Rv`-related. Unlike `ActionRequires`, the values need not be
equal: a value read from a register outside `V` is carried with `Rv := fun _ _ => True`, and the
closure (`cpair_bind`) then checks that no choice draw depends on it. Values that do steer a draw
come from `ActionRequires` leaves (`cpair_of_query_requires`, `Rv := Eq`). `ActionRequires`
itself is not changed or weakened.
-/

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.LocAlg
open IsaWitness.Std.UserView.CycleReads

set_option autoImplicit false

namespace IsaWitness.ModelIface.Step.TwoRun

variable [IsaWitness.ModelIface.Step.StepFacts]

/-- Two successful runs from `V`-agreeing states with equal choice inputs end `V`-agreeing, with
equal choice inputs and `Rv`-related values. -/
def CPair {α β : Type} (V : List Loc) (Rv : α → β → Prop) (p : SailM α) (q : SailM β) : Prop :=
  ∀ s₁ s₂, Agree V s₁.regs s₂.regs → s₁.choiceState = s₂.choiceState →
    s₁.choiceOcc = s₂.choiceOcc → ∀ v₁ t₁ v₂ t₂, p s₁ = .ok v₁ t₁ → q s₂ = .ok v₂ t₂ →
    Rv v₁ v₂ ∧ Agree V t₁.regs t₂.regs ∧ t₁.choiceState = t₂.choiceState ∧
      t₁.choiceOcc = t₂.choiceOcc

omit [IsaWitness.ModelIface.Step.StepFacts] in
theorem cpair_mono {α β : Type} {V : List Loc} {R R' : α → β → Prop} {p : SailM α} {q : SailM β}
    (h : CPair V R p q) (hR : ∀ a b, R a b → R' a b) : CPair V R' p q := by
  intro s₁ s₂ ha hc ho v₁ t₁ v₂ t₂ h₁ h₂
  obtain ⟨hv, rest⟩ := h s₁ s₂ ha hc ho v₁ t₁ v₂ t₂ h₁ h₂
  exact ⟨hR _ _ hv, rest⟩

omit [IsaWitness.ModelIface.Step.StepFacts] in
theorem cpair_pure {α β : Type} {V : List Loc} {R : α → β → Prop} (a : α) (b : β) (h : R a b) :
    CPair V R (pure a : SailM α) (pure b : SailM β) := by
  intro s₁ s₂ ha hc ho v₁ t₁ v₂ t₂ h₁ h₂
  simp only [pure, EStateM.pure, EStateM.Result.ok.injEq] at h₁ h₂
  obtain ⟨rfl, rfl⟩ := h₁
  obtain ⟨rfl, rfl⟩ := h₂
  exact ⟨h, ha, hc, ho⟩

omit [IsaWitness.ModelIface.Step.StepFacts] in
theorem cpair_bind {α β γ δ : Type} {V : List Loc} {R₁ : α → β → Prop} {R₂ : γ → δ → Prop}
    {p : SailM α} {q : SailM β} {f : α → SailM γ} {g : β → SailM δ}
    (hp : CPair V R₁ p q) (hf : ∀ a b, R₁ a b → CPair V R₂ (f a) (g b)) :
    CPair V R₂ (p >>= f) (q >>= g) := by
  intro s₁ s₂ ha hc ho v₁ t₁ v₂ t₂ h₁ h₂
  simp only [bind, EStateM.bind] at h₁ h₂
  cases e₁ : p s₁ with
  | error _ _ => rw [e₁] at h₁; cases h₁
  | ok a u₁ =>
    cases e₂ : q s₂ with
    | error _ _ => rw [e₂] at h₂; cases h₂
    | ok b u₂ =>
      rw [e₁] at h₁; rw [e₂] at h₂
      obtain ⟨hab, ha', hc', ho'⟩ := hp s₁ s₂ ha hc ho a u₁ b u₂ e₁ e₂
      exact hf a b hab u₁ u₂ ha' hc' ho' v₁ t₁ v₂ t₂ h₁ h₂

/-- A control leaf: a register query that needs only `reads ⊆ V` gives equal values. -/
theorem cpair_of_query_requires {α : Type} {reads V : List Loc} {p : SailM α}
    (hq : RegisterQuery p) (h : ActionRequires reads p) (hsub : ∀ l ∈ reads, l ∈ V) :
    CPair V Eq p p := by
  have hV : ActionRequires V p := by
    unfold ActionRequires at h ⊢
    exact fun W hW => h W (fun l hl => hW l (hsub l hl))
  intro s₁ s₂ ha hc ho v₁ t₁ v₂ t₂ h₁ h₂
  exact choiceAgree_of_query_requires hq hV ha hc ho h₁ h₂

omit [IsaWitness.ModelIface.Step.StepFacts] in
/-- A data leaf: an action that keeps registers, `choiceState` and `choiceOcc` on every successful
run pairs with itself for any value relation. -/
theorem cpair_of_keep {α : Type} {V : List Loc} {R : α → α → Prop} {p : SailM α}
    (hk : ∀ s v t, p s = .ok v t → queryInputs t = queryInputs s) (hR : ∀ a b, R a b) :
    CPair V R p p := by
  intro s₁ s₂ ha hc ho v₁ t₁ v₂ t₂ h₁ h₂
  have k₁ := hk _ _ _ h₁
  have k₂ := hk _ _ _ h₂
  simp only [queryInputs, Prod.mk.injEq] at k₁ k₂
  refine ⟨hR _ _, ?_, ?_, ?_⟩
  · rw [k₁.1, k₂.1]; exact ha
  · rw [k₁.2.1, k₂.2.1]; exact hc
  · rw [k₁.2.2, k₂.2.2]; exact ho

omit [IsaWitness.ModelIface.Step.StepFacts] in
/-- `occLabel n` draws the same label in both runs. -/
theorem cpair_occLabel {V : List Loc} (n : Nat) :
    CPair V Eq (occLabel n : SailM ChoiceLabel) (occLabel n) := by
  intro s₁ s₂ ha hc ho v₁ t₁ v₂ t₂ h₁ h₂
  simp only [occLabel] at h₁ h₂
  obtain ⟨rfl, rfl⟩ := h₁
  obtain ⟨rfl, rfl⟩ := h₂
  exact ⟨by rw [ho], ha, hc, by simp only [ho]⟩

omit [IsaWitness.ModelIface.Step.StepFacts] in
/-- A branch on a value both runs share. -/
theorem cpair_ite {α β : Type} {V : List Loc} {R : α → β → Prop} (c : Bool)
    {x₁ y₁ : SailM α} {x₂ y₂ : SailM β} (hx : CPair V R x₁ x₂) (hy : CPair V R y₁ y₂) :
    CPair V R (if c then x₁ else y₁) (if c then x₂ else y₂) := by
  cases c <;> simpa

end IsaWitness.ModelIface.Step.TwoRun
