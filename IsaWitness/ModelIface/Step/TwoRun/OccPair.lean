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

`CPair` is a both-succeed relation: it says nothing when exactly one run fails. A consumer that
needs both runs to succeed or fail together must get that separately (burn-5 A1 M1).
-/

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.LocAlg
open IsaWitness.Std.UserView.CycleReads

set_option autoImplicit false
set_option linter.unusedSimpArgs false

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
/-- A labelled draw reads only `choiceState` at the label: equal values. -/
theorem cpair_chooseAt {V : List Loc} (q : Sail.Primitive) (l : ChoiceLabel) :
    CPair V Eq (Sail.ConcurrencyInterfaceV1.PreSail.chooseAt q l : SailM q.reflect)
      (Sail.ConcurrencyInterfaceV1.PreSail.chooseAt q l) := by
  intro s₁ s₂ ha hc ho v₁ t₁ v₂ t₂ h₁ h₂
  simp only [Sail.ConcurrencyInterfaceV1.PreSail.chooseAt, bind, EStateM.bind, get,
    getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, EStateM.Result.ok.injEq] at h₁ h₂
  obtain ⟨rfl, rfl⟩ := h₁
  obtain ⟨rfl, rfl⟩ := h₂
  exact ⟨by rw [hc], ha, hc, ho⟩

omit [IsaWitness.ModelIface.Step.StepFacts] in
/-- Reading a register: the values are related by whatever `V`-agreement gives (`R`). -/
theorem cpair_readReg {α : Type} {V : List Loc} {R : α → α → Prop} (r : RegisterRef Regs α)
    (hR : ∀ a b, Agree V a b → R (r.get a) (r.get b)) :
    CPair V R (readReg r : SailM α) (readReg r) := by
  intro s₁ s₂ ha hc ho v₁ t₁ v₂ t₂ h₁ h₂
  simp only [readReg, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure,
    EStateM.pure, EStateM.Result.ok.injEq] at h₁ h₂
  obtain ⟨rfl, rfl⟩ := h₁
  obtain ⟨rfl, rfl⟩ := h₂
  exact ⟨hR _ _ ha, ha, hc, ho⟩

/-- `PSTATE` values agreeing on `EL` and `nRW` (the only `PSTATE` fields a draw may depend on). -/
def PsEq (a b : ProcState) : Prop := a.EL = b.EL ∧ a.nRW = b.nRW

theorem cpair_readPstate {V : List Loc} (hel : Loc.pstate .EL ∈ V) (hnrw : Loc.pstate .nRW ∈ V) :
    CPair V PsEq (readReg Register.PSTATE : SailM ProcState) (readReg Register.PSTATE) :=
  cpair_readReg _ fun _ _ ha =>
    ⟨SimdAccess.agree_pstateField ha .EL hel, SimdAccess.agree_pstateField ha .nRW hnrw⟩

omit [IsaWitness.ModelIface.Step.StepFacts] in
/-- A branch on a value both runs share. -/
theorem cpair_ite {α β : Type} {V : List Loc} {R : α → β → Prop} (c : Bool)
    {x₁ y₁ : SailM α} {x₂ y₂ : SailM β} (hx : CPair V R x₁ x₂) (hy : CPair V R y₁ y₂) :
    CPair V R (if c then x₁ else y₁) (if c then x₂ else y₂) := by
  cases c <;> simpa

omit [IsaWitness.ModelIface.Step.StepFacts] in
theorem cpair_bind_chooseAt {V : List Loc} {γ δ : Type} {R : γ → δ → Prop} (q : Sail.Primitive)
    (l : ChoiceLabel)
    {f : q.reflect → SailM γ} {g : q.reflect → SailM δ} (hk : ∀ a, CPair V R (f a) (g a)) :
    CPair V R (PreSail.chooseAt q l >>= f) (PreSail.chooseAt q l >>= g) :=
  cpair_bind (cpair_chooseAt q l) (fun a b h => h ▸ hk a)

/-- A per-run keep: every successful run leaves registers, `choiceState` and `choiceOcc` as they
were. -/
def Keep {α : Type} (p : SailM α) : Prop :=
  ∀ s v t, p s = .ok v t → queryInputs t = queryInputs s

omit [IsaWitness.ModelIface.Step.StepFacts] in
theorem keep_pure {α : Type} (a : α) : Keep (pure a : SailM α) := by
  intro s v t h
  simp only [pure, EStateM.pure, EStateM.Result.ok.injEq] at h
  rw [h.2]

omit [IsaWitness.ModelIface.Step.StepFacts] in
theorem keep_bind {α β : Type} {p : SailM α} {f : α → SailM β} (hp : Keep p)
    (hf : ∀ a, Keep (f a)) : Keep (p >>= f) := by
  intro s v t h
  simp only [bind, EStateM.bind] at h
  cases e : p s with
  | error _ _ => rw [e] at h; cases h
  | ok a u => rw [e] at h; exact (hf a _ _ _ h).trans (hp _ _ _ e)

omit [IsaWitness.ModelIface.Step.StepFacts] in
theorem keep_readReg {α : Type} (r : RegisterRef Regs α) : Keep (readReg r : SailM α) := by
  intro s v t h
  have e : (readReg r : SailM α) s = .ok (r.get s.regs) s := rfl
  rw [e] at h
  cases h
  rfl

omit [IsaWitness.ModelIface.Step.StepFacts] in
theorem keep_ite {α : Type} (c : Prop) [Decidable c] {x y : SailM α} (hx : Keep x) (hy : Keep y) :
    Keep (if c then x else y) := by
  split <;> assumption

omit [IsaWitness.ModelIface.Step.StepFacts] in
theorem cpair_of_keep2 {V : List Loc} {α β : Type} {p : SailM α} {q : SailM β} (hp : Keep p)
    (hq : Keep q) :
    CPair V (fun _ _ => True) p q := by
  intro s₁ s₂ ha hc ho v₁ t₁ v₂ t₂ h₁ h₂
  have k₁ := hp _ _ _ h₁
  have k₂ := hq _ _ _ h₂
  simp only [queryInputs, Prod.mk.injEq] at k₁ k₂
  refine ⟨trivial, ?_, ?_, ?_⟩
  · rw [k₁.1, k₂.1]; exact ha
  · rw [k₁.2.1, k₂.2.1]; exact hc
  · rw [k₁.2.2, k₂.2.2]; exact ho

omit [IsaWitness.ModelIface.Step.StepFacts] in
/-- A branch on values the runs need not share: all four pairings. -/
theorem cpair_ite_any {V : List Loc} {α β : Type} {R : α → β → Prop} (c₁ c₂ : Prop)
    [Decidable c₁] [Decidable c₂]
    {x₁ y₁ : SailM α} {x₂ y₂ : SailM β} (hxx : CPair V R x₁ x₂) (hxy : CPair V R x₁ y₂)
    (hyx : CPair V R y₁ x₂) (hyy : CPair V R y₁ y₂) :
    CPair V R (if c₁ then x₁ else y₁) (if c₂ then x₂ else y₂) := by
  by_cases h₁ : c₁ <;> by_cases h₂ : c₂ <;> simp only [h₁, h₂, ite_true, ite_false] <;> assumption

end IsaWitness.ModelIface.Step.TwoRun
