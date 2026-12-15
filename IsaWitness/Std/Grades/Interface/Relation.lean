/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Grades.Interface.Observer

/-!
# Security Grades Low-Equivalence Relation & Two-Run Step Interface (D1634, [F])

Chip-agnostic public/secret state policy (`SecPolicy`, `SecPolicy.ofLocs`),
low-equivalence (`LowEq`), policy-updating single-cycle two-run contract
(`TwoRunStepP`), and fixed-policy specialization (`TwoRunStep`).
-/
@[expose] public noncomputable section
open IsaWitness.Std
namespace IsaWitness.Std.Grades
set_option autoImplicit false

/-- Security label: public (observable) vs secret (confidential). -/
inductive SecLabel where
  | pub
  | sec
  deriving DecidableEq, Repr

/-- Security policy classifying architectural state locations. -/
structure SecPolicy where
  /-- Public physical byte addresses (code, page tables, public buffers). -/
  pubMem : Nat → Prop
  /-- Public architectural register and oracle-choice agreement predicate. -/
  pubRegEq : State → State → Prop

/-- Concrete policy built from a list of public `Loc`s (matching `Prog.Reads` /
    `Agree` in `IsaWitness.ModelIface.Core.Interface.Vocab`) plus public
    physical memory and oracle choice-stream agreement (`choiceState`,
    `choiceOcc`). -/
def SecPolicy.ofLocs (pub : List Loc) (pubMem : Nat → Prop) : SecPolicy :=
  { pubMem := pubMem
  , pubRegEq := fun s₁ s₂ =>
      Agree pub s₁.regs s₂.regs ∧
      s₁.choiceState = s₂.choiceState ∧
      s₁.choiceOcc = s₂.choiceOcc }

/-- Low-equivalence of two states under policy `π`: PC matches, public
    registers/choices match, and every public physical byte matches. -/
def LowEq (π : SecPolicy) (s₁ s₂ : State) : Prop :=
  s₁.regs._PC = s₂.regs._PC ∧
  π.pubRegEq s₁ s₂ ∧
  ∀ pa : Nat, π.pubMem pa → s₁.mem.get? pa = s₂.mem.get? pa

/-- **Policy-updating single-cycle two-run non-interference contract** (`π → π'`):
    under invariant `inv`, `LowEq π` inputs step to identical `gradeCycleObs`
    (covering PC, fetches, walks, explicit loads, explicit stores with payload
    erased, faults/exceptions, barriers) and preserve `LowEq π'` and `inv`. -/
def TwoRunStepP (step : StepRel) (π π' : SecPolicy) (inv : State → Prop) : Prop :=
  ∀ s₁ s₂ t₁ t₂ : State,
    inv s₁ → inv s₂ → LowEq π s₁ s₂ →
    step s₁ t₁ → step s₂ t₂ →
    gradeCycleObs s₁ t₁ = gradeCycleObs s₂ t₂ ∧ LowEq π' t₁ t₂ ∧ inv t₁ ∧ inv t₂

/-- Fixed-policy single-cycle two-run non-interference contract (`π' = π`). -/
def TwoRunStep (step : StepRel) (π : SecPolicy) (inv : State → Prop) : Prop :=
  TwoRunStepP step π π inv

end IsaWitness.Std.Grades
