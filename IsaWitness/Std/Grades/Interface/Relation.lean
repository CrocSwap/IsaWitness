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


/-! ## D1 Fix Additions: Well-Formed Policies & Progress Equivalence (Additive)

Closes Reviewer-2 HIGH-1 (progress equivalence) and HIGH-2 (well-formed
location-based policies ruling out arbitrary `eqPolicy` / `False` relations)
without modifying frozen lines above.
-/

/-- A `SecPolicy` is well-formed iff it is constructed by `SecPolicy.ofLocs`
    from a finite list of public `Loc`s and a public physical-memory predicate
    (ruling out arbitrary whole-state equality or `False` policies). -/
def SecPolicy.WellFormed (π : SecPolicy) : Prop :=
  ∃ (pub : List Loc) (pubMem : Nat → Prop), π = SecPolicy.ofLocs pub pubMem

/-- Halt/return predicate is low-determined under policy `π` and invariant `inv`:
    two low-equivalent valid states halt together or continue together. -/
def HaltLowDet (π : SecPolicy) (inv halt : State → Prop) : Prop :=
  ∀ s₁ s₂ : State, inv s₁ → inv s₂ → LowEq π s₁ s₂ → (halt s₁ ↔ halt s₂)

/-- **Full policy-updating single-cycle two-run contract** (`TwoRunStepFullP`):
    ranges strictly over `SecPolicy.ofLocs` policies (HIGH-2) and combines
    `TwoRunStepP` with step-progress equivalence (HIGH-1: one state can step
    iff the other can). -/
def TwoRunStepFullP (step : StepRel)
    (pub : List Loc) (pubMem : Nat → Prop)
    (pub' : List Loc) (pubMem' : Nat → Prop)
    (inv : State → Prop) : Prop :=
  TwoRunStepP step (SecPolicy.ofLocs pub pubMem) (SecPolicy.ofLocs pub' pubMem') inv ∧
  (∀ s₁ s₂ : State,
    inv s₁ → inv s₂ → LowEq (SecPolicy.ofLocs pub pubMem) s₁ s₂ →
    ((∃ t₁, step s₁ t₁) ↔ (∃ t₂, step s₂ t₂)))

/-- Fixed-policy specialization of `TwoRunStepFullP`. -/
def TwoRunStepFull (step : StepRel)
    (pub : List Loc) (pubMem : Nat → Prop) (inv : State → Prop) : Prop :=
  TwoRunStepFullP step pub pubMem pub pubMem inv


/-! ## HIGH-E / MED-6 Addition: Entry Invariant Admissibility (`InvAdmissible`) -/

/-- **Entry Invariant Admissibility (G1c, HIGH-E + MED-6 closed)**:
    1. Distinct-secret non-vacuity: there exist two `inv`-valid, `LowEq π`
       states differing on at least one secret physical byte (`¬ π.pubMem pa`),
       ruling out `inv := False`, singleton-secret `inv`, and `pubMem := True`.
    2. Secret-independence of `inv`: `inv` is closed under `LowEq π` (so `inv`
       cannot constrain any secret location). -/
def InvAdmissible (π : SecPolicy) (inv : State → Prop) : Prop :=
  (∃ s₁ s₂ : State, inv s₁ ∧ inv s₂ ∧ LowEq π s₁ s₂ ∧
    ∃ pa : Nat, ¬ π.pubMem pa ∧ s₁.mem.get? pa ≠ s₂.mem.get? pa) ∧
  (∀ s₁ s₂ : State, inv s₁ → LowEq π s₁ s₂ → inv s₂)


/-! ## MED-13 Addition: `InvAdmissibleV2` (Memory OR Register Secrets) -/

/-- **Entry Invariant Admissibility V2 (G1c, MED-13 closed)**:
    Supports BOTH memory secrets AND register-only secrets (e.g. keys passed in
    `x0..x7` or `V` registers):
    1. Distinct-secret non-vacuity: there exist two `inv`-valid, `LowEq π`
       states differing on either a secret memory byte (`¬ π.pubMem pa`) OR a
       secret register location (`l ∉ π.pubLocs ∧ l.copy s₁.regs s₂.regs ≠ s₂.regs`).
    2. Secret-independence: `inv` is closed under `LowEq π`. -/
def InvAdmissibleV2 (pub : List Loc) (pubMem : Nat → Prop) (inv : State → Prop) : Prop :=
  let π := SecPolicy.ofLocs pub pubMem
  (∃ s₁ s₂ : State, inv s₁ ∧ inv s₂ ∧ LowEq π s₁ s₂ ∧
    ((∃ pa : Nat, ¬ pubMem pa ∧ s₁.mem.get? pa ≠ s₂.mem.get? pa) ∨
     (∃ l : Loc, l ∉ pub ∧ l.copy s₁.regs s₂.regs ≠ s₂.regs))) ∧
  (∀ s₁ s₂ : State, inv s₁ → LowEq π s₁ s₂ → inv s₂)

end IsaWitness.Std.Grades
