/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Grades.Interface.Relation

/-!
# CT0 Architectural Constant-Time Interface (D1634, Deliverable 1, [F])

Chip-agnostic multi-step architectural constant-time statement: low-equivalent
initial states under `inv` produce identical per-cycle observation traces
(PC, fetch/walk/load/store addresses & sizes, faults/exceptions, barriers,
cache ops — write payloads erased).
-/
@[expose] public noncomputable section
open IsaWitness.Std
namespace IsaWitness.Std.Grades
set_option autoImplicit false

/-- **CT0 (Architectural Constant-Time)**:
    Every `n`-step run from `inv`-valid, `LowEq π` states produces identical
    `TraceObs` (PC and payload-erased architectural event deltas). -/
def CT0 (step : StepRel) (π : SecPolicy) (inv : State → Prop) : Prop :=
  ∀ (n : Nat) (s₁ s₂ t₁ t₂ : State) (obs₁ obs₂ : TraceObs),
    inv s₁ → inv s₂ → LowEq π s₁ s₂ →
    RunN step n s₁ t₁ obs₁ → RunN step n s₂ t₂ obs₂ →
    obs₁ = obs₂

end IsaWitness.Std.Grades
