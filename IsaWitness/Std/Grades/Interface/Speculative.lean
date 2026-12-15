/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Grades.Interface.CT0
public import IsaWitness.Std.Grades.Interface.Config

/-!
# CT-S0 (Structural Decided Profile) & CT-S1 (Speculative CT0 Interface) (D1640, [F])

- `CT_S0`: structural decided checks per variant (`v1_bcb`, `v2_bhb`, `v4_ssb`,
  `sls`) over the reviewed `CodeImage` bytes of the reachable code closure
  (NOT a speculative semantics).
- `CT_S1`: speculative CT0 over a bounded mispredict window (`SpecModel`, OPEN).
-/
@[expose] public noncomputable section
open IsaWitness.Std
namespace IsaWitness.Std.Grades
set_option autoImplicit false

/-- Speculative variant tags for the CT-S0 structural profile. -/
inductive SpecVariant where
  | v1_bcb
  | v2_bhb
  | v4_ssb
  | sls
  deriving DecidableEq, Repr

/-- Pinned reachable code closure as `(address, 32-bit instruction word)` pairs. -/
abbrev CodeImage := List (BitVec 64 × BitVec 32)

/-- Deterministic structural check per variant over `CodeImage`, optionally
    backed by a hardware mitigation flag in `GradeConfig`. -/
structure SpecVariantCheck where
  variant : SpecVariant
  decidedOk : CodeImage → Bool
  hwBacked : GradeConfig → Bool

/-- **CT-S0 (Speculation-Hardened Structural Profile — Decided Check)**. -/
def CT_S0 (cfg : GradeConfig) (img : CodeImage) (checks : List SpecVariantCheck) : Prop :=
  ∀ c ∈ checks, c.decidedOk img = true ∨ c.hwBacked cfg = true

/-- **CT-S1** speculative semantics interface over a bounded mispredict window (OPEN). -/
structure SpecModel (Obs : Type) where
  window : Nat
  specRun : State → Obs → Prop

/-- **CT-S1 (Speculative CT0 over a Bounded Mispredict Window)**. -/
def CT_S1 {Obs : Type} (M : SpecModel Obs) (pub : List Loc) (pubMem : Nat → Prop)
    (inv : State → Prop) : Prop :=
  ∀ s₁ s₂ o₁ o₂, inv s₁ → inv s₂ → LowEq (SecPolicy.ofLocs pub pubMem) s₁ s₂ →
    M.specRun s₁ o₁ → M.specRun s₂ o₂ → o₁ = o₂

end IsaWitness.Std.Grades
