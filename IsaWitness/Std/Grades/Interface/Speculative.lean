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


/-! ## HIGH-D / MED-3 / MED-4 Fix Addition: Pinned `CT_S0_Spec`

* `CT_S0` above is DEPRECATED (free `checks` list and arbitrary functions).
* `CT_S0_Spec` below requires `GradeConfig.Admissible cfg` (MED-3) and covers
  ALL 4 `SpecVariant`s via pinned `pinnedSpecCheck` and `hwSpecBacked` defs
  (HIGH-D, refuting PlantGr3 P7 `checks := []`).
* **MED-4 (research/on-demand interface)**: `CT_S1` / `SpecModel` above is a
  research / on-demand interface only (arbitrary `SpecModel.specRun` is
  unconstrained) and CANNOT appear in a release security-grade claim.
-/

/-- Pinned SLS check: every `RET` (`0xd65f03c0`) must be immediately followed
    by `SB` (`0xd50330ff`). -/
def checkSlsPinned : CodeImage → Bool
  | [] => true
  | [(_, w)] => w != 0xd65f03c0#32
  | (_, w₁) :: rest@((_, w₂) :: _) =>
    (w₁ != 0xd65f03c0#32 || w₂ == 0xd50330ff#32) && checkSlsPinned rest

/-- Pinned Spectre-v1 check: every conditional branch (`B.cond` `0x54000000`
    mask `0xff000010`) must be immediately followed by `CSDB` (`0xd503229f`) or
    `SB` (`0xd50330ff`). -/
def checkSpectreV1Pinned : CodeImage → Bool
  | [] => true
  | [(_, w)] => (w &&& 0xff000010#32) != 0x54000000#32
  | (_, w₁) :: rest@((_, w₂) :: _) =>
    ((w₁ &&& 0xff000010#32) != 0x54000000#32 ||
     w₂ == 0xd503229f#32 || w₂ == 0xd50330ff#32) && checkSpectreV1Pinned rest

/-- Pinned deterministic software checker across all four `SpecVariant`s. -/
def pinnedSpecCheck : SpecVariant → CodeImage → Bool
  | .v1_bcb, img => checkSpectreV1Pinned img
  | .v2_bhb, _ => false
  | .v4_ssb, _ => false
  | .sls, img => checkSlsPinned img

/-- Pinned hardware-mitigation backing predicate from L2 `GradeConfig`. -/
def hwSpecBacked : SpecVariant → GradeConfig → Bool
  | .v1_bcb, _ => false
  | .v2_bhb, cfg => cfg.csv2
  | .v4_ssb, cfg => cfg.ssbs
  | .sls, _ => false

/-- **Canonical CT-S0 (Speculative Hardening, HIGH-D + MED-3 closed)**:
    `cfg` is L1-admissible AND every `SpecVariant` (Spectre-v1, Spectre-v2,
    SSB, SLS) is discharged by its pinned software check or pinned hardware
    mitigation. -/
def CT_S0_Spec (cfg : GradeConfig) (img : CodeImage) : Prop :=
  GradeConfig.Admissible cfg ∧
  ∀ v : SpecVariant, pinnedSpecCheck v img = true ∨ hwSpecBacked v cfg = true

end IsaWitness.Std.Grades
