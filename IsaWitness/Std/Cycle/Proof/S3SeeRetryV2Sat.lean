/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3SeeRetryV2
public import IsaWitness.Std.Cycle.Proof.S3CallNoSeeProof
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Cycle.Proof.S7Inventory
import all IsaWitness.Std.Forms.Table
import all IsaWitness.Std.Forms.System.Hint.Defs

/-!
# `PartSeeRetryV2`: residual-reduced form and non-vacuity witnesses

`s3_partSeeRetryV2_of_slow`: the V2 retry with `ModelCallsNoSee` discharged (`S3CallNoSeeProof.modelCallsNoSee`),
leaving only the census residual `CensusSlow` (decision 213).

Each arm is reached by a classified word, and the retry targets are witnessed in `fullInventory`, so
`WitnessedRetry`'s premise holds for them:
- arm (a): `PACIASP` (`HINT`, SEE 104) re-decodes to `PACIA (hint)`, and `XAFLAG` (`MSR (immediate)`, SEE 703) to
  `XAFLAG` (SEE 1030);
- arm (b): `MSR (immediate)` at `op1 = 0, CRm = 1, op2 = 0` (`0xD500411F`) has no form above SEE 703;
- arm (c): `0xD50321BF` is classified as `AUTIA (hint)` and has no form above SEE 63.
Negative controls: the arm (b) word has no arm (a) target, and an arm (a) word has a target, so it is not arm (b).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SeeRetryV2Sat
set_option autoImplicit false
set_option maxRecDepth 200000

public section

/-- `PartSeeRetryV2` from the census residual alone. -/
theorem s3_partSeeRetryV2_of_slow (hSlow : S3CensusSlow.CensusSlow) : PartSeeRetryV2 :=
  SeeRetryV2.s3_partSeeRetryV2 CallNoSee.modelCallsNoSee hSlow

/-- Arm (a), `HINT`: `PACIASP` is classified as `HINT` and re-decodes to `PACIA (hint)`, which `fullInventory`
witnesses. -/
theorem armA_paciasp_sat :
    classifyForm (Forms.System.Hint.raw 3#4 1#3) = some Forms.System.Hint.form ∧
      classifyFormAbove Forms.System.Hint.form.seeIndex (Forms.System.Hint.raw 3#4 1#3) =
        some Forms.System.PaciaHint.form ∧
      (fullInventory Forms.System.PaciaHint.form).isSome = true :=
  ⟨rfl, rfl, rfl⟩

/-- Arm (a), `MSR (immediate)`: `XAFLAG` (`0xD500403F`) re-decodes above SEE 703 to a form at SEE 1030. -/
theorem armA_xaflag_sat :
    classifyForm 0xD500403F#32 = some Forms.System.MsrImmediate.form ∧
      ((classifyFormAbove 703 0xD500403F#32).map Form.seeIndex) = some 1030 :=
  ⟨rfl, rfl⟩

/-- Arm (b): `0xD500411F` is classified as `MSR (immediate)` and has no form above SEE 703. -/
theorem armB_msr_sat :
    classifyForm 0xD500411F#32 = some Forms.System.MsrImmediate.form ∧
      Forms.System.MsrImmediate.form.seeIndex = 703 ∧ classifyFormAbove 703 0xD500411F#32 = none :=
  ⟨rfl, rfl, rfl⟩

/-- Arm (c): `0xD50321BF` is classified as `AUTIA (hint)` and has no form above SEE 63. -/
theorem armC_autia_sat :
    classifyForm 0xD50321BF#32 = some Forms.System.Autia.form ∧ Forms.System.Autia.form.seeIndex = 63 ∧
      classifyFormAbove 63 0xD50321BF#32 = none :=
  ⟨rfl, rfl, SeeRetryAut.autia_above_none⟩

/-- Negative control: the arm (b) word has no arm (a) target. -/
theorem armB_not_armA : classifyFormAbove 703 0xD500411F#32 ≠ some Forms.System.MsrImmediate.form := by
  rw [armB_msr_sat.2.2]; intro h; cases h

/-- Negative control: an arm (a) word is not arm (b), since its retry has a target. -/
theorem armA_not_armB : classifyFormAbove Forms.System.Hint.form.seeIndex (Forms.System.Hint.raw 3#4 1#3) ≠ none := by
  rw [armA_paciasp_sat.2.1]; intro h; cases h

end

end IsaWitness.Std.Cycle.Proof.SeeRetryV2Sat
