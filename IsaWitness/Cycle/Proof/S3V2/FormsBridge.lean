/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import IsaWitness.Forms.Api
public import IsaWitness.Cycle.Interface.S3.Hyp
public import IsaWitness.Cycle.Interface.S3.CensusDefs
public import IsaWitness.Cycle.Proof.S3V2.Defs

@[expose] public noncomputable section
/-! # IsaWitness.Cycle.Proof.S3V2.FormsBridge

Generic bridges from any `Forms.Api.Instance Q V` to the S3 V2 census and draw-safety obligations:
- `drawsSafe_of_instance`: proves `S3V2F.drawsSafe_s3_free I.inventory` unconditionally from
  `FormValid.drawsSafe_ok` (discharging `DrawsSafePremise` for any `Forms.Api.Instance`).
- `raises_mono`: monotonicity of `Prog.Raises` in the allowed `RaiseKind` list.
- `census_of_instance`: proves `S3V2F.census_enc_v2 I.inventory` (`PartTakenInventoryCensus2
  @CensusEncQV2`) from `I : Forms.Api.Instance @CensusEncQV2 (·.ViewQuietTS
  Exception.Iesb.entryReadLocs PartTakenTerm)`, discharging `ViewQuietTS`, `Raises`, and `CallArgs`
  directly from `I.valid`, leaving only the per-form `CensusFpOK` and data-level checks
  (`raiseKinds` subset and `ls64Forms`). -/
set_option autoImplicit false

namespace IsaWitness.Std.Cycle.Proof.S3V2
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof

/-- Monotonicity of `Prog.Raises` in the allowed `RaiseKind` list. -/
theorem prog_raises_mono {ks ks' : List RaiseKind} (hsub : ∀ k ∈ ks, k ∈ ks')
    {p : Prog} (h : p.Raises ks) : p.Raises ks' := by
  induction h with
  | done => exact .done
  | setRegs _ ih => exact .setRegs ih
  | bump _ ih => exact .bump ih
  | skip _ ih => exact .skip ih
  | peek _ ih => exact .peek ih
  | choose _ ih => exact .choose ih
  | test _ _ iht ihe => exact .test iht ihe
  | call _ ih => exact .call ih
  | raise hm => exact .raise (fun s => hsub _ (hm s))

/-- **Unconditional `drawsSafe_s3_free`** for any `Forms.Api.Instance Q V`. -/
theorem drawsSafe_of_instance {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    (I : IsaWitness.Forms.Api.Instance Q V) :
    S3PartTakenCensusV2.S3V2F.drawsSafe_s3_free I.inventory := by
  intro inv s c acc H f w hw real _ _ cs hcs fields
  have hcanon := H.invCanon f w hw
  unfold IsaWitness.Forms.Api.Instance.inventory at hcanon
  split at hcanon
  · rename_i d hd
    cases hcanon
    exact (I.valid f d hd).drawsSafe_ok cs hcs real fields
  · cases hcanon

/-- **Unconditional `framesOk_s3_free`** (D882) for any `Forms.Api.Instance Q V`. -/
theorem framesOk_of_instance {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    (I : IsaWitness.Forms.Api.Instance Q V) :
    S3PartTakenCensusV2.S3V2F.framesOk_s3_free I.inventory := by
  intro inv s c acc H f w hw real _ _ cs hcs fields
  have hcanon := H.invCanon f w hw
  unfold IsaWitness.Forms.Api.Instance.inventory at hcanon
  split at hcanon
  · rename_i d hd
    cases hcanon
    exact (I.valid f d hd).framesOk cs hcs real fields
  · cases hcanon

/-- **`census_enc_v2` bridge** from a `Forms.Api.Instance` instantiated at `@CensusEncQV2` and
`ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm`. Discharges `ViewQuietTS`, `Raises`, and
`CallArgs` directly from `I.valid`; only `CensusFpOK` and the two data-level checks remain. -/
theorem census_of_instance
    (I : IsaWitness.Forms.Api.Instance @CensusEncQV2
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm))
    (hFp : ∀ (f : Form) (d : FormData f) (hd : I.data f = some d),
      CensusFpOK (I.valid f d hd).toWitness)
    (hRk : ∀ (f : Form) (d : FormData f), I.data f = some d →
      ∀ k ∈ d.raiseKinds,
        k ∈ ([.undefined, .see, .exceptionTaken, .unpredictable] : List RaiseKind))
    (hLs64 : ∀ (f : Form) (d : FormData f), I.data f = some d →
      ∀ k ∈ ([CallKind.load64B, .store64B, .store64BRet] : List CallKind),
        k ∈ d.calls → f ∈ ls64Forms) :
    S3PartTakenCensusV2.S3V2F.census_enc_v2 I.inventory := by
  intro inv s c acc H f w hw
  have hcanon := H.invCanon f w hw
  unfold IsaWitness.Forms.Api.Instance.inventory at hcanon
  split at hcanon
  · rename_i d hd
    cases hcanon
    refine ⟨hFp f d hd, ?_, ?_, ?_, ?_⟩
    · intro real _ _ cs hcs fields
      exact (I.valid f d hd).viewQuiet_ok cs hcs real fields
    · intro real _ _ cs hcs fields
      exact prog_raises_mono (hRk f d hd) ((I.valid f d hd).raiseKinds_ok cs hcs real fields)
    · intro real _ _ cs hcs fields
      exact (I.valid f d hd).callArgs_ok cs hcs real fields
    · intro k hk hmem
      exact hLs64 f d hd k hk hmem
  · cases hcanon

end IsaWitness.Std.Cycle.Proof.S3V2
end
