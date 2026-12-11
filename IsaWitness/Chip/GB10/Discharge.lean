/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.Readiness

@[expose] public section

/-! Chip-side premises for L1 on the GB10 profile. `gb10_discharges_L1` uses the shared
rows of the per-core profiles, including rows outside the legacy deployment table. -/

open ArmFull ArmFull.Functions
open IsaWitness.Std (State Form FormSpec featureAt UserReady Atom
  maximumNonStreamingVectorLength ImplementationParametersWellFormed SecurityEncodingValid
  CensusReady MairEncodingsWellFormed)
open IsaWitness.Chip (MatchesChipFull matchesChip_of_full
  featureAt_of_allCores featureAt_of_commonFeature implementationParameters_of_matchesChipFull
  securityEncoding_of_matchesChip_noRme commonFeature_of_formAtom
  userReady_of_matchesChipFull)

namespace IsaWitness.Chip.GB10

set_option autoImplicit false
set_option maxRecDepth 20000

theorem gb10_aa64el0 : ∀ i : Fin gb10.peCount, (gb10.core i).implemented .FEAT_AA64EL0 = some true := by decide
theorem gb10_aa32el1 : ∀ i : Fin gb10.peCount, (gb10.core i).implemented .FEAT_AA32EL1 = some false := by decide
theorem gb10_aa32el2 : ∀ i : Fin gb10.peCount, (gb10.core i).implemented .FEAT_AA32EL2 = some false := by decide
theorem gb10_aa32el3 : ∀ i : Fin gb10.peCount, (gb10.core i).implemented .FEAT_AA32EL3 = some false := by decide
/-- No GB10 core implements FEAT_SME (chip table). Consistent kernel evidence, not an ID-register read: the kernel
boot log of the current GB10 boot (2026-10-25, kernel 7.0.0-1019-nvidia, captured 2026-12-11) detects none of SME,
MTE, S1POE and GCS, although the kernel is built with CONFIG_ARM64_SME/MTE/POE/GCS=y. -/
theorem gb10_no_sme  : ∀ i : Fin gb10.peCount, (gb10.core i).implemented .FEAT_SME = some false := by decide
theorem gb10_no_fa64 : ∀ i : Fin gb10.peCount, (gb10.core i).implemented .FEAT_SME_FA64 = some false := by decide
theorem gb10_sve_128 : ∀ i : Fin gb10.peCount, (gb10.core i).microarchitecture.maxSveVectorBits = some 128 := by decide

/-- Both core types lack FEAT_RME, so the RME-only SCR_EL3 security-encoding guard is inactive. -/
theorem gb10_no_rme : gb10.commonFeature .FEAT_RME = some false := by decide

/-- Both core types lack FEAT_GCS. Every matching register state has the GCS feature off,
regardless of the values in the GCS control and pointer slots of the model. -/
theorem gb10_no_gcs {r : Regs} (m : MatchesChipFull gb10 r) :
    featureAt r .FEAT_GCS = false :=
  featureAt_of_commonFeature (matchesChip_of_full m) (by decide)

/-- Both core types lack FEAT_MTE2. Base-MTE LDG and STG use FEAT_MTE and can
still reach memory-tag calls in the model. -/
theorem gb10_no_mte2 {r : Regs} (m : MatchesChipFull gb10 r) :
    featureAt r .FEAT_MTE2 = false :=
  featureAt_of_commonFeature (matchesChip_of_full m) (by decide)

/-- Both core types lack FEAT_THE, excluding read-check-write atomic forms (`CallKind.atomicRCW`). -/
theorem gb10_no_the {r : Regs} (m : MatchesChipFull gb10 r) :
    featureAt r .FEAT_THE = false :=
  featureAt_of_commonFeature (matchesChip_of_full m) (by decide)

/-- GB10 disables MTE2 tag-array forms, THE read-check-write atomics,
and GCS record accesses. -/
theorem gb10_excluded_callKind_features {r : Regs} (m : MatchesChipFull gb10 r) :
    featureAt r .FEAT_MTE2 = false ∧
    featureAt r .FEAT_THE = false ∧
    featureAt r .FEAT_GCS = false :=
  ⟨gb10_no_mte2 m, gb10_no_the m, gb10_no_gcs m⟩

/-- The implemented non-streaming maximum used by L1 vector writes, in bits. -/
theorem gb10_maximumNonStreamingVectorLength {r : Regs} (m : MatchesChipFull gb10 r) :
    maximumNonStreamingVectorLength r = 128 := by
  have hFa64 := featureAt_of_allCores (matchesChip_of_full m) gb10_no_fa64
  obtain ⟨i, _, hImp⟩ := m
  simp only [maximumNonStreamingVectorLength, hFa64, Bool.false_eq_true, ↓reduceIte]
  exact hImp.1 128 (gb10_sve_128 i)

/-- GB10 discharges `ImplementationParametersWellFormed` on every matching state. -/
theorem gb10_implementationParameters {r : Regs} (m : MatchesChipFull gb10 r) :
    ImplementationParametersWellFormed r :=
  implementationParameters_of_matchesChipFull m (by decide)

/-- GB10 discharges all chip fields of `UserReady f s` for any form `f`. -/
theorem gb10_userReady {f : Form} {s : State} (m : MatchesChipFull gb10 s.regs)
    (census : CensusReady s.regs)
    (hEl0 : s.regs.PSTATE.EL = 0#2)
    (hA64 : s.regs.PSTATE.nRW = 0#1)
    (hSeeLt : Register.SEE.get s.regs < f.seeIndex)
    (hSeeGe : ∀ k, f.seeFloor = some k → k ≤ Register.SEE.get s.regs) :
    UserReady f s :=
  userReady_of_matchesChipFull m hEl0 hA64 hSeeLt hSeeGe
    gb10_aa64el0 gb10_aa32el1 gb10_aa32el2 gb10_aa32el3
    (gb10_implementationParameters m)
    (securityEncoding_of_matchesChip_noRme (matchesChip_of_full m) gb10_no_rme) census

/-- L1 facts supplied by GB10 membership. A common value makes each corresponding feature
atom decidable on GB10, including atoms in alternate cases of a generic form. -/
structure L1Discharge (s : State) : Prop where
  feature : ∀ f v, gb10.commonFeature f = some v → featureAt s.regs f = v
  featureAtom : ∀ f v on, gb10.commonFeature f = some v →
    (Atom.feature f on).holds s.regs = (v == on)
  formFeatureAtom : ∀ {f : Form} (spec : FormSpec f), gb10.formFeatureAtomsDecided spec = true →
    ∀ c ∈ spec.cases, ∀ feat on, Atom.feature feat on ∈ c.ctx →
      ∃ v, gb10.commonFeature feat = some v ∧ (Atom.feature feat on).holds s.regs = (v == on)
  noSme : featureAt s.regs .FEAT_SME = false
  noRme : featureAt s.regs .FEAT_RME = false
  noGcs : featureAt s.regs .FEAT_GCS = false
  securityEncoding : SecurityEncodingValid s.regs
  maxNonStreamingVectorBits : maximumNonStreamingVectorLength s.regs = 128
  implementationParameters : ImplementationParametersWellFormed s.regs
  census : CensusReady s.regs
  sysTableReady :
    s.regs.PSTATE.EL = 0#2 →
    s.regs.PSTATE.nRW = 0#1 →
    IsaWitness.Std.SysTable.accessReady s.regs = true ∧ IsaWitness.Std.SysTable.writeReady s.regs = true
  userReady : ∀ (f : Form),
    s.regs.PSTATE.EL = 0#2 →
    s.regs.PSTATE.nRW = 0#1 →
    Register.SEE.get s.regs < f.seeIndex →
    (∀ k, f.seeFloor = some k → k ≤ Register.SEE.get s.regs) →
    UserReady f s

/-- One GB10 result supplies the chip facts, census readiness, and form hypotheses. -/
theorem gb10_discharges_L1 {s : State} (m : MatchesChipCensus gb10 s.regs)
    (attrs : MairEncodingsWellFormed s.regs) : L1Discharge s := by
  have full := m.full
  have matched := matchesChip_of_full full
  have ready := gb10_discharges_census m attrs
  refine {
    feature := fun _ _ h => featureAt_of_commonFeature matched h
    featureAtom := ?_
    formFeatureAtom := ?_
    noSme := featureAt_of_allCores matched gb10_no_sme
    noRme := featureAt_of_commonFeature matched gb10_no_rme
    noGcs := gb10_no_gcs full
    securityEncoding := securityEncoding_of_matchesChip_noRme matched gb10_no_rme
    maxNonStreamingVectorBits := gb10_maximumNonStreamingVectorLength full
    implementationParameters := gb10_implementationParameters full
    census := ready
    sysTableReady := fun hEl hArch =>
      sysTableReady_of_matchesChipFull full hEl hArch (by decide) (by decide) (by decide) (by decide)
        (by decide) ready.pmuCounters
    userReady := fun _ hEl0 hA64 hSeeLt hSeeGe => gb10_userReady full ready hEl0 hA64 hSeeLt hSeeGe
  }
  · intro f v on h
    simp only [Atom.holds, featureAt_of_commonFeature matched h]
  · intro _ spec checked _ hc feat on ha
    obtain ⟨v, hv⟩ := commonFeature_of_formAtom spec checked hc ha
    exact ⟨v, hv, by simp only [Atom.holds, featureAt_of_commonFeature matched hv]⟩

/-- Named L1 feature corollaries for translation, exception entry and forms. -/
theorem gb10_core_l1_features {s : State} (m : MatchesChipFull gb10 s.regs) :
    featureAt s.regs .FEAT_AA64EL0 = true ∧
    featureAt s.regs .FEAT_AA64EL1 = true ∧
    featureAt s.regs .FEAT_AA64EL2 = true ∧
    featureAt s.regs .FEAT_AA64EL3 = true ∧
    featureAt s.regs .FEAT_AA32EL0 = false ∧
    featureAt s.regs .FEAT_AA32EL1 = false ∧
    featureAt s.regs .FEAT_AA32EL2 = false ∧
    featureAt s.regs .FEAT_AA32EL3 = false ∧
    featureAt s.regs .FEAT_VHE = true ∧
    featureAt s.regs .FEAT_SVE = true ∧
    featureAt s.regs .FEAT_SVE2 = true ∧
    featureAt s.regs .FEAT_SME = false ∧
    featureAt s.regs .FEAT_TCR2 = false := by
  have h (f : Feature) (v : Bool) (known : gb10.commonFeature f = some v) :
      featureAt s.regs f = v :=
    featureAt_of_commonFeature (matchesChip_of_full m) known
  exact ⟨h _ _ (by decide), h _ _ (by decide), h _ _ (by decide), h _ _ (by decide),
    h _ _ (by decide), h _ _ (by decide), h _ _ (by decide), h _ _ (by decide),
    h _ _ (by decide), h _ _ (by decide), h _ _ (by decide), h _ _ (by decide),
    featureAt_of_allCores (matchesChip_of_full m) no_tcr2⟩

/-- Negative witness: a register state with `FEAT_SME = true` cannot match `gb10`. -/
theorem gb10_rejects_sme_true {r : Regs} (hSme : featureAt r .FEAT_SME = true) :
    ¬ MatchesChipFull gb10 r := by
  intro m
  have hFalse := (matchesTable_of_matchesChip r (matchesChip_of_full m)).2 .FEAT_SME false rfl
  rw [hSme] at hFalse
  exact Bool.noConfusion hFalse

/-- Negative witness: a register state with `__max_implemented_sveveclen = 64` cannot match `gb10`. -/
theorem gb10_rejects_sve_64 {r : Regs} (hLen : Register.__max_implemented_sveveclen.get r = 64) :
    ¬ MatchesChipFull gb10 r := by
  intro ⟨i, _, himp⟩
  have h128 := himp.1 128 (gb10_sve_128 i)
  rw [hLen] at h128
  exact absurd h128 (by decide)


end IsaWitness.Chip.GB10
