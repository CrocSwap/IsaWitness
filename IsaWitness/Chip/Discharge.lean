/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip
public import IsaWitness.Std.Base.Schema

@[expose] public section

/-!
# `IsaWitness.Chip.Discharge` — Chip-Generic L2 → L1 Discharge Machinery

Connects any `ChipProfile` (`IsaWitness.Chip`) to L1's feature and readiness hypotheses
(`IsaWitness.Std.Base.Schema`: `UserReady`, `ImplementationParametersWellFormed`, `Atom.feature`, `Ctx.Holds`):
- `CoreMatchesImpdef` / `MatchesChipFull`: extends `CoreMatches` / `MatchesChip` with the
  microarchitectural SVE/SME vector-length parameters read by `ImplementationParametersWellFormed`.
- `featureAtom_of_matchesChip` / `ctx_featureAtoms_of_matchesChip`: discharges any `.feature` atom
  (or all `.feature` atoms in a `Ctx`) decided uniformly across the chip's cores.
- `implementationParameters_of_matchesChipFull` / `userReady_of_matchesChipFull`: discharges ALL
  chip-dependent fields of `IsaWitness.Std.UserReady f s` (`aa64el0`, `noAArch32Above`,
  `implementationParameters`, and `securityEncoding` for chips without FEAT_RME), leaving only the 4 runtime EL0/SEE fields (`el0`, `aarch64`, `seeLt`, `seeGe`).
-/

open ArmFull ArmFull.Functions
open IsaWitness.Std (State Form featureAt UserReady Atom Ctx
  ValidImplementedVectorLength maximumNonStreamingVectorLength ImplementationParametersWellFormed
  SecurityEncodingValid CensusReady)

namespace IsaWitness.Chip

set_option autoImplicit false

/-- Register file `r` agrees with `c`'s decided microarchitectural vector-length IMPDEF parameters. -/
def CoreMatchesImpdef (c : CoreProfile) (r : Regs) : Prop :=
  (∀ n, c.microarchitecture.maxSveVectorBits = some n → Register.__max_implemented_sveveclen.get r = Int.ofNat n) ∧
  (∀ n, c.microarchitecture.maxSmeVectorBits = some n → Register.__max_implemented_smeveclen.get r = Int.ofNat n)

/-- Full chip match: some core `i` of `chip` matches `r` on ID registers, decided features, and
    decided IMPDEF vector-length parameters. -/
def MatchesChipFull (chip : ChipProfile) (r : Regs) : Prop :=
  ∃ i, CoreMatches (chip.core i) r ∧ CoreMatchesImpdef (chip.core i) r

theorem matchesChip_of_full {chip : ChipProfile} {r : Regs} (h : MatchesChipFull chip r) :
    MatchesChip chip r :=
  let ⟨i, hm, _⟩ := h; ⟨i, hm⟩

/-- The value of a feature when every core decides the same value. The first core supplies a
candidate and every core, including those of a different type, must confirm it. -/
def ChipProfile.commonFeature (chip : ChipProfile) (f : Feature) : Option Bool :=
  if h : 0 < chip.peCount then
    match (chip.core ⟨0, h⟩).implemented f with
    | some v => if ∀ i, (chip.core i).implemented f = some v then some v else none
    | none => none
  else none

/-- A common feature row records agreement of all the cores. -/
theorem allCores_of_commonFeature {chip : ChipProfile} {f : Feature} {v : Bool}
    (h : chip.commonFeature f = some v) (i : Fin chip.peCount) :
    (chip.core i).implemented f = some v := by
  unfold ChipProfile.commonFeature at h
  split at h
  · split at h
    · split at h
      · next b _ hall =>
          cases h
          exact hall i
      · contradiction
    · contradiction
  · contradiction

/-- A feature decided uniformly across every core of `chip` takes that value on any `MatchesChip` state. -/
theorem featureAt_of_allCores {chip : ChipProfile} {r : Regs} (m : MatchesChip chip r)
    {f : Feature} {v : Bool} (hAll : ∀ i : Fin chip.peCount, (chip.core i).implemented f = some v) :
    featureAt r f = v := by
  obtain ⟨i, -, -, hf⟩ := m
  exact hf f v (hAll i)

/-- A common feature row fixes the model value on every matched core. -/
theorem featureAt_of_commonFeature {chip : ChipProfile} {r : Regs} (m : MatchesChip chip r)
    {f : Feature} {v : Bool} (h : chip.commonFeature f = some v) : featureAt r f = v :=
  featureAt_of_allCores m (allCores_of_commonFeature h)

/-- Every `.feature f on` atom decided uniformly across `chip` holds in `r`. -/
theorem featureAtom_of_matchesChip {chip : ChipProfile} {r : Regs} (m : MatchesChip chip r)
    {f : Feature} {on : Bool} (hAll : ∀ i : Fin chip.peCount, (chip.core i).implemented f = some on) :
    (Atom.feature f on).holds r = true := by
  simp only [Atom.holds, featureAt_of_allCores m hAll, beq_self_eq_true]

/-- Generic discharge of all `.feature` atoms in any L1 context `ctx : Ctx`. -/
theorem ctx_featureAtoms_of_matchesChip {chip : ChipProfile} {r : Regs} (m : MatchesChip chip r)
    (ctx : Ctx)
    (hDec : ∀ f on, Atom.feature f on ∈ ctx → ∀ i : Fin chip.peCount, (chip.core i).implemented f = some on) :
    ∀ f on, Atom.feature f on ∈ ctx → (Atom.feature f on).holds r = true :=
  fun f on hmem => featureAtom_of_matchesChip m (hDec f on hmem)

/-- Every feature atom in every case has a definite value on every core of the chip.
Opposite-polarity cases are retained by the L1 form specification. -/
def ChipProfile.formFeatureAtomsDecided (chip : ChipProfile) {f : Form} (spec : IsaWitness.Std.FormSpec f) : Bool :=
  spec.cases.all fun c => c.ctx.all fun
    | .feature f _ => (chip.commonFeature f).isSome
    | _ => true

/-- A checked form supplies the chip row for each feature atom in its actual case contexts. -/
theorem commonFeature_of_formAtom {chip : ChipProfile} {f : Form} (spec : IsaWitness.Std.FormSpec f)
    (h : chip.formFeatureAtomsDecided spec = true)
    {c : IsaWitness.Std.Case spec.Fields} (hc : c ∈ spec.cases)
    {feat : Feature} {on : Bool} (ha : Atom.feature feat on ∈ c.ctx) :
    ∃ v, chip.commonFeature feat = some v := by
  have hctx := List.all_eq_true.mp h c hc
  have hrow : (chip.commonFeature feat).isSome = true :=
    List.all_eq_true.mp hctx _ ha
  cases hval : chip.commonFeature feat with
  | none => simp [hval] at hrow
  | some v => exact ⟨v, rfl⟩

def validVectorLength : Option Nat → Prop
  | some bits => ValidImplementedVectorLength (Int.ofNat bits)
  | none => False

instance (length : Option Nat) : Decidable (validVectorLength length) := by
  cases length <;> unfold validVectorLength ValidImplementedVectorLength <;> infer_instance

/-- A core must provide a valid SVE length, including for the model's AdvSIMD queries. The
SME length is needed whenever either SME use or FA64 use is possible. -/
def CoreProfile.vectorLengthsReady (c : CoreProfile) : Prop :=
  validVectorLength c.microarchitecture.maxSveVectorBits ∧
    ((c.implemented .FEAT_SME = some false ∧ c.implemented .FEAT_SME_FA64 = some false) ∨
      validVectorLength c.microarchitecture.maxSmeVectorBits)

instance (c : CoreProfile) : Decidable c.vectorLengthsReady := by unfold CoreProfile.vectorLengthsReady; infer_instance

private theorem validLength_from_match {v : Option Nat} {m : Int} (h : validVectorLength v)
    (hm : ∀ n, v = some n → m = Int.ofNat n) : ValidImplementedVectorLength m := by
  cases v with
  | none => exact False.elim h
  | some n => rw [hm n rfl]; exact h

private theorem validLength_max {a b : Int} (ha : ValidImplementedVectorLength a)
    (hb : ValidImplementedVectorLength b) : ValidImplementedVectorLength (max a b) := by
  rw [Int.max_def]
  split <;> assumption

/-- Transport the finite profile checks to L1 on whichever core matched. This works with
different lengths or features on different PEs. -/
theorem implementationParameters_of_matchesChipFull {chip : ChipProfile} {r : Regs}
    (m : MatchesChipFull chip r) (ready : ∀ i, (chip.core i).vectorLengthsReady) :
    ImplementationParametersWellFormed r := by
  obtain ⟨i, hm, himp⟩ := m
  obtain ⟨hSve, hOff | hSme⟩ := ready i
  · have noSme := hm.2.2 .FEAT_SME false hOff.1
    have noFa64 := hm.2.2 .FEAT_SME_FA64 false hOff.2
    refine ⟨?_, fun h => by rw [noSme] at h; exact Bool.noConfusion h⟩
    simp only [maximumNonStreamingVectorLength, noFa64, Bool.false_eq_true, ↓reduceIte]
    exact validLength_from_match hSve himp.1
  · have hs := validLength_from_match hSve himp.1
    have hm := validLength_from_match hSme himp.2
    refine ⟨?_, fun _ => hm⟩
    unfold maximumNonStreamingVectorLength
    split
    · exact validLength_max hs hm
    · exact hs

theorem securityEncoding_of_matchesChip_noRme {chip : ChipProfile} {r : Regs} (m : MatchesChip chip r)
    (h : chip.commonFeature .FEAT_RME = some false) : SecurityEncodingValid r :=
  fun on => by rw [featureAt_of_commonFeature m h] at on; exact Bool.noConfusion on

/-- Generic discharge of user readiness from matching chip parameters, census evidence and EL0/SEE state. -/
theorem userReady_of_matchesChipFull {chip : ChipProfile} {f : Form} {s : State}
    (m : MatchesChipFull chip s.regs)
    (hEl0 : s.regs.PSTATE.EL = 0#2)
    (hA64 : s.regs.PSTATE.nRW = 0#1)
    (hSeeLt : Register.SEE.get s.regs < f.seeIndex)
    (hSeeGe : ∀ k, f.seeFloor = some k → k ≤ Register.SEE.get s.regs)
    (hAa64El0 : ∀ i : Fin chip.peCount, (chip.core i).implemented .FEAT_AA64EL0 = some true)
    (hNo32El1 : ∀ i : Fin chip.peCount, (chip.core i).implemented .FEAT_AA32EL1 = some false)
    (hNo32El2 : ∀ i : Fin chip.peCount, (chip.core i).implemented .FEAT_AA32EL2 = some false)
    (hNo32El3 : ∀ i : Fin chip.peCount, (chip.core i).implemented .FEAT_AA32EL3 = some false)
    (hImp : ImplementationParametersWellFormed s.regs)
    (hSecurity : SecurityEncodingValid s.regs)
    (hCensus : CensusReady s.regs) :
    UserReady f s where
  el0 := hEl0
  aarch64 := hA64
  aa64el0 := featureAt_of_allCores (matchesChip_of_full m) hAa64El0
  seeLt := hSeeLt
  seeGe := hSeeGe
  noAArch32Above :=
    ⟨featureAt_of_allCores (matchesChip_of_full m) hNo32El1,
     featureAt_of_allCores (matchesChip_of_full m) hNo32El2,
     featureAt_of_allCores (matchesChip_of_full m) hNo32El3⟩
  implementationParameters := hImp
  securityEncoding := hSecurity
  census := hCensus


end IsaWitness.Chip
