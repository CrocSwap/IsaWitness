/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.Interface.Readiness
public import IsaWitness.Chip.Interface.Discharge
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public section

/-!
# Chip [F]: chip-validity vocabulary and `ChipLaws` (D601/D604; not signed text)

New [F] content for the generic L2 theorems Cycle owns (D604):
* definitions copied verbatim from v10 `IsaWitness/Chip.lean:193` (`MatchesChip`) and
  `IsaWitness/Chip/Discharge.lean:49,116,120,125,130` (`commonFeature`, `validVectorLength`,
      `vectorLengthsReady`);
* `ChipLaws`: the eight lemmas Cycle's L2 cites (field list frozen by cycle-design,
    2026-12-13 03:54Z), each field the
  verbatim v10 statement. C7 keeps the theorems out of [F]: Chip's private part proves them and
      `Chip.Export` gives
  `chipLaws : ChipLaws`.
-/

namespace IsaWitness.Chip
open IsaWitness.ModelIface.Model IsaWitness.Std
set_option autoImplicit false

/-- Some core matches the register state (v10 `IsaWitness/Chip.lean:193`). -/
def MatchesChip (chip : ChipProfile) (r : Regs) : Prop := ∃ i, CoreMatches (chip.core i) r

/-- The value of a feature when every core decides the same value. The first core supplies a
candidate and every core, including those of a different type, must confirm it. -/
def ChipProfile.commonFeature (chip : ChipProfile) (f : Feature) : Option Bool :=
  if h : 0 < chip.peCount then
    match (chip.core ⟨0, h⟩).implemented f with
    | some v => if ∀ i, (chip.core i).implemented f = some v then some v else none
    | none => none
  else none

def validVectorLength : Option Nat → Prop
  | some bits => ValidImplementedVectorLength (Int.ofNat bits)
  | none => False

instance (length : Option Nat) : Decidable (validVectorLength length) :=
  match length with
  | some bits =>
    inferInstanceAs (Decidable ((Int.ofNat bits) ∈ ([128, 256, 512, 1024, 2048] : List Int)))
  | none => inferInstanceAs (Decidable False)

/-- A core must provide a valid SVE length, including for the model's AdvSIMD queries. The
SME length is needed whenever either SME use or FA64 use is possible. -/
def CoreProfile.vectorLengthsReady (c : CoreProfile) : Prop :=
  validVectorLength c.microarchitecture.maxSveVectorBits ∧
    ((c.implemented .FEAT_SME = some false ∧ c.implemented .FEAT_SME_FA64 = some false) ∨
      validVectorLength c.microarchitecture.maxSmeVectorBits)

instance (c : CoreProfile) : Decidable c.vectorLengthsReady :=
  inferInstanceAs (Decidable (validVectorLength c.microarchitecture.maxSveVectorBits ∧
    ((c.implemented .FEAT_SME = some false ∧ c.implemented .FEAT_SME_FA64 = some false) ∨
      validVectorLength c.microarchitecture.maxSmeVectorBits)))

/-- The chip lemmas the generic L2 theorems cite (D604). Fields are the verbatim v10 statements
(`Chip/Discharge.lean:43,79,145,163`, `Chip/Readiness.lean:49,55,63,72`). -/
structure ChipLaws : Prop where
  matchesChip_of_full : ∀ {chip : ChipProfile} {r : Regs} (_h : MatchesChipFull chip r),
      MatchesChip chip r
  featureAt_of_commonFeature : ∀ {chip : ChipProfile} {r : Regs} (_m : MatchesChip chip r)
    {f : Feature} {v : Bool} (_h : chip.commonFeature f = some v), featureAt r f = v
  implementationParameters_of_matchesChipFull : ∀ {chip : ChipProfile} {r : Regs}
    (_m : MatchesChipFull chip r) (_ready : ∀ i, (chip.core i).vectorLengthsReady),
    ImplementationParametersWellFormed r
  securityEncoding_of_matchesChip_noRme : ∀ {chip : ChipProfile} {r : Regs} (_m : MatchesChip chip
      r)
    (_h : chip.commonFeature .FEAT_RME = some false), SecurityEncodingValid r
  coreMatchesCensus_paMax : ∀ {c : CoreProfile} {r : Regs} (_h : CoreMatchesCensus c r)
    {width : Nat} (_known : c.microarchitecture.physicalAddressBits = some width)
    (_valid : (width : Int) ∈ ([32, 36, 40, 42, 44, 48, 52, 56] : List Int)), PAMaxWellFormed r
  coreMatchesCensus_pmuWellFormed : ∀ {c : CoreProfile} {r : Regs} (_h : CoreMatchesCensus c r)
    {counts : List Nat} (_known : c.microarchitecture.pmuEventCounterCounts = some counts)
    (_bounded : ∀ n ∈ counts, n ≤ 31), PmuCountersWellFormed r
  coreMatchesCensus_zeroBlockWellFormed : ∀ {c : CoreProfile} {r : Regs}
    (_h : CoreMatchesCensus c r) {bs : BitVec 4} (_known : c.zeroBlockLogWords = some bs)
    (_withinMax : 4 * 2 ^ bs.toNat ≤ MAX_ZERO_BLOCK_SIZE)
    (_mteMin : featureAt r .FEAT_MTE2 = true → TAG_GRANULE ≤ 4 * 2 ^ bs.toNat),
    ZeroBlockWellFormed r
  debugResources_matches_wellFormed : ∀ {counts : DebugResources} {r : Regs}
    (_h : counts.Matches r)
    (_bpMin : 2 ≤ counts.breakpoints) (_bpMax : (counts.breakpoints : Int) ≤ debugCountLimit r)
    (_wpMin : 2 ≤ counts.watchpoints) (_wpMax : (counts.watchpoints : Int) ≤ debugCountLimit r)
    (_ctxMin : 1 ≤ counts.contextAwareBreakpoints)
    (_ctxMax : counts.contextAwareBreakpoints ≤ counts.breakpoints)
    (_lazyCtx : Register.NUM_BREAKPOINTS.get r = -1 → Register.__num_ctx_breakpoints.get r ≤ 2),
    DebugResourcesWellFormed r

end IsaWitness.Chip
