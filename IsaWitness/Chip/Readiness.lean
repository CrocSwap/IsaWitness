/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.Discharge
public import IsaWitness.Std.Arch.SysTableRows

@[expose] public section

/-! Interpret physical implementation parameters in the model's readiness predicates. -/
open ArmFull ArmFull.Functions IsaWitness.Std

namespace IsaWitness.Chip

set_option autoImplicit false

/-- Log2 of the DC ZVA block size in words when the entire BS field is known. -/
def CoreProfile.zeroBlockLogWords (c : CoreProfile) : Option (BitVec 4) := do
  let bits ← c.idRegister .dczid
  if bits.mask.extractLsb' 0 4 == 15#4 then some (bits.value.extractLsb' 0 4) else none

/-- Breakpoint counts may still be in the model's unchosen reset state. -/
def DebugResources.Matches (counts : DebugResources) (r : Regs) : Prop :=
  (Register.NUM_BREAKPOINTS.get r = -1 ∨
    Register.NUM_BREAKPOINTS.get r = (counts.breakpoints : Int)) ∧
  (Register.NUM_WATCHPOINTS.get r = -1 ∨
    Register.NUM_WATCHPOINTS.get r = (counts.watchpoints : Int)) ∧
  (Register.__num_ctx_breakpoints.get r = -1 ∨
    Register.__num_ctx_breakpoints.get r = (counts.contextAwareBreakpoints : Int))

/-- Link each decided chip parameter to the register or parameter the frozen model reads. -/
structure CoreMatchesCensus (c : CoreProfile) (r : Regs) : Prop where
  paBits : ∀ width, c.microarchitecture.physicalAddressBits = some width →
    Register.__supported_pa_size.get r = (width : Int)
  pmuCounters : ∀ counts, c.microarchitecture.pmuEventCounterCounts = some counts →
    ∃ count ∈ counts, Register.NUM_PMU_COUNTERS.get r = (count : Int)
  debugResources : ∀ counts, c.microarchitecture.debugResources = some counts → counts.Matches r
  zeroBlock : ∀ bs, c.zeroBlockLogWords = some bs →
    _get_DCZID_EL0_Type_BS (Register.DCZID_EL0.get r) = bs

/-- Full L2 match with the readiness census parameters bound to the same physical PE. -/
def MatchesChipCensus (chip : ChipProfile) (r : Regs) : Prop :=
  ∃ i, CoreMatches (chip.core i) r ∧ CoreMatchesImpdef (chip.core i) r ∧ CoreMatchesCensus (chip.core i) r

theorem MatchesChipCensus.full {chip : ChipProfile} {r : Regs} (h : MatchesChipCensus chip r) :
    MatchesChipFull chip r :=
  let ⟨i, hm, hi, _⟩ := h; ⟨i, hm, hi⟩

theorem CoreMatchesCensus.paMax {c : CoreProfile} {r : Regs} (h : CoreMatchesCensus c r)
    {width : Nat} (known : c.microarchitecture.physicalAddressBits = some width)
    (valid : (width : Int) ∈ ([32, 36, 40, 42, 44, 48, 52, 56] : List Int)) : PAMaxWellFormed r := by
  unfold PAMaxWellFormed
  rwa [h.paBits width known]

theorem CoreMatchesCensus.pmuWellFormed {c : CoreProfile} {r : Regs} (h : CoreMatchesCensus c r)
    {counts : List Nat} (known : c.microarchitecture.pmuEventCounterCounts = some counts)
    (bounded : ∀ n ∈ counts, n ≤ 31) : PmuCountersWellFormed r := by
  obtain ⟨n, hn, hw⟩ := h.pmuCounters counts known
  have bound := bounded n hn
  unfold PmuCountersWellFormed
  omega

theorem CoreMatchesCensus.zeroBlockWellFormed {c : CoreProfile} {r : Regs}
    (h : CoreMatchesCensus c r) {bs : BitVec 4} (known : c.zeroBlockLogWords = some bs)
    (withinMax : 4 * 2 ^ bs.toNat ≤ MAX_ZERO_BLOCK_SIZE)
    (mteMin : featureAt r .FEAT_MTE2 = true → TAG_GRANULE ≤ 4 * 2 ^ bs.toNat) :
    ZeroBlockWellFormed r := by
  simpa only [ZeroBlockWellFormed, h.zeroBlock bs known] using And.intro withinMax mteMin

-- CORE: the model admits a lazily chosen count. Its context-aware count is bounded by
-- the chosen breakpoint count, or by two while the breakpoint count is still unknown.
theorem DebugResources.Matches.wellFormed {counts : DebugResources} {r : Regs}
    (h : counts.Matches r)
    (bpMin : 2 ≤ counts.breakpoints) (bpMax : (counts.breakpoints : Int) ≤ debugCountLimit r)
    (wpMin : 2 ≤ counts.watchpoints) (wpMax : (counts.watchpoints : Int) ≤ debugCountLimit r)
    (ctxMin : 1 ≤ counts.contextAwareBreakpoints)
    (ctxMax : counts.contextAwareBreakpoints ≤ counts.breakpoints)
    (lazyCtx : Register.NUM_BREAKPOINTS.get r = -1 → Register.__num_ctx_breakpoints.get r ≤ 2) :
    DebugResourcesWellFormed r := by
  obtain ⟨hb, hw, hc⟩ := h
  unfold DebugResourcesWellFormed DebugCountOk
  refine ⟨?_, ?_, ?_⟩
  · rcases hb with h | h
    · exact Or.inl h
    · exact Or.inr ⟨by omega, by omega⟩
  · rcases hw with h | h
    · exact Or.inl h
    · exact Or.inr ⟨by omega, by omega⟩
  · rcases hc with h | h
    · exact Or.inl h
    · refine Or.inr ⟨by omega, ?_⟩
      split
      · exact lazyCtx ‹_›
      · rcases hb with hb | hb <;> omega

/-- Common hardware facts discharge the shared system-register access guards for a ready EL0 context. -/
theorem sysTableReady_of_matchesChipFull {chip : ChipProfile} {r : Regs}
    (m : MatchesChipFull chip r) (hel : r.PSTATE.EL = 0#2) (hnrw : r.PSTATE.nRW = 0#1)
    (aa64 : chip.commonFeature .FEAT_AA64EL0 = some true)
    (aa32el1 : chip.commonFeature .FEAT_AA32EL1 = some false)
    (aa32el2 : chip.commonFeature .FEAT_AA32EL2 = some false)
    (aa32el3 : chip.commonFeature .FEAT_AA32EL3 = some false)
    (tme : chip.commonFeature .FEAT_TME = some false)
    (pmu : PmuCountersWellFormed r) :
    SysTable.accessReady r = true ∧ SysTable.writeReady r = true := by
  have hm := matchesChip_of_full m
  have ha : SysTable.accessReady r = true := by
    simp [SysTable.accessReady, EL0, hel, hnrw, featureAt_of_commonFeature hm aa64,
      featureAt_of_commonFeature hm aa32el1, featureAt_of_commonFeature hm aa32el2,
      featureAt_of_commonFeature hm aa32el3, featureAt_of_commonFeature hm tme]
  have hp : 0 ≤ SysTable.pmuNum r ∧ SysTable.pmuNum r ≤ 31 := pmu
  exact ⟨ha, by simp only [SysTable.writeReady, ha, Bool.true_and, decide_eq_true hp]⟩


end IsaWitness.Chip
