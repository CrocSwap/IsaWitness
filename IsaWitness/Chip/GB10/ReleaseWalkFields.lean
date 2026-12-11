/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.PacVheRegime
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
public import IsaWitness.Std.UserView.Decode.Forms.Internal.PacGranule
public import IsaWitness.Std.UserView.Decode.Forms.Internal.PacTxSize

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Regime
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.Translate.Proof

namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 200000

/-- Fields of the VHE stage-1 walk fixed by the GB10 core features and the
host's active register bank. -/
structure Gb10HostWalkFields (r : Regs) (wp : S1TTWParams) : Prop where
  txsz : wp.txsz = 16#6
  supported : (wp.d128 == 0#1 && wp.ds == 0#1 && wp.pie == 0#1 && wp.aie == 0#1 &&
    wp.mtx == 0#1 && wp.haft == 0#1 && wp.pnch == 0#1) = true
  d128 : wp.d128 = 0#1
  ds : wp.ds = 0#1
  mair : wp.mair = Mk_MAIRType (Register.MAIR_EL2.get r)
  ee : wp.ee = _get_SCTLR_EL2_Type_EE (Register.SCTLR_EL2.get r)
  wxn : wp.wxn = _get_SCTLR_EL2_Type_WXN (Register.SCTLR_EL2.get r)
  ps : wp.ps = _get_TCR_EL2_Type_IPS (Register.TCR_EL2.get r)
  ha : wp.ha = BitVec.slice (Register.TCR_EL2.get r)
    (Sail.Int.toNatChecked (if _get_HCR_EL2_Type_E2H (Register.HCR_EL2.get r) == 0#1 then 21 else 39)) 1
  hd : wp.hd = BitVec.slice (Register.TCR_EL2.get r)
    (Sail.Int.toNatChecked (if _get_HCR_EL2_Type_E2H (Register.HCR_EL2.get r) == 0#1 then 22 else 40)) 1

/-- The actual VHE walk-parameter query returns both address-size slices on
the measured GB10 descriptor format. Both TG encodings retain their source
fallbacks. -/
theorem gb10_hostWalkFields_el20 (range : VARange) (s : State)
    (matched : MatchesChipFull gb10 s.regs)
    (lo : _get_TCR_EL2_Type_T0SZ (Register.TCR_EL2.get s.regs) = 16#6)
    (hi : _get_TCR_EL2_Type_T1SZ (Register.TCR_EL2.get s.regs) = 16#6) :
    ∃ wp t, AArch64_S1TTWParamsEL20 .SS_NonSecure range s = .ok wp t ∧
      t.regs = s.regs ∧ Gb10HostWalkFields s.regs wp := by
  let first := bumpState 1267 s
  have drawn : ∃ value, (do let label ← PreSail.occLabel 1267; undefined_S1TTWParams label ()) s =
      .ok value first := ⟨_, rfl⟩
  obtain ⟨_, seeded⟩ := drawn
  have allFeat (r : Regs) (same : r = s.regs) (f : Feature) (b : Bool)
      (observed : gb10.commonFeature f = some b) : featureAt r f = b := by
    rw [same]
    exact featureAt_of_commonFeature (matchesChip_of_full matched) observed
  have level (t : State) (same : t.regs = s.regs) : HaveEL EL3 t = .ok true t := by
    rw [IsaWitness.Std.Regime.haveEL_run]
    have el3 := allFeat t.regs same .FEAT_AA64EL3 true (by decide)
    simp only [Regime.haveEL, EL0, EL1, EL2, EL3, BitVec.reduceBEq, Bool.false_or, Bool.false_eq_true,
      ↓reduceIte, el3, Bool.true_or]
  have sorted0 := decodeTG0_returns (_get_TCR_EL2_Type_TG0 (Register.TCR_EL2.get first.regs)) first
  have sorted1 := decodeTG1_returns (_get_TCR_EL2_Type_TG1 (Register.TCR_EL2.get first.regs)) first
  rcases sorted0 with ⟨tg0, lower, got0, lowerRegs⟩
  rcases sorted1 with ⟨tg1, upper, got1, upperRegs⟩
  have regimen (f : Feature) (b : Bool) (observed : gb10.commonFeature f = some b) (t : State)
      (same : t.regs = s.regs) : IsFeatureImplemented f t = .ok b t := by
    rw [feature_run, allFeat _ same f b observed]
  have f0 : first.regs = s.regs := rfl
  have lRegs : lower.regs = s.regs := lowerRegs.trans f0
  have uRegs : upper.regs = s.regs := upperRegs.trans f0
  have Have128BitDescriptorExtAt (t : State) (eq : t.regs = s.regs) : Have128BitDescriptorExt () t = .ok false t :=
    regimen .FEAT_D128 false (by decide) t eq
  have HaveAIEExtAt (t : State) (eq : t.regs = s.regs) : HaveAIEExt () t = .ok false t :=
    regimen .FEAT_AIE false (by decide) t eq
  have HaveSVEAt (t : State) (eq : t.regs = s.regs) : HaveSVE () t = .ok true t :=
    regimen .FEAT_SVE true (by decide) t eq
  have HavePACExtAt (t : State) (eq : t.regs = s.regs) : HavePACExt () t = .ok true t :=
    regimen .FEAT_PAuth true (by decide) t eq
  have HaveE0PDExtAt (t : State) (eq : t.regs = s.regs) : HaveE0PDExt () t = .ok true t :=
    regimen .FEAT_E0PD true (by decide) t eq
  have AArch64_HaveHPDExtAt (t : State) (eq : t.regs = s.regs) : AArch64_HaveHPDExt () t = .ok true t :=
    regimen .FEAT_HPDS true (by decide) t eq
  have HaveMTE4ExtAt (t : State) (eq : t.regs = s.regs) : HaveMTE4Ext () t = .ok false t :=
    regimen .FEAT_MTE4 false (by decide) t eq
  have HaveRMEAt (t : State) (eq : t.regs = s.regs) : HaveRME () t = .ok false t :=
    regimen .FEAT_RME false (by decide) t eq
  have HaveTrapLoadStoreMultipleDeviceExtAt (t : State) (eq : t.regs = s.regs) : HaveTrapLoadStoreMultipleDeviceExt () t = .ok false t :=
    regimen .FEAT_LSMAOC false (by decide) t eq
  have HaveFeatCMOWAt (t : State) (eq : t.regs = s.regs) : HaveFeatCMOW () t = .ok false t :=
    regimen .FEAT_CMOW false (by decide) t eq
  have HaveAccessFlagUpdateExtAt (t : State) (eq : t.regs = s.regs) : HaveAccessFlagUpdateExt () t = .ok true t :=
    regimen .FEAT_HAFDBS true (by decide) t eq
  have HaveDirtyBitModifierExtAt (t : State) (eq : t.regs = s.regs) : HaveDirtyBitModifierExt () t = .ok true t :=
    regimen .FEAT_HAFDBS true (by decide) t eq
  have Have52BitIPAAndPASpaceExtAt (t : State) (eq : t.regs = s.regs) : Have52BitIPAAndPASpaceExt () t = .ok false t :=
    regimen .FEAT_LPA2 false (by decide) t eq
  have HaveS1PIExtAt (t : State) (eq : t.regs = s.regs) : HaveS1PIExt () t = .ok false t :=
    regimen .FEAT_S1PIE false (by decide) t eq
  have HavePAN3ExtAt (t : State) (eq : t.regs = s.regs) : HavePAN3Ext () t = .ok true t :=
    regimen .FEAT_PAN3 true (by decide) t eq
  have HaveTHExtAt (t : State) (eq : t.regs = s.regs) : HaveTHExt () t = .ok false t :=
    regimen .FEAT_THE false (by decide) t eq
  have HaveAccessFlagUpdateForTableExtAt (t : State) (eq : t.regs = s.regs) : HaveAccessFlagUpdateForTableExt () t = .ok false t :=
    regimen .FEAT_HAFT false (by decide) t eq
  have HaveFeatMECAt (t : State) (eq : t.regs = s.regs) : HaveFeatMEC () t = .ok false t :=
    regimen .FEAT_MEC false (by decide) t eq
  have readBind {α β : Type} (reg : RegisterRef Regs α) (rest : α → SailM β) (t : State) :
      (readReg reg >>= rest) t = rest (reg.get t.regs) t := rfl
  change Runs (AArch64_S1TTWParamsEL20 .SS_NonSecure range) s
    (fun wp t => t.regs = s.regs ∧ Gb10HostWalkFields s.regs wp)
  unfold AArch64_S1TTWParamsEL20
  refine Runs.bind ⟨_, first, seeded, ?_⟩
  simp only [bind_assoc]
  refine Runs.bind ⟨false, first, Have128BitDescriptorExtAt first f0, ?_⟩
  simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
  refine Runs.bind (Runs.mono (P := fun wp t =>
    t.regs = s.regs ∧ wp.txsz = 16#6 ∧ wp.d128 = 0#1 ∧ wp.mtx = 0#1) ?_ ?_)
  · rw [f0] at got0 got1
    unfold Runs
    cases range
    · simp only [show (VARange.VARange_LOWER == .VARange_LOWER) = true from rfl,
        Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind, readBind, f0, lRegs,
        Regime.bind_okS got0, Regime.bind_okS (HaveSVEAt _ lRegs), Regime.bind_okS (HavePACExtAt _ lRegs),
        Regime.bind_okS (HaveE0PDExtAt _ lRegs), Regime.bind_okS (AArch64_HaveHPDExtAt _ lRegs),
        Regime.bind_okS (HaveMTE4ExtAt _ lRegs), BitVec.reduceBEq, pure_apply]
      exact ⟨_, lower, rfl, lRegs, lo, rfl, rfl⟩
    · simp only [show (VARange.VARange_UPPER == .VARange_LOWER) = false from rfl,
        Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind, readBind, f0, uRegs,
        Regime.bind_okS got1, Regime.bind_okS (HaveSVEAt _ uRegs), Regime.bind_okS (HavePACExtAt _ uRegs),
        Regime.bind_okS (HaveE0PDExtAt _ uRegs), Regime.bind_okS (AArch64_HaveHPDExtAt _ uRegs),
        Regime.bind_okS (HaveMTE4ExtAt _ uRegs), BitVec.reduceBEq, pure_apply]
      exact ⟨_, upper, rfl, uRegs, hi, rfl, rfl⟩
  · intro wp t info
    obtain ⟨regs, addressSize, descriptorSize, mtx⟩ := info
    unfold Runs
    have noIPA : (do
      if (wp.tgx == TGx.TGx_4KB) || (wp.tgx == TGx.TGx_16KB) then
        Have52BitIPAAndPASpaceExt ()
      else pure false : SailM Bool) t = .ok false t := by
      split <;> first | exact Have52BitIPAAndPASpaceExtAt _ regs | rfl
    simp only [bind_assoc, pure_bind, readBind,
      Regime.bind_okS (HaveAIEExtAt _ regs), Regime.bind_okS (level _ regs),
      Regime.bind_okS (HaveRMEAt _ regs), Regime.bind_okS (HaveTrapLoadStoreMultipleDeviceExtAt _ regs),
      Regime.bind_okS (HaveFeatCMOWAt _ regs), Regime.bind_okS (HaveAccessFlagUpdateExtAt _ regs),
      Regime.bind_okS (HaveDirtyBitModifierExtAt _ regs), Regime.bind_okS noIPA,
      Regime.bind_okS (HaveS1PIExtAt _ regs), Regime.bind_okS (HavePAN3ExtAt _ regs),
      Regime.bind_okS (HaveTHExtAt _ regs), Regime.bind_okS (HaveAccessFlagUpdateForTableExtAt _ regs),
      Regime.bind_okS (HaveFeatMECAt _ regs), descriptorSize, BitVec.reduceBEq,
      Bool.not_false, Bool.false_eq_true, Bool.false_and, ↓reduceIte, pure_apply]
    refine ⟨_, t, rfl, regs, ?_⟩
    constructor
    · exact addressSize
    · simp only [mtx, BitVec.reduceBEq, Bool.and_self]
    · rfl
    · rfl
    all_goals first | rfl | (rw [← regs])

theorem gb10_getHostWalkFields_el20 (address : BitVec 64) (s : State)
    (matched : MatchesChipFull gb10 s.regs)
    (lo : _get_TCR_EL2_Type_T0SZ (Register.TCR_EL2.get s.regs) = 16#6)
    (hi : _get_TCR_EL2_Type_T1SZ (Register.TCR_EL2.get s.regs) = 16#6) :
    ∃ wp t, AArch64_GetS1TTWParams .Regime_EL20 .SS_NonSecure address s = .ok wp t ∧
      t.regs = s.regs ∧ Gb10HostWalkFields s.regs wp := by
  let seeded := bumpState 1274 s
  have sampled : ∃ value, (do let l ← PreSail.occLabel 1274; undefined_S1TTWParams l ()) s =
      .ok value seeded := ⟨_, rfl⟩
  obtain ⟨_, prefixRan⟩ := sampled
  obtain ⟨wp, t, actual, regs, values⟩ :=
    gb10_hostWalkFields_el20 (AArch64_GetVARange address) seeded matched lo hi
  refine ⟨wp, t, ?_, regs, values⟩
  simp only [AArch64_GetS1TTWParams, Regime.bind_okS prefixRan]
  exact actual


end IsaWitness.Chip.GB10
end
