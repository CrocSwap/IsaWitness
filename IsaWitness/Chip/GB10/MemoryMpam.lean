/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.MemoryControls
public import IsaWitness.Std.Kit.Memory.Internal.MpamASIMD

@[expose] public section

/-! MPAM data-access defaults for the GB10 VHE profile. -/

open Sail ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.Mem IsaWitness.Std.Regime

namespace IsaWitness.Chip.GB10

set_option autoImplicit false

/-- Zero-valued data selectors when MPAM is enabled. These are programmed
by privileged software independently of the per-core hardware feature rows. -/
def DefaultMpamDataSelectors (r : Regs) : Prop :=
  mpamEnabled r = true →
    _get_MPAM0_EL1_Type_PARTID_D (Register.MPAM0_EL1.get r) = 0#16 ∧
    _get_MPAM0_EL1_Type_PMG_D (Register.MPAM0_EL1.get r) = 0#8

private theorem vheDefaultData (r : Regs)
    (tge : _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get r) = 1#1)
    (e2h : _get_HCR_EL2_Type_E2H (Register.HCR_EL2.get r) = 1#1)
    (ids : _get_MPAM0_EL1_Type_PARTID_D (Register.MPAM0_EL1.get r) = 0#16 ∧
      _get_MPAM0_EL1_Type_PMG_D (Register.MPAM0_EL1.get r) = 0#8)
    (space : PARTIDspaceType) :
    genMpam0 r space = defaultInfo space := by
  have hel : effEL r = EL0 := by
    simp only [effEL, gstplk, hcr2, tge, BitVec.reduceBEq, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte]
  have hv : isVirtual EL0 r = false := by
    simp only [isVirtual, hcr2, tge, e2h, EL0, EL1, BitVec.reduceBEq, Bool.or_self,
      Bool.and_false, Bool.false_and]
  have hpart : partidOf EL0 r = 0#16 := by
    have h : (EL0 == EL1) = false := rfl
    simp only [partidOf, h, Bool.false_eq_true, ↓reduceIte, ids.1]
  have hpmg : pmgOf EL0 r = 0#8 := by
    have h : (EL0 == EL1) = false := rfl
    simp only [pmgOf, h, Bool.false_eq_true, ↓reduceIte, ids.2]
  have hpid : genPartid EL0 r = (0#16, false) := by
    simp [genPartid, hpart, hv]
  have hpg : genPmg EL0 false r = 0#8 := by
    simp [genPmg, hpmg]
  simp only [genMpam0, hel, hpid, hpg, defaultInfo]
  rfl

/-- On a matching GB10 VHE host, general-purpose and SIMD/FP data use the
same default NonSecure PARTID and PMG, whether firmware enabled MPAM or not. -/
theorem gb10_vhe_default_mpam {r : Regs} (m : MatchesChipFull gb10 r)
    (hcr : Register.HCR_EL2.get r = vheHcr)
    (ns : security0 r = .SS_NonSecure)
    (selectors : DefaultMpamDataSelectors r) :
    mpamGPR0 r = defaultInfo .PIdSpace_NonSecure ∧
    mpamASIMD0 r = defaultInfo .PIdSpace_NonSecure := by
  have hpart : p0 r = .PIdSpace_NonSecure := by
    simp [p0, ns, PARTIDspaceFromSS]
  have halt : p2 r = .PIdSpace_NonSecure := by
    have hRme := gb10_no_rme
    have hrme : featureAt r .FEAT_RME = false :=
      featureAt_of_commonFeature (matchesChip_of_full m) hRme
    have hv0 := (gb10_mpam_features m).2.2
    simp [p2, forceOn, hv0, p1, altOn, hrme, hpart]
  have hSecDefault : sdeflt r = false := by
    have hn : (SecurityState.SS_NonSecure == SecurityState.SS_Secure) = false := rfl
    simp only [sdeflt, ns, hn, Bool.and_false]
  have tge : _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get r) = 1#1 := by rw [hcr]; rfl
  have e2h : _get_HCR_EL2_Type_E2H (Register.HCR_EL2.get r) = 1#1 := by rw [hcr]; rfl
  have hstream : SimdAccess.streaming r = false := by
    have hs := featureAt_of_allCores (matchesChip_of_full m) gb10_no_sme
    simp [SimdAccess.streaming, hs]
  have vecEq (p : PARTIDspaceType) : genVectorMpam false r p = genMpam0 r p := rfl
  cases he : mpamEnabled r
  · simp [mpamGPR0, mpamASIMD0, defaultFirst, hpart, he, halt]
  · have hv := vheDefaultData r tge e2h (selectors he) .PIdSpace_NonSecure
    simp [mpamGPR0, mpamASIMD0, defaultFirst, hpart, he, hSecDefault, halt, hstream, vecEq, hv]


end IsaWitness.Chip.GB10
