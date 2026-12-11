/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
import all IsaWitness.Std.UserView.Exception.Internal.Frames.S1WalkOuter
import all IsaWitness.Std.UserView.Translate.Internal.Frames.S1WalkFacts
import all IsaWitness.Std.UserView.DecodeEL0.CacheStageOneFault
public import IsaWitness.Std.UserView.Decode.Forms.Internal.CacheFullTranslateFault
public import IsaWitness.Chip.GB10.ReleaseWalkControls
public import IsaWitness.Chip.CacheWalkControls
import all IsaWitness.Std.UserView.Exception.Internal.Frames.CacheWalkFaultLoop
import all IsaWitness.Chip.GB10.ReleaseWalkFields
import all IsaWitness.Std.UserView.Translate.Internal.Frames.CacheWalkFrame
import all IsaWitness.Std.UserView.DecodeEL0.CacheWalkReadiness
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Agreement.Internal.HostWalkQueries
import all IsaWitness.Std.Arch.Translate.Internal.L2.S1Top

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.Exception IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.UserView.Decode.CacheWalk
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Chip
set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 200000

namespace IsaWitness.Chip.GB10

private theorem hostStageOneControls {base s : State} (va : BitVec 64) (acc : AccessDescriptor)
    (vhe : VheWitnessShape base) (kernel : vheKernelTcrT1sz.holds (Register.TCR_EL2.get base.regs))
    (same : walkSnapshot s = walkSnapshot base) (ns : acc.ss = .SS_NonSecure) :
    HostStageOneControls s va acc := by
  have patch := patch_actual same
  have tcr : Register.TCR_EL2.get s.regs = Register.TCR_EL2.get base.regs := by rw [← patch]; rfl
  have sctlr : Register.SCTLR_EL2.get s.regs = Register.SCTLR_EL2.get base.regs := by rw [← patch]; rfl
  have matched := cacheWalk_matches gb10 same vhe.hardware.full
  have m := (gb10_vhe_mmu_controls vhe).1
  rw [← sctlr] at m
  have ready := s1Enabled_host (s := s) acc.acctype m
  obtain ⟨_, lo, hi⟩ := vheHostTxsz vhe kernel
  have lowSlice : _get_TCR_EL2_Type_T0SZ (Register.TCR_EL2.get s.regs) = 16#6 := by
    rw [tcr]
    exact lo
  have highSlice : _get_TCR_EL2_Type_T1SZ (Register.TCR_EL2.get s.regs) = 16#6 := by
    rw [tcr]
    exact hi
  have feature (f : Feature) (value : Bool) (given : gb10.commonFeature f = some value) :
      featureAt s.regs f = value := featureAt_of_commonFeature (matchesChip_of_full matched) given
  refine ⟨EvalTo.ofDetH (s1en_det _ rfl _ s) ready rfl, ?_, ?_⟩
  · intro t registers
    rw [ns]
    obtain ⟨wp, u, ran, eq, fields⟩ := gb10_getHostWalkFields_el20 va t
      (registers.symm ▸ matched) (registers.symm ▸ lowSlice) (registers.symm ▸ highSlice)
    have supported := fields.supported
    simp only [Bool.and_eq_true, beq_iff_eq] at supported
    exact ⟨wp, u, ran, eq, fields.d128, fields.ds, fields.txsz, supported.1.2⟩
  · intro tg
    obtain ⟨mn, mx, minRun, maxRun, low, high⟩ := hostSizeBounds
      (feature .FEAT_LVA false (by decide)) (feature .FEAT_LVA3 false (by decide))
      (feature .FEAT_TTST true (by decide)) tg
    exact ⟨mn, mx, EvalTo.ofDetH (minTxSZ_det .Regime_EL20 0#1 0#1 tg s) minRun rfl,
      EvalTo.ofDetH (maxTxSZ_det tg s) maxRun rfl, low, high⟩

private theorem hostTranslationRegime {base s : State} (acc : AccessDescriptor)
    (vhe : VheWitnessShape base) (phase : CycleExecReady base) (el : acc.el = EL0)
    (same : walkSnapshot s = walkSnapshot base) :
    Runs (TranslationRegime acc.el) s (fun r u => r = .Regime_EL20 ∧ u.regs = s.regs) := by
  have patch := patch_actual same
  have patched := (walkReg_eq base.regs s.regs).trans patch
  have bank : s.regs.FeatureImpl = base.regs.FeatureImpl :=
    (congrArg Regs.FeatureImpl patched).symm
  have feature (f : Feature) : featureAt s.regs f = featureAt base.regs f := by
    unfold featureAt
    rw [bank]
  have hcr : Register.HCR_EL2.get s.regs = Register.HCR_EL2.get base.regs := by rw [← patch]; rfl
  have scr : Register.SCR_EL3.get s.regs = Register.SCR_EL3.get base.regs := by rw [← patch]; rfl
  have host : SimdAccess.hostAt s.regs = true := by
    simpa only [SimdAccess.hostAt, SimdAccess.hostBits, SimdAccess.el2At, SimdAccess.hasEL2,
      SimdAccess.hasEL3, SimdAccess.nonSecure, SimdAccess.secureEL2, SimdAccess.secureEL2Allowed,
      feature, hcr, scr] using vheHostAt vhe
  obtain ⟨step, secure⟩ := (cycleExecReady_iff s).1 (execReady_of_snapshot phase same)
  obtain ⟨u, ran, eq⟩ := gb10_translationRegime_vhe s step.user secure host
  rw [el]
  exact ⟨_, u, ran, rfl, eq⟩

/-- GB10 release discharges the fault producer at the actual FullTranslate state. -/
theorem gb10_cacheFullTranslate_fault_of_walk (walkProof : HostWalkReturnedFault)
    {base s : State} (vhe : VheWitnessShape base) (phase : CycleExecReady base)
    (kernel : vheKernelTcrT1sz.holds (Register.TCR_EL2.get base.regs))
    (tlb : Register.__tlb_enabled.get base.regs = false)
    (same : walkSnapshot s = walkSnapshot base)
    (va : BitVec 64) (acc : AccessDescriptor) (aligned : Bool)
    (el : acc.el = EL0) (ns : acc.ss = .SS_NonSecure) (noLs64 : acc.ls64 = false)
    (noFetch : (acc.acctype == .AccessType_IFETCH) = false)
    (ad : AddressDescriptor) (u : State) (actual : AArch64_FullTranslate va acc aligned s = .ok ad u)
    (fault : IsFault ad = true) :
    TranslationFaultShape ad.fault ∧ (ad.fault.access.acctype == .AccessType_IFETCH) = false := by
  have noRme : featureAt base.regs .FEAT_RME = false :=
    featureAt_of_commonFeature (matchesChip_of_full vhe.hardware.full) (by decide)
  have off : WalkOff base := ⟨tlb, noRme⟩
  refine hostFullTranslate_fault_of_walk walkProof va acc aligned s (off.keep same) noFetch noLs64 ?_ ?_
    ad u actual fault
  · intro t regs
    exact hostTranslationRegime acc vhe phase el ((snapRegs regs).trans same)
  · intro t regs
    exact hostStageOneControls va acc vhe kernel ((snapRegs regs).trans same) ns


private theorem hostWalkReturnedFault : HostWalkReturnedFault := by
  intro f wp va acc s t tlb rme d128 haft start0 start3 fields status out actual
  simpa only [AllowedStatus] using
    s1Walk_host_fault f wp va acc s t tlb rme d128 haft start0 start3 fields status out actual

/-- A fault returned by the live TLB-off GB10 host translator satisfies abort serialization. -/
theorem gb10_cacheFullTranslate_fault
    {base s : State} (vhe : VheWitnessShape base) (phase : CycleExecReady base)
    (kernel : vheKernelTcrT1sz.holds (Register.TCR_EL2.get base.regs))
    (tlb : Register.__tlb_enabled.get base.regs = false)
    (same : walkSnapshot s = walkSnapshot base)
    (va : BitVec 64) (acc : AccessDescriptor) (aligned : Bool)
    (el : acc.el = EL0) (ns : acc.ss = .SS_NonSecure) (noLs64 : acc.ls64 = false)
    (noFetch : (acc.acctype == .AccessType_IFETCH) = false)
    (ad : AddressDescriptor) (u : State) (actual : AArch64_FullTranslate va acc aligned s = .ok ad u)
    (fault : IsFault ad = true) :
    TranslationFaultShape ad.fault ∧ (ad.fault.access.acctype == .AccessType_IFETCH) = false :=
  gb10_cacheFullTranslate_fault_of_walk hostWalkReturnedFault vhe phase kernel tlb same
    va acc aligned el ns noLs64 noFetch ad u actual fault


end IsaWitness.Chip.GB10
end
