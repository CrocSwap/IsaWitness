/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.CacheFaultProducer
public import IsaWitness.Chip.GB10.CacheTagReturn
import all IsaWitness.Chip.GB10.CacheTagReturn
import IsaWitness.Chip.GB10.CacheLeafUntagged
import IsaWitness.Std.UserView.Exception.Internal.Frames.S1WalkTags
import all IsaWitness.Chip.GB10.CacheFaultProducer
import all IsaWitness.Chip.GB10.ReleaseWalkFields
import all IsaWitness.Std.UserView.Decode.Forms.Internal.CacheFullTranslateFault
import all IsaWitness.Std.UserView.DecodeEL0.CacheStageOneFault
import all IsaWitness.Std.UserView.Exception.Internal.Frames.CacheWalkFaultLoop
import all IsaWitness.Std.Arch.Exception.Internal.Frames.CacheWalkFaultFlow

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.Exception IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.UserView.Decode.CacheWalk
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Chip

namespace IsaWitness.Chip.GB10
open CacheMaintenance
set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 400000

private def MeasuredWalkAttrs (wp : S1TTWParams) : Prop :=
  wp.aie = 0#1 ∧ wp.mtx = 0#1 ∧ wp.mair = vheMair

private theorem hostWalkAttrs {base s t u : State} (vhe : VheWitnessShape base)
    (kernel : vheKernelTcrT1sz.holds (Register.TCR_EL2.get base.regs))
    (same : walkSnapshot s = walkSnapshot base) (regs : t.regs = s.regs)
    (va : BitVec 64) (wp : S1TTWParams)
    (actual : AArch64_GetS1TTWParams .Regime_EL20 .SS_NonSecure va t = .ok wp u) :
    MeasuredWalkAttrs wp := by
  have snap := (snapRegs regs).trans same
  have patch := patch_actual snap
  have tcr : Register.TCR_EL2.get t.regs = Register.TCR_EL2.get base.regs := by rw [← patch]; rfl
  have mair : Register.MAIR_EL2.get t.regs = vheMair := by rw [← patch]; exact vhe.mair
  obtain ⟨_, lo, hi⟩ := vheHostTxsz vhe kernel
  obtain ⟨chosen, finish, ran, _, fields⟩ := gb10_getHostWalkFields_el20 va t
    (cacheWalk_matches gb10 snap vhe.hardware.full) (by rw [tcr]; exact lo) (by rw [tcr]; exact hi)
  rw [actual] at ran
  obtain ⟨rfl, _⟩ := EStateM.Result.ok.inj ran
  have supported := fields.supported
  simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at supported
  exact ⟨supported.2.2.2.1, supported.2.2.2.2.1, by rw [fields.mair, mair]; rfl⟩

/-- A successful live TLB-off host translation uses the measured GB10 MAIR without allocation tagging. -/
theorem gb10_cacheFullTranslate_untagged
    {base s : State} (vhe : VheWitnessShape base) (phase : CycleExecReady base)
    (kernel : vheKernelTcrT1sz.holds (Register.TCR_EL2.get base.regs))
    (tlb : Register.__tlb_enabled.get base.regs = false)
    (same : walkSnapshot s = walkSnapshot base)
    (va : BitVec 64) (acc : AccessDescriptor) (aligned : Bool)
    (el : acc.el = EL0) (ns : acc.ss = .SS_NonSecure) (noLs64 : acc.ls64 = false)
    (noFetch : (acc.acctype == .AccessType_IFETCH) = false)
    (ad : AddressDescriptor) (u : State) (actual : AArch64_FullTranslate va acc aligned s = .ok ad u) :
    NormalUntagged ad := by
  have noRme : featureAt base.regs .FEAT_RME = false :=
    featureAt_of_commonFeature (matchesChip_of_full vhe.hardware.full) (by decide)
  have off : WalkOff base := ⟨tlb, noRme⟩
  refine (hostFullTranslate_post_of_stageOne va acc aligned s
    (fun out => out.memattrs.tags ≠ .MemTag_AllocationTagged) noFetch ?_ ?_ ad u actual).2
  · intro t regs
    exact hostTranslationRegime acc vhe phase el ((snapRegs regs).trans same)
  · intro t regs f none access _ gpc
    have snap := (snapRegs regs).trans same
    refine hostStageOne_untagged_of_walk hostWalkReturnedFault acc va aligned f t
      (hostStageOneControls va acc vhe kernel snap ns) (off.keep snap)
      access none gpc noFetch noLs64 MeasuredWalkAttrs ?_ ?_
    · intro entry finish wp next ran
      rw [ns] at ran
      exact hostWalkAttrs vhe kernel snap next va wp ran
    · intro wp input start done result attrs d128 ds haft _ controls _ walked clean
      exact s1Walk_leaf_untagged input wp va acc start done controls.1 controls.2 d128 haft
        (fun st mr ss d => nextLeaf64_untagged st mr ss wp d attrs.1 d128 ds attrs.2.1 attrs.2.2)
        result walked clean


end IsaWitness.Chip.GB10
end
