/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Cycle.Proof.S3V2.Defs
public import IsaWitness.Cycle.Proof.S3V2.EarlyEnd
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.Off.Pmu
import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Regime IsaWitness.Std.Debug.Off
open IsaWitness.Std.Kit.StepRuntime

namespace IsaWitness.Std.Cycle.Proof.S3V2Surge
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

variable [IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]
  [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.SpePost.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts]

source_success_projection_frame pmu_edscr : fun (ev : BitVec 16) => PMUEvent ev
  using (fun s : State => Register._EDSCR.get s.regs)

private theorem edscrOk_of_off' (s : State) (h : Debug.Off s) :
    (Register._EDSCR.get s.regs).extractLsb' 0 6 ∈ ([1#6, 2#6] : List (BitVec 6)) := by
  obtain ⟨w, hw, _, _, hst⟩ := h.noHalt.edscr
  obtain ⟨t, hrun, _⟩ := hw s ⟨rfl, rfl, rfl, rfl⟩
  simp only [EDSCR_read, bind, EStateM.bind, pure, EStateM.pure, PreSail.readReg_apply] at hrun
  have hwv : w = Sail.BitVec.updateSubrange (Register._EDSCR.get s.regs) 30 29
      (BitVec.slice (Register.MDCCSR_EL0.get s.regs) 29 2) := by
    injection hrun with h1 _; exact h1.symm
  subst hwv
  have key : ∀ (raw : BitVec 32) (m : BitVec 2),
      (Sail.BitVec.updateSubrange raw 30 29 m).extractLsb' 0 6 = raw.extractLsb' 0 6 := by
    intro raw m
    apply BitVec.eq_of_getElem_eq; intro i hi
    simp [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', BitVec.getElem_extractLsb']
    have h29 : decide (i < 29) = true := by simp; omega
    simp only [h29, Bool.not_true, Bool.and_false, Bool.false_and, Bool.or_false]
    rcases i with _|_|_|_|_|_|i <;> first | rfl | omega
  have hs : _get_EDSCR_Type_STATUS
      (Sail.BitVec.updateSubrange (Register._EDSCR.get s.regs) 30 29
        (BitVec.slice (Register.MDCCSR_EL0.get s.regs) 29 2)) =
      (Register._EDSCR.get s.regs).extractLsb' 0 6 := by
    rw [← key (Register._EDSCR.get s.regs) (BitVec.slice (Register.MDCCSR_EL0.get s.regs) 29 2)]
    rfl
  rw [hs] at hst
  rcases hst with h1 | h1 <;> rw [h1] <;> decide

/-- D903: closes `S3V2Top.Leaves.retire_of_ready` (v10 `S3Retire`). -/
theorem retire_of_ready : S3V2F.retire_of_ready := by
  intro sR hstep hns hel0 henc hIT
  obtain ⟨sP, hrun, hmem, htags, _hev, hch, hregs⟩ :=
    Debug.Off.pmu_quiet sR hstep.off hstep.user PMU_EVENT_INST_RETIRED
  have fPC : sP.regs._PC = sR.regs._PC := by
    have := congrArg Regs._PC hregs; simpa [Footprint.restore, CycleAmbient, Loc.copy] using this
  have fBT : Register.__BranchTaken.get sP.regs = Register.__BranchTaken.get sR.regs := by
    have := congrArg Register.__BranchTaken.get hregs
    simpa [Footprint.restore, CycleAmbient, Loc.copy] using this
  have fTI : Register.__ThisInstr.get sP.regs = Register.__ThisInstr.get sR.regs := by
    have := congrArg Register.__ThisInstr.get hregs
    simpa [Footprint.restore, CycleAmbient, Loc.copy] using this
  have fBN : Register.BTypeNext.get sP.regs = Register.BTypeNext.get sR.regs := by
    have := congrArg Register.BTypeNext.get hregs
    simpa [Footprint.restore, CycleAmbient, Loc.copy] using this
  have fPS : sP.regs.PSTATE = sR.regs.PSTATE := by
    have := congrArg Regs.PSTATE hregs; simpa [Footprint.restore, CycleAmbient, Loc.copy] using this
  have fEnc : Register.__ThisInstrEnc.get sP.regs = Register.__ThisInstrEnc.get sR.regs := by
    have := congrArg Register.__ThisInstrEnc.get hregs
    simpa [Footprint.restore, CycleAmbient, Loc.copy] using this
  have fIT : Register.ShouldAdvanceIT.get sP.regs = Register.ShouldAdvanceIT.get sR.regs := by
    have := congrArg Register.ShouldAdvanceIT.get hregs
    simpa [Footprint.restore, CycleAmbient, Loc.copy] using this
  have fSPE : Register.SPESampleInFlight.get sP.regs = Register.SPESampleInFlight.get sR.regs := by
    have := congrArg Register.SPESampleInFlight.get hregs
    simpa [Footprint.restore, CycleAmbient, Loc.copy] using this
  have fFeat : sP.regs.FeatureImpl = sR.regs.FeatureImpl := by
    have := congrArg Regs.FeatureImpl hregs
    simpa [Footprint.restore, CycleAmbient, Loc.copy] using this
  have fSCR : sP.regs.bank_BitVec_64 .SCR_EL3 = sR.regs.bank_BitVec_64 .SCR_EL3 := by
    have := congrFun (congrArg Regs.bank_BitVec_64 hregs) .SCR_EL3
    simpa [Footprint.restore, CycleAmbient, Loc.copy, RegMap.set] using this
  have fMDSCR : sP.regs.bank_BitVec_64 .MDSCR_EL1 = sR.regs.bank_BitVec_64 .MDSCR_EL1 := by
    have := congrFun (congrArg Regs.bank_BitVec_64 hregs) .MDSCR_EL1
    simpa [Footprint.restore, CycleAmbient, Loc.copy, RegMap.set] using this
  have hel0P : sP.regs.PSTATE.EL = 0#2 := by rw [fPS]; exact hel0
  have hEpP : CycleEpilogueReady sP := by
    refine ⟨by rw [fSPE]; exact hstep.off.speIdle, fun _ => ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold featureAt; rw [fFeat]; exact hns.1
    · unfold haveEL featureAt; rw [fFeat]; exact hns.2.1
    · show _get_SCR_EL3_Type_NS (sP.regs.bank_BitVec_64 .SCR_EL3) = 1#1
      rw [fSCR]; exact hns.2.2
    · unfold noAArch32Above featureAt; rw [fFeat]; exact hstep.user.noAArch32Above
    · unfold featureAt; rw [fFeat]; exact hstep.user.aa64el0
    · rw [hel0P]; exact fun h => False.elim (el2_ne h.symm)
    · show _get_MDSCR_EL1_Type_SS (sP.regs.bank_BitVec_64 .MDSCR_EL1) = 0#1
      rw [fMDSCR]; exact hstep.off.mdscr.1
  obtain ⟨t, hSync, hed⟩ :=
    syncEnd_of_epilogueReady sP hEpP (by rw [fIT]; exact hIT) (Or.inl (by rw [fEnc]; exact henc))
  refine ⟨sP, t, hrun, hSync.1, ?_, by rw [hSync.2.1.elPreserved]; exact hel0P, ?_⟩
  · exact {
      pcAdvance := by rw [hSync.2.1.pcAdvance, fPC, fBT]
      btypeUpdate := fun h => by rw [hSync.2.1.btypeUpdate (by rw [fTI]; exact h), fBN]
      btypeNextZero := hSync.2.1.btypeNextZero
      notGuarded := hSync.2.1.notGuarded
      elPreserved := by rw [hSync.2.1.elPreserved, fPS]
      memPreserved := by rw [hSync.2.1.memPreserved, hmem]
      tagsPreserved := by rw [hSync.2.1.tagsPreserved, htags]
      choicePreserved := by rw [hSync.2.1.choicePreserved, hch] }
  · rw [hed]
    have hedP : Register._EDSCR.get sP.regs = Register._EDSCR.get sR.regs :=
      pmu_edscr PMU_EVENT_INST_RETIRED sR () sP hrun
    rw [hedP]
    exact edscrOk_of_off' sR hstep.off

end IsaWitness.Std.Cycle.Proof.S3V2Surge
