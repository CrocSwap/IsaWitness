/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.SveFetchFacts
public import IsaWitness.Std.Cycle.Proof.S3ReachExecInv
import all IsaWitness.Std.Cycle.Proof.S3ReachExecInv
import all IsaWitness.Std.Cycle.Outcome
import all IsaWitness.Std.Cycle.DataMemory
import all IsaWitness.Std.Cycle.Proof.S3Parts
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.Cycle.Proof.S3Fetch
import all IsaWitness.Std.Cycle.Proof.S4Fetch
import all IsaWitness.Std.Cycle.Kit.Taken.Internal.TakenInv
import all IsaWitness.Std.Cycle.Proof.S3PartsSat
import all IsaWitness.Std.UserView.Cycle.Internal.CycleExecuteFrames
import all IsaWitness.Std.UserView.Cycle.Internal.CycleEncoding
import all IsaWitness.Std.UserView.UserView.ReleaseSetupFrame
import all IsaWitness.Std.UserView.Cycle.Internal.CycleStmt
import all IsaWitness.Std.Kit.LoadStore.BigEndian
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.UserView.Fetch.Internal.ArchFactsProof.C2a
import all IsaWitness.Std.Arch.Memory.Internal.StorePair
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.UserView.CycleExecuteFrames
open IsaWitness.Std.Kit.Core.ObservationFrame
open IsaWitness.Std.Cycle.Proof
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxHeartbeats 2200000
public section

theorem sve_s4_b64_eq {s s4 : IsaWitness.Std.State} {c : Translate.Cfg}
    {acc : AccessDescriptor} (H : SveFetchHyp s c acc) {drawn : __InstrEnc × BitVec 32}
    (hRF : ReachFetch s s4 drawn) (k : Bank_BitVec_64) :
    s4.regs.bank_BitVec_64 k = s.regs.bank_BitVec_64 k := by
  obtain ⟨req, s0, s1, s2, s3, hdraws, hpend, hreset, hpref, haddr⟩ := hRF
  have hs0 : s0 = s := cycleDraws_state hdraws
  subst hs0
  have hStep0 : StepReady s0 := userReadyCycle_to_stepReady H.ready H.hnoReset
  have hSame1 := takePending_false_same hStep0.user.aarch64 hpend
  have hStep1 : StepReady s1 := takePending_false_stepReady hStep0 hpend
  have hs2 : s2 = s1 := by
    rw [resetCheck_notReset s1 hStep1.btt] at hreset
    exact (EStateM.Result.ok.inj hreset).2.symm
  subst hs2
  have hsPrefEq : s3 = { s2 with regs := CyclePrefix.pipeRegister.set () s2.regs } :=
    CyclePrefix.userPrefix_state hStep1.cycle.edesrZero hpref
  have hStepPref : StepReady s3 := by rw [hsPrefEq]; exact CyclePrefix.stepReady_Pipe s2 hStep1
  have hAddrRun := userFetchAddr_run s3 hStepPref.user.aarch64
  have hs4 : s4 = { s3 with regs := { s3.regs with ShouldAdvanceIT := false, ShouldAdvanceSS := true } } :=
    (EStateM.Result.ok.inj (haddr.symm.trans hAddrRun)).2
  have h42 : s4.regs.bank_BitVec_64 k = s2.regs.bank_BitVec_64 k := by
    rw [hs4, hsPrefEq]; rfl
  exact h42.trans (congrArg (fun r : Regs => r.bank_BitVec_64 k) hSame1.1)


theorem sve_reachExec_execInv_base {s : IsaWitness.Std.State} {c : Translate.Cfg}
    {acc : AccessDescriptor} (H : SveFetchHyp s c acc)
    {sF sX : IsaWitness.Std.State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (hReach : ReachExec s sF sX drawn w) :
    ExecInv sX sX ∧ sX.regs.PSTATE.nRW = 0#1 ∧ sX.regs.FeatureImpl = s.regs.FeatureImpl := by
  obtain ⟨s4, hRF, hFetch, hMid⟩ := hReach
  obtain ⟨hU4, _, _, _, hFI4, _, _, _, _, hSCR4, hIT4⟩ :=
    sve_s4_chain s c acc H H.hnoReset s4 drawn hRF
  obtain ⟨w', hEqW, hRegsF, hStepF, _, _, _, _, _, _, _, _⟩ :=
    sve_fetchInstr_ok_facts s c acc H H.hnoReset H.noResidual H.hnoIllegal H.syncCfg H.nonSecure
      s4 drawn hRF (.__A64, w) sF hFetch
  have hwEq : w = w' := (Prod.mk.inj hEqW).2
  subst hwEq
  obtain ⟨tX, hMid', hStepX, _⟩ := CycleExecuteFrames.userMid_ready_config sF .__A64 w hStepF
  have htEq : tX = sX := (EStateM.Result.ok.inj (hMid'.symm.trans hMid)).2
  subst tX
  have hA64X : ThisInstrA64 sX.regs := userMid_a64_of_ok w hMid
  have hFIX : sX.regs.FeatureImpl = s.regs.FeatureImpl := by
    have h1 := userMid_stable setupStable_featureImpl sF .__A64 w hStepF hMid
    rw [hRegsF] at h1
    exact h1.trans hFI4
  have hSCRX : Register.SCR_EL3.get sX.regs = Register.SCR_EL3.get s.regs := by
    have h1 := userMid_stable setupStable_scrEl3 sF .__A64 w hStepF hMid
    rw [hRegsF] at h1
    exact h1.trans hSCR4
  have hITX : Register.ShouldAdvanceIT.get sX.regs = false := by
    have h1 := userMid_stable setupStable_shouldAdvanceIT sF .__A64 w hStepF hMid
    rw [hRegsF] at h1
    exact h1.trans hIT4
  have hSveLen : Register.__max_implemented_sveveclen.get sX.regs =
      Register.__max_implemented_sveveclen.get s4.regs := by
    have h1 := userMid_stable (setupStable_bInt .__max_implemented_sveveclen) sF .__A64 w hStepF hMid
    rw [hRegsF] at h1
    exact h1
  have hSmeLen : Register.__max_implemented_smeveclen.get sX.regs =
      Register.__max_implemented_smeveclen.get s4.regs := by
    have h1 := userMid_stable (setupStable_bInt .__max_implemented_smeveclen) sF .__A64 w hStepF hMid
    rw [hRegsF] at h1
    exact h1
  have hfeat : ∀ f, featureAt sX.regs f = featureAt s.regs f := fun f => by simp [featureAt, hFIX]
  have hfeat4 : ∀ f, featureAt sX.regs f = featureAt s4.regs f := fun f => by
    simp [featureAt, hFIX, hFI4]
  have hNonSecX : UserView.NonSecureCycle sX.regs := by
    unfold UserView.NonSecureCycle
    exact ⟨by rw [hfeat]; exact H.nonSecure.1,
      by simpa only [Regime.haveEL, hfeat] using H.nonSecure.2.1,
      by rw [hSCRX]; exact H.nonSecure.2.2⟩
  have hImplX : ImplementationParametersWellFormed sX.regs := by
    unfold ImplementationParametersWellFormed maximumNonStreamingVectorLength
    rw [hSveLen, hSmeLen, hfeat4 .FEAT_SME_FA64, hfeat4 .FEAT_SME]
    exact hU4.implementationParameters
  have hSyncX : CycleSynchronousEntryConfig sX.regs := by
    have hl := H.syncCfg.1
    exact ⟨⟨by rw [hfeat]; exact hl.1, by rw [hfeat]; exact hl.2.1,
      ⟨by rw [hfeat]; exact hl.2.2.1.1, by rw [hfeat]; exact hl.2.2.1.2.1, by rw [hfeat]; exact hl.2.2.1.2.2⟩,
      by rw [hfeat]; exact hl.2.2.2.1, by rw [hfeat]; exact hl.2.2.2.2.1,
      by rw [hfeat]; exact hl.2.2.2.2.2.1, by rw [hfeat]; exact hl.2.2.2.2.2.2.1,
      by rw [hfeat]; exact hl.2.2.2.2.2.2.2.1,
      hImplX⟩,
      by rw [hfeat]; exact H.syncCfg.2.1,
      by rw [hfeat]; exact H.syncCfg.2.2⟩
  have hKmcF : KernelMaintainedCfg sF.regs := by
    rw [hRegsF]
    refine kmc_of_agree (r := s4.regs) (r' := fetchRegs s4 s4.regs._PC) ?_ hU4.cfg.software
    intro l hl
    simp only [kmcLocs, List.mem_cons, List.not_mem_nil, or_false] at hl
    have hSpeF : (fetchRegs s4 s4.regs._PC).bank_Bool .SPESampleInFlight = s4.regs.bank_Bool .SPESampleInFlight := by
      simp [fetchRegs, RegMap.set_ne]
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact copy_eq_self_of_eq (by simp [Loc.copy, fetchRegs])
    · exact copy_eq_self_of_eq (by simp [Loc.copy, fetchRegs])
    · exact copy_eq_self_of_eq (by simp [Loc.copy, fetchRegs])
    · exact copy_eq_self_of_eq (by simp [Loc.copy, fetchRegs])
    · exact copy_eq_self_of_eq (by simp [Loc.copy, fetchRegs])
    · exact copy_eq_self_of_eq (by simp [Loc.copy, fetchRegs])
    · exact copy_eq_self_of_eq (by simp [Loc.copy, fetchRegs])
    · exact copy_eq_self_of_eq (by simp [Loc.copy, fetchRegs])
    · exact copy_eq_self_of_eq (by simp [Loc.copy, fetchRegs])
    · exact copy_eq_self_of_eq (by simp only [Loc.copy, hSpeF])
    · exact copy_eq_self_of_eq (by simp [Loc.copy, fetchRegs])
    · exact copy_eq_self_of_eq (by simp [Loc.copy, fetchRegs])
    · exact copy_eq_self_of_eq (by simp [Loc.copy, fetchRegs])
    · exact copy_eq_self_of_eq (by simp [Loc.copy, fetchRegs])
    · exact copy_eq_self_of_eq (by simp [Loc.copy, fetchRegs])
    · exact copy_eq_self_of_eq (by simp [Loc.copy, fetchRegs])
    · exact copy_eq_self_of_eq (by simp [Loc.copy, fetchRegs])
    · exact copy_eq_self_of_eq (by simp [Loc.copy, fetchRegs])
    · exact copy_eq_self_of_eq (by simp [Loc.copy, fetchRegs])
    · exact copy_eq_self_of_eq (by simp [Loc.copy, fetchRegs])
    · exact copy_eq_self_of_eq (by simp [Loc.copy, fetchRegs])
  have hKmcX : KernelMaintainedCfg sX.regs := kmc_stable sF sX w hStepF hMid hKmcF
  exact ⟨execInv_start sX ⟨hStepX, hNonSecX⟩ ⟨hSyncX, hA64X⟩ hKmcX hITX, hStepX.user.aarch64, hFIX⟩

end
end IsaWitness.Chip.GB10
