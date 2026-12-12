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
import all IsaWitness.Std.Cycle.Proof.PilotAddImm
import all IsaWitness.Std.UserView.Cycle.Internal.CyclePrefix
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Entry.Internal.CycleEntryNoME
import IsaWitness.Std.Arch.Debug.Internal.Config
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.UserView.CycleExecuteFrames
open IsaWitness.Std.Kit.Core.ObservationFrame
open IsaWitness.Std.Cycle.Proof
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxHeartbeats 2200000
public section


open IsaWitness.Std.Regime IsaWitness.Std.Kit.Closure.WKeep

theorem sve_reached_pc {s sFetch sX : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (H : SveFetchHyp s c acc) (reach : ReachExec s sFetch sX drawn w) :
    sX.regs._PC = s.regs._PC ∧ sX.regs.__BranchTaken = false := by
  obtain ⟨sAddr,hreach,hfetch,hmid⟩ := reach
  obtain ⟨hReadyAddr,_,hPcAddr,_,_,_,_,_,_,_,hItAddr⟩ :=
    sve_s4_chain s c acc H H.hnoReset sAddr drawn hreach
  obtain ⟨_,_,hFetchRegs,hStepFetch,_⟩ :=
    sve_fetchInstr_ok_facts s c acc H H.hnoReset H.noResidual H.hnoIllegal H.syncCfg H.nonSecure
      sAddr drawn hreach _ sFetch hfetch
  have hSsAddr : Register.ShouldAdvanceSS.get sAddr.regs = true := by
    obtain ⟨req, s0, s1, s2, s3, hdraws, hpend, hreset, hpref, haddr⟩ := hreach
    have hs0 : s0 = s := cycleDraws_state hdraws
    subst hs0
    have hready := H.ready
    have hStep0 : StepReady s0 := userReadyCycle_to_stepReady hready H.hnoReset
    have hStep1 : StepReady s1 := takePending_false_stepReady hStep0 hpend
    have hs2 : s2 = s1 := by
      rw [resetCheck_notReset s1 hStep1.btt] at hreset
      exact (EStateM.Result.ok.inj hreset).2.symm
    subst hs2
    have hsPrefEq : s3 = W CyclePrefix.pipeRegister () s2 :=
      CyclePrefix.userPrefix_state hStep1.cycle.edesrZero hpref
    have hStepPref : StepReady s3 := by rw [hsPrefEq]; exact CyclePrefix.stepReady_Pipe s2 hStep1
    have hAddrRun := userFetchAddr_run s3 hStepPref.user.aarch64
    have hsAddr : sAddr = { s3 with regs := { s3.regs with ShouldAdvanceIT := false, ShouldAdvanceSS := true } } :=
      (EStateM.Result.ok.inj (haddr.symm.trans hAddrRun)).2
    rw [hsAddr]; rfl
  have hReadyFetch : UserReadyCycle sFetch := by
    have h32 : sFetch.regs.bank_BitVec_32 = sAddr.regs.bank_BitVec_32 := by rw [hFetchRegs]; rfl
    have h64 : sFetch.regs.bank_BitVec_64 = sAddr.regs.bank_BitVec_64 := by rw [hFetchRegs]; rfl
    have hInt : sFetch.regs.bank_Int = sAddr.regs.bank_Int := by rw [hFetchRegs]; rfl
    have hFi : sFetch.regs.FeatureImpl = sAddr.regs.FeatureImpl := by rw [hFetchRegs]; rfl
    have hTs : sFetch.regs.TSTATE = sAddr.regs.TSTATE := by rw [hFetchRegs]; rfl
    have hSpe : sFetch.regs.bank_Bool .SPESampleInFlight = sAddr.regs.bank_Bool .SPESampleInFlight := by
      rw [hFetchRegs]; simp [fetchRegs, Register.InGuardedPage, Register.__InstructionStep,
        Register.BTypeCompatible, Regs.ref_Bool, RegMap.set]
    have hKerFetch : KernelMaintainedCfg sFetch.regs := by
      refine ⟨?_, ?_, mair_congr hFi (by rw [h64]) (by rw [h64]) (by rw [h64]) hReadyAddr.cfg.software.mair,
        EL0E0pd1.congr64 hFi h64 (by rw [h32]) hReadyAddr.cfg.software.e0pd1⟩
      · intro a ha
        have hold := hReadyAddr.cfg.software.atoms a ha
        simp only [kernelMaintainedCfgAtoms, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simpa [Atom.holds, h32, h64, hSpe] using hold
      · rcases hReadyAddr.cfg.software.edscrNonDebug with h1 | h2
        · exact Or.inl (by simpa [Atom.holds, h32] using h1)
        · exact Or.inr (by simpa [Atom.holds, h32] using h2)
    exact {
      el0 := hStepFetch.user.el0
      aarch64 := hStepFetch.user.aarch64
      aa64el0 := hStepFetch.user.aa64el0
      noAArch32Above := hStepFetch.user.noAArch32Above
      implementationParameters := implParams_of_fields hFi hInt hReadyAddr.implementationParameters
      securityEncoding := hStepFetch.user.securityEncoding
      census := censusReady_of_fields hFi hInt (by rw [h64]) (by rw [h64]) (by rw [h64])
        (by rw [h64]) (by rw [h64]) (by rw [h64]) (by rw [h64]) (by rw [h64]) (by rw [h64])
        (by rw [h64]) (by rw [h64]) (by rw [h64]) (by rw [h64]) hReadyAddr.census
      seeClean := by change sFetch.regs.bank_Int .SEE < 0; rw [hInt]; exact hReadyAddr.seeClean
      noTx := by
        have hf : featureAt sFetch.regs .FEAT_TME = featureAt sAddr.regs .FEAT_TME := by simp [featureAt, hFi]
        rw [hf, hTs]; exact hReadyAddr.noTx
      cfg := {
        software := hKerFetch
        debugOff := hStepFetch.off
        catchQuiet := by unfold Exception.CatchQuiet; rw [h64]; exact hReadyAddr.cfg.catchQuiet
        cycleReady := hStepFetch.cycle
      }
    }
  have it : Register.ShouldAdvanceIT.get sFetch.regs = false := by rw [hFetchRegs]; exact hItAddr
  have ss : Register.ShouldAdvanceSS.get sFetch.regs = true := by rw [hFetchRegs]; exact hSsAddr
  obtain ⟨t,mid,_,_,pc,_,_,_,_,bt,_⟩ := userMid_chain sFetch w hStepFetch hReadyFetch it ss
  rw [hmid] at mid
  cases mid
  exact ⟨pc.trans (by rw [hFetchRegs]; exact hPcAddr),bt⟩

end
end IsaWitness.Chip.GB10
