/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import IsaWitness.Std.Cycle.Proof.S3SysRegPremises
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Defs
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysPorEl0
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysEL3TrapsDefs
import all IsaWitness.Std.Cycle.Proof.S3SysRegPremises
import all IsaWitness.Std.Cycle.Proof.S3ReachExecInv
import all IsaWitness.Std.Cycle.Proof.S3ReadyExec
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Outcome

/-!
# Decision 321 (DISPRES W10b): the open root `POR_EL0_SysRegWrite_ebaa371431c9b104`

`MSR POR_EL0, Xt` at EL0 traps on every path once `SCR_EL3.PIEn = 0` at the decode-start state
(`SysGen.okT_POR_EL0_pien`, B4). Pointwise (decision 321, recast after the vacuity finding): the root takes
`FEAT_S1PIE = false` and `FEAT_S1POE = false` at the decode-start state `sX` (the GB10 chip fact, carried in the
land run scope). The cycle prefix, fetch and setup keep `FeatureImpl` and `SCR_EL3`, so the features hold at the
cycle start, `S3HypBase.el3SysTrapRes0` (decision 172) gives `PIEn = 0` there, and it holds at `sX`. `EL3SysTrapsAt` comes from the gap context (decision 142).
New files only.
-/

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

/-- `SCR_EL3` at the pre-decode state is its cycle-start value. -/
theorem scr_reachExec {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypBase inv s c acc) {sF sX : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (hReach : ReachExec s sF sX drawn w) :
    sX.regs.bank_BitVec_64 .SCR_EL3 = s.regs.bank_BitVec_64 .SCR_EL3 := by
  obtain ⟨s4, hRF, hFetch, hMid⟩ := hReach
  have hP4 := reachFetch_b64 H hRF .SCR_EL3
  obtain ⟨_, _, hRegsF, hStepF, _⟩ :=
    fetchInstr_ok_facts inv s c acc H H.hnoReset H.noResidual H.hnoIllegal H.syncCfg H.nonSecure
      s4 drawn hRF (.__A64, w) sF hFetch
  have st := setupStable_b64 .SCR_EL3 (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [userMid_stable st sF .__A64 w hStepF hMid, hRegsF]
  exact (st.fetch _ _).trans hP4

/-- `FeatureImpl` is kept by the cycle prefix. -/
private theorem reachFetch_featureImpl {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} (H : S3HypBase inv s c acc) {s4 : State} {drawn : __InstrEnc × BitVec 32}
    (hRF : ReachFetch s s4 drawn) : s4.regs.FeatureImpl = s.regs.FeatureImpl := by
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
  have hsPrefEq : s3 = IsaWitness.Std.Kit.Closure.WKeep.W CyclePrefix.pipeRegister () s2 :=
    CyclePrefix.userPrefix_state hStep1.cycle.edesrZero hpref
  have hStepPref : StepReady s3 := by rw [hsPrefEq]; exact CyclePrefix.stepReady_Pipe s2 hStep1
  have hAddrRun := userFetchAddr_run s3 hStepPref.user.aarch64
  have hs4 : s4 = { s3 with regs := { s3.regs with ShouldAdvanceIT := false, ShouldAdvanceSS := true } } :=
    (EStateM.Result.ok.inj (haddr.symm.trans hAddrRun)).2
  subst hs4 hsPrefEq
  show s2.regs.FeatureImpl = s0.regs.FeatureImpl
  rw [hSame1.1]

/-- `FeatureImpl` at the pre-decode state is its cycle-start value. -/
theorem featureImpl_reachExec {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypBase inv s c acc) {sF sX : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (hReach : ReachExec s sF sX drawn w) : sX.regs.FeatureImpl = s.regs.FeatureImpl := by
  obtain ⟨s4, hRF, hFetch, hMid⟩ := hReach
  have hP4 := reachFetch_featureImpl H hRF
  obtain ⟨_, _, hRegsF, hStepF, _⟩ :=
    fetchInstr_ok_facts inv s c acc H H.hnoReset H.noResidual H.hnoIllegal H.syncCfg H.nonSecure
      s4 drawn hRF (.__A64, w) sF hFetch
  rw [userMid_stable setupStable_featureImpl sF .__A64 w hStepF hMid, hRegsF]
  exact (setupStable_featureImpl.fetch _ _).trans hP4

/-- **(decision 321, pointwise)** `SCR_EL3.PIEn = 0` at the decode-start state of a gap context whose state has
neither `FEAT_S1PIE` nor `FEAT_S1POE`. -/
theorem pien_of_gapCtx {W : Footprint} {sX : State} (hC : GapCtx W sX)
    (hPIE : featureAt sX.regs .FEAT_S1PIE = false) (hPOE : featureAt sX.regs .FEAT_S1POE = false) :
    _get_SCR_EL3_Type_PIEn (Register.SCR_EL3.get sX.regs) = 0#1 := by
  obtain ⟨inv, s, c, acc0, sF, drawn, w, H, hR⟩ := hC.reach
  have hFI := featureImpl_reachExec H.toS3HypBase hR
  have hf1 : featureAt s.regs .FEAT_S1PIE = false := by
    have e : featureAt s.regs .FEAT_S1PIE = featureAt sX.regs .FEAT_S1PIE := by unfold featureAt; rw [hFI]
    rw [e]; exact hPIE
  have hf2 : featureAt s.regs .FEAT_S1POE = false := by
    have e : featureAt s.regs .FEAT_S1POE = featureAt sX.regs .FEAT_S1POE := by unfold featureAt; rw [hFI]
    rw [e]; exact hPOE
  have h0 := H.el3SysTrapRes0.2 hf1 hf2
  have hX := scr_reachExec H.toS3HypBase hR
  simp only [Register.SCR_EL3, Regs.ref_BitVec_64] at h0 ⊢
  rw [hX]
  exact h0

/-- `EL3SysTrapsAt` from the gap context (decision 142). -/
private theorem el3SysTrapsAt_of_gapCtxPor {W : Footprint} {sX : State} (hC : GapCtx W sX) (hFp : WriteFpOK W)
    (ha64 : sX.regs.PSTATE.nRW = 0#1) : SysGen.EL3SysTrapsAt W sX := by
  unfold SysGen.EL3SysTrapsAt
  intro t e hI he
  cases e <;> simp only [SysGen.EL3SysTrap] at he
  obtain ⟨rfl, hec⟩ := he
  exact el3SysTrap_of_gapCtx hC hFp ha64 hI _ hec

end IsaWitness.Std.Cycle.Proof

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false

/-- **(decision 321, pointwise) The open root `POR_EL0_SysRegWrite_ebaa371431c9b104` is terminal-safe**
(`RootOK`), from the gap context and the GB10 feature facts at the decode-start state, in the binder shape of the
other open roots (`hC hFp hWd ha64`). -/
theorem okT.ArmFull.Functions.POR_EL0_SysRegWrite_ebaa371431c9b104
    {W : Footprint} {sX : State} (hC : GapCtx W sX) (hFp : WriteFpOK W) (hWd : W.Pairwise Exception.Disj)
    (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (hPIE : featureAt sX.regs .FEAT_S1PIE = false) (hPOE : featureAt sX.regs .FEAT_S1POE = false) :
    RootOK W sX _root_.ArmFull.Functions.POR_EL0_SysRegWrite_ebaa371431c9b104 := by
  intro el op0 op1 crn op2 crm t ht
  exact okT_POR_EL0_pien W sX (pien_of_gapCtx hC hPIE hPOE) hFp ha64 hWd (el3SysTrapsAt_of_gapCtxPor hC hFp ha64)
    el op0 op1 crn op2 crm t ht

end IsaWitness.Std.Cycle.Proof.SysGen
