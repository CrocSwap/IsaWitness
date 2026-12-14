/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.S3
public import IsaWitness.Cycle.Export.S3StageB
public import IsaWitness.Cycle.Export.S3V2Surge
public import IsaWitness.Cycle.Export.S3AtomicArgs
public import IsaWitness.Cycle.Export.S3CallDispatch
public import IsaWitness.Cycle.Export.S3SeeRetryInv
public import IsaWitness.Cycle.Export.S3OtherCalls
public import IsaWitness.Cycle.Export.S3SysCalls
public import IsaWitness.Cycle.Export.S3UserSysCallsT
public import IsaWitness.Cycle.Export.S3Fetch
public import IsaWitness.Cycle.Export.S3Interrupt
public import IsaWitness.Forms.Export.Inventory
public import IsaWitness.Forms.Export.SeeClean
public import IsaWitness.ModelIface.Core.Export.ModelFacts
public import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
public import IsaWitness.ModelIface.Arch.Export.ArchFacts
public import IsaWitness.ModelIface.Arch.Export.EntryIesbObserved
public import IsaWitness.ModelIface.Arch.Export.NoUserFrames
public import IsaWitness.ModelIface.Arch.Export.Pmu
public import IsaWitness.ModelIface.Arch.Export.ReceiptTransport
public import IsaWitness.ModelIface.Arch.Export.S3El3Traps
public import IsaWitness.ModelIface.Arch.Export.S3Esb
public import IsaWitness.ModelIface.Arch.Export.S3Fetch
public import IsaWitness.ModelIface.Arch.Export.S3Interrupt
public import IsaWitness.ModelIface.Arch.Export.S3ReachCfg
public import IsaWitness.ModelIface.Arch.Export.S3ReachEsb
public import IsaWitness.ModelIface.Arch.Export.S3Straddle
public import IsaWitness.ModelIface.Arch.Export.S4
public import IsaWitness.ModelIface.Arch.Export.S6
public import IsaWitness.ModelIface.Step.Export.C2
public import IsaWitness.ModelIface.Step.Export.S3DataAbort
public import IsaWitness.ModelIface.Step.Export.S3DcVa
public import IsaWitness.ModelIface.Step.Export.S3MemHelpers
public import IsaWitness.ModelIface.Step.Export.S3MemSet
public import IsaWitness.ModelIface.Step.Export.S3PStateWrite
public import IsaWitness.ModelIface.Step.Export.S3ReachEsb
public import IsaWitness.ModelIface.Step.Export.S3Straddle
public import IsaWitness.ModelIface.Step.Export.S3SyncEnd
public import IsaWitness.ModelIface.Step.Export.S3Undef
public import IsaWitness.ModelIface.Step.Export.S3WriteP
public import IsaWitness.ModelIface.Step.Export.S3Zva
public import IsaWitness.ModelIface.Step.Export.SeeFramesDebugOff
public import IsaWitness.ModelIface.Step.Export.CallNoSee

/-!
# Release.S3V2Wiring (D1005): `S3V2Top.Leaves` and `S3V2Top.Facts` assembly from landed exports

Assembles `S3V2Top.Leaves` (19/22 closed + 1 narrowed to `CallSubDispatchers`) and
`S3V2Top.Facts I.inventory` (11/25 closed + `seeRetryInv_of_link` down to D812 `ModelCallsNoSee`
+ `esbRunR_callArgs` down to `EsbFormOk` + 3 narrowed to `*SubDispatchers`), exposing
`S3V2LeavesRemaining` and `S3V2FactsRemaining` for `Release.Signed.card_of_exports`.
-/

@[expose] public section

namespace IsaWitness.Release
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Cycle.Proof.S3V2
set_option autoImplicit false

/-- Remaining open `S3V2Top.Leaves` obligations (2 raw fields + `CallSubDispatchers`;
19/22 fields already closed on `rewrite`). -/
class S3V2LeavesRemaining : Prop where
  callSub : S3V2CallDispatch.CallSubDispatchers
  prog_runOK_execInvTS_sets : S3V2F.prog_runOK_execInvTS_sets
  timedWait_runOK2_el3 : S3V2F.timedWait_runOK2_el3

/-- Assembles `S3V2Top.Leaves` from landed exports + `S3V2LeavesRemaining`. -/
theorem s3V2Leaves_of_remaining
    [IsaWitness.ModelIface.Step.StepFacts]
    [h : S3V2LeavesRemaining] :
    IsaWitness.Cycle.Proof.S3V2Top.Leaves := by
  haveI := IsaWitness.Export.S6.spePostFacts
  haveI := IsaWitness.ModelIface.Step.Export.S3DcVa.facts
  exact {
    dcByVa_sysLeafOK := IsaWitness.Export.S3StageB.dcByVa_sysLeafOK
      IsaWitness.Export.S6.s6_exceptionEntry
    call_runOK2_of_gaps_writeV2 :=
      IsaWitness.Export.S3CallDispatch.call_runOK2_of_gaps_writeV2 h.callSub
    prog_runOK_execInvTS_sets := h.prog_runOK_execInvTS_sets
    el3Traps_of_gapFp := IsaWitness.Export.S3StageB.el3Traps_of_gapFp
    hintEsbCall_runOK2 := IsaWitness.Export.S3StageB.hintEsbCall_runOK2
    esbFacts_of_runR := IsaWitness.Export.S3StageB.esbFacts_of_runR
    execInvW_featureAt_eq := IsaWitness.Export.S3.execInvW_featureAt_eq
    timedWait_runOK2_el3 := h.timedWait_runOK2_el3
    sys_writePState_runOK2 := IsaWitness.Export.S3StageB.sys_writePState_runOK2
    debugCalls_gap := IsaWitness.Export.S3StageB.debugCalls_gap
    memExclusiveArgs_gap := IsaWitness.Export.S3V2Surge.memExclusiveArgs_gap
    writePQ_of := IsaWitness.Export.S3V2Surge.writePQ_of
    memReadPremise_of_readQ_any := IsaWitness.Export.S3V2Surge.memReadPremise_of_readQ_any
    memReadPPremise_of_readPQ_any := IsaWitness.Export.S3V2Surge.memReadPPremise_of_readPQ_any
    memWritePPremise_of_writePQ_any := IsaWitness.Export.S3V2Surge.memWritePPremise_of_writePQ_any
    memWrite_runOK2_of_writeV2 := IsaWitness.Export.S3V2Surge.memWrite_runOK2_of_writeV2
    userSysOtherCalls_gap := IsaWitness.Export.S3StageB.userSysOtherCalls_gap
    earlyEndDone_of_execW := IsaWitness.Export.S3V2Surge.earlyEndDone_of_execW
    topLevel_eq := IsaWitness.Export.S3V2Surge.topLevel_eq
    retire_of_ready := IsaWitness.Export.S3V2Surge.retire_of_ready
    retryRun := IsaWitness.Export.S3V2Surge.retryRun
    undefined_entryV2 := IsaWitness.Export.S3V2Surge.undefined_entryV2
  }

/-- Remaining open `S3V2Top.Facts canon` obligations (9 raw fields + `esbFormOk` + `dcTranslate` +
`ModelCallsNoSee` D812 + 3 sub-dispatcher bundles; 11/25 fields closed on `rewrite`). -/
class S3V2FactsRemaining (canon : InventoryWitnesses) : Prop where
  census_enc_v2 : S3PartTakenCensusV2.S3V2F.census_enc_v2 canon
  dcLeavesResV2_proved : S3V2F.dcLeavesResV2_proved canon
  esbFormOk : EsbRunR.EsbFormOk canon
  reachExec_execInv : S3V2F.reachExec_execInv canon
  s3_partReadyExec : S3V2F.s3_partReadyExec canon
  otherCallsSub : OtherCalls.OtherCallsSubDispatchers canon
  sysRegDispatchClosedPt357_proved : S3V2F.sysRegDispatchClosedPt357_proved canon
  memPremises_reachExec : S3V2F.memPremises_reachExec canon
  dcTranslate : IsaWitness.ModelIface.Arch.ArchFacts.Translate.DcTranslate.Open
  modelCallsNoSee : IsaWitness.Export.CallNoSee.ModelCallsNoSee
  sysCallsSub : SysCalls.SysCallsSubDispatchers canon
  userSysCallsTSub : UserSysCallsT.UserSysCallsTSubDispatchers
  s3_partMid : S3V2F.s3_partMid canon
  s3_partPrefix : S3V2F.s3_partPrefix canon
  s3_partSeeRetryV2_proved : SeeRetryV2F.S3V2F.s3_partSeeRetryV2_proved canon

private theorem formsNoSee_to_cycle {p : Prog}
    (h : IsaWitness.Forms.Export.SeeClean.ProgNoSee p) :
    SeeRetryInv.Prog.NoSee p := by
  induction h with
  | done => exact .done
  | setRegs _ ih => exact .setRegs ih
  | bump _ ih => exact .bump ih
  | skip _ ih => exact .skip ih
  | peek _ ih => exact .peek ih
  | choose _ ih => exact .choose ih
  | test _ _ iht ihe => exact .test iht ihe
  | call hq _ ih => exact .call hq ih
  | raise he => exact .raise he

private theorem formsSeeClean_to_cycle {p : Prog}
    (h : IsaWitness.Forms.Export.SeeClean.ProgSeeClean p) :
    SeeRetryInv.Prog.SeeClean p := by
  induction h with
  | done => exact .done
  | setRegsSee hfr _ ih => exact .setRegsSee hfr ih
  | setRegs hk => exact .setRegs (formsNoSee_to_cycle hk)
  | bump _ ih => exact .bump ih
  | skip _ ih => exact .skip ih
  | peek _ ih => exact .peek ih
  | choose _ ih => exact .choose ih
  | test _ _ iht ihe => exact .test iht ihe
  | call hq hk => exact .call hq fun v => formsNoSee_to_cycle (hk v)
  | raise => exact .raise

/-- Unconditional `CanonSeeClean I.inventory` for all 785/785 forms when
`I.data = Forms.Table.SeeCleanData.fullData` (definitionally `Forms.Export.Inventory.fullData`). -/
theorem canonSeeClean_of_fullData {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    (I : IsaWitness.Forms.Api.Instance Q V)
    (hdata : I.data = IsaWitness.Forms.Table.SeeCleanData.fullData) :
    SeeRetryInv.CanonSeeClean I.inventory := by
  refine ⟨fun f W hW real _ _ c0 hc0 x => ?_⟩
  unfold IsaWitness.Forms.Api.Instance.inventory at hW
  split at hW
  · rename_i d hd
    cases hW
    have hdf : IsaWitness.Forms.Table.SeeCleanData.fullData f = some d := by
      rw [← hdata]; exact hd
    by_cases hmem : f ∈ IsaWitness.Forms.Export.SeeClean.seeRaiserForms18
    · exact formsSeeClean_to_cycle
        (IsaWitness.Forms.Export.SeeClean.fullData_raisers_seeClean f d hmem hdf c0 hc0 real x)
    · have hv := I.valid f d hd
      have hR : (c0.prog real x).Raises IsaWitness.Cycle.Proof.CensusSee.seeFreeKinds :=
        IsaWitness.Cycle.Proof.CensusMono.raises_mono
          (IsaWitness.Forms.Export.SeeClean.nonRaiser_raiseKinds_seeFree f d hdf hmem)
          (hv.raiseKinds_ok c0 hc0 real x)
      have hC : (c0.prog real x).Calls d.calls := hv.calls_ok c0 hc0 real x
      exact SeeRetryInv.Prog.SeeClean.of_noSee
        (SeeRetryInv.Prog.NoSee.of_raises_calls SeeRetryInv.see_not_mem_seeFreeKinds
          (IsaWitness.Forms.Export.SeeClean.all_noQuery f d hdf) hR hC)
  · cases hW

/-- Assembles `S3V2Top.Facts I.inventory` from landed exports + `S3V2FactsRemaining`. -/
theorem s3V2Facts_of_remaining {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    (I : IsaWitness.Forms.Api.Instance Q V)
    (hdata : I.data = IsaWitness.Forms.Table.SeeCleanData.fullData)
    [IsaWitness.ModelIface.Step.StepFacts]
    [h : S3V2FactsRemaining I.inventory] :
    IsaWitness.Cycle.Proof.S3V2Top.Facts I.inventory := {
  zva_sysLeafOK := by
    haveI := IsaWitness.Export.S6.spePostFacts
    haveI := IsaWitness.ModelIface.Step.Export.S3DcVa.facts
    haveI := IsaWitness.ModelIface.Step.Export.S3Zva.facts
    exact fun {W sX} => IsaWitness.Export.S3StageB.zva_sysLeafOK
      IsaWitness.Export.S6.s6_exceptionEntry h.reachExec_execInv
  census_enc_v2 := h.census_enc_v2
  dcLeavesResV2_proved := h.dcLeavesResV2_proved
  drawsSafe_s3_free := IsaWitness.Export.S3.drawsSafe_of_instance I
  framesOk_s3_free := IsaWitness.Export.S3.framesOk_of_instance I
  failDsbTransaction_gap := IsaWitness.Export.S3StageB.failDsbTransaction_gap
  esbRunR_callArgs := IsaWitness.Export.S3StageB.esbRunR_callArgs
    IsaWitness.Export.S4.s4_fetchInstr h.esbFormOk
  cfgScope_sX := IsaWitness.Export.S3StageB.cfgScope_sX
  cfgScope_of_gap := IsaWitness.Export.S3StageB.cfgScope_of_gap
  reachExec_execInv := h.reachExec_execInv
  s3_partReadyExec := h.s3_partReadyExec
  memAtomicArgs_of_gapCtx :=
    haveI := h.dcTranslate
    IsaWitness.Export.S3AtomicArgs.memAtomicArgs_of_gapCtx
      h.memPremises_reachExec h.reachExec_execInv
  otherCalls_gap := IsaWitness.Export.S3OtherCalls.otherCalls_gap I.inventory h.otherCallsSub
  sysRegDispatchClosedPt357_proved := h.sysRegDispatchClosedPt357_proved
  sysRegCallsT357_of_closedPt := IsaWitness.Export.S3StageB.sysRegCallsT357_of_closedPt
  memPremises_reachExec := h.memPremises_reachExec
  seeRetryInv_of_link :=
    IsaWitness.Export.S3SeeRetryInv.seeRetryInv_of_link I.inventory
      IsaWitness.Export.C2.cfgAtControlLocal
      ⟨IsaWitness.Export.SeeFramesDebugOff.see_frames_keeps_debugOff⟩
      ⟨IsaWitness.Export.CallNoSee.primNoSee_call h.modelCallsNoSee⟩
      (canonSeeClean_of_fullData I hdata)
  sysCalls_gap := IsaWitness.Export.S3SysCalls.sysCalls_gap I.inventory h.sysCallsSub
  sysCallsT_of_writePState := IsaWitness.Export.S3StageB.sysCallsT_of_writePState
  userSysCallsT_gap :=
    IsaWitness.Export.S3UserSysCallsT.userSysCallsT_gap I.inventory
      IsaWitness.Export.S3StageB.hintEsbCall_runOK2 h.userSysCallsTSub
  s3_partInterrupt := by
    haveI := IsaWitness.Export.S6.spePostFacts
    exact IsaWitness.Export.S3Interrupt.s3_partInterrupt
  s3_partMid := h.s3_partMid
  s3_partPrefix := h.s3_partPrefix
  s3_partFetch := by
    haveI := IsaWitness.Export.S6.spePostFacts
    exact IsaWitness.Export.S3Fetch.s3_partFetch
  s3_partSeeRetryV2_proved := h.s3_partSeeRetryV2_proved
}

end IsaWitness.Release
