/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.S3
public import IsaWitness.Cycle.Export.S3StageB
public import IsaWitness.Cycle.Export.S3V2Surge
public import IsaWitness.Cycle.Export.S3AtomicArgs
public import IsaWitness.Cycle.Export.S3Dc
public import IsaWitness.Cycle.Export.S3CallDispatch
public import IsaWitness.Cycle.Export.S3CallSub
public import IsaWitness.Cycle.Export.S3SeeRetryInv
public import IsaWitness.Cycle.Export.S3SeeRetry
public import IsaWitness.Cycle.Export.S3OtherCalls
public import IsaWitness.Cycle.Export.S3SysCalls
public import IsaWitness.Cycle.Export.S3UserSysCallsT
public import IsaWitness.Cycle.Export.S3UserSysCallsTSub
public import IsaWitness.Cycle.Export.S3Fetch
public import IsaWitness.Cycle.Export.S3Interrupt
public import IsaWitness.Forms.Export.Inventory
public import IsaWitness.Forms.Export.SeeClean
public import IsaWitness.Forms.Export.SeeRetryShapes
public import IsaWitness.Forms.Export.EsbFormOk
public import IsaWitness.Forms.Export.CensusFull
public import IsaWitness.ModelIface.Core.Export.ModelFacts
public import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
public import IsaWitness.ModelIface.Arch.Export.ArchFacts
public import IsaWitness.ModelIface.Arch.Export.C3
public import IsaWitness.ModelIface.Arch.Export.DcTranslate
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
public import IsaWitness.ModelIface.Arch.Export.S3TakeExcSveSme
public import IsaWitness.ModelIface.Arch.Export.S4
public import IsaWitness.ModelIface.Arch.Export.S6
public import IsaWitness.ModelIface.Arch.Export.SpePre
public import IsaWitness.ModelIface.Step.Export.C2
public import IsaWitness.ModelIface.Step.Export.S3DataAbort
public import IsaWitness.ModelIface.Step.Export.S3DcVa
public import IsaWitness.ModelIface.Step.Export.S3DcKit
public import IsaWitness.ModelIface.Step.Export.S3ExecChain
public import IsaWitness.ModelIface.Step.Export.S3ExecSet
public import IsaWitness.ModelIface.Step.Export.S3MemHelpers
public import IsaWitness.ModelIface.Step.Export.S3MemSet
public import IsaWitness.ModelIface.Step.Export.S3PStateWrite
public import IsaWitness.ModelIface.Step.Export.S3Prefix
public import IsaWitness.ModelIface.Step.Export.S3ReachEsb
public import IsaWitness.ModelIface.Step.Export.S3Straddle
public import IsaWitness.ModelIface.Step.Export.S3SyncEnd
public import IsaWitness.ModelIface.Step.Export.S3Undef
public import IsaWitness.ModelIface.Step.Export.S3WriteP
public import IsaWitness.ModelIface.Step.Export.S3Zva
public import IsaWitness.ModelIface.Step.Export.SeeFramesDebugOff
public import IsaWitness.ModelIface.Step.Export.CallNoSee
public import IsaWitness.ModelIface.Step.Export.ModelCallsNoSee
public import IsaWitness.ModelIface.Step.Export.S3TimedWait
public import IsaWitness.ModelIface.Step.Export.S3CallSub
public import IsaWitness.ModelIface.Step.Export.S3UserSysCallsTSub
public import IsaWitness.ModelIface.Decode.Export.SimdFallthrough
public import IsaWitness.ModelIface.Step.Export.SeeRetryDecode
public import IsaWitness.ModelIface.Arch.Export.S3ProfileOff
public import IsaWitness.ModelIface.Arch.Export.S3PacWpDet
public import IsaWitness.ModelIface.Step.Export.S3SysCallsSub
public import IsaWitness.ModelIface.Step.Export.S3Profile
public import IsaWitness.ModelIface.Step.Export.S3Pac
public import IsaWitness.Cycle.Export.S3SysCallsSub
public import IsaWitness.Cycle.Export.S3OtherCallsSub
public import IsaWitness.ModelIface.Step.Export.S3SysRegW03A
public import IsaWitness.ModelIface.Step.Export.S3SysRegW03B
public import IsaWitness.ModelIface.Step.Export.S3SysRegDispatch
public import IsaWitness.Cycle.Export.S3SysRegDispatch

/-!
# Release.S3V2Wiring (D1005/D1009): `S3V2Top.Leaves` and `S3V2Top.Facts` assembly

Assembles `S3V2Top.Leaves` (22/22 CLOSED!) and `S3V2Top.Facts I.inventory`
(25/25 CLOSED!), keeping `S3V2FactsRemaining` empty for `Release.Signed.card_of_exports`.
-/

@[expose] public section

namespace IsaWitness.Release
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Cycle.Proof.S3V2
set_option autoImplicit false

private theorem walkFrom_reads_aligned8
    [hAS : IsaWitness.ModelIface.Arch.S3Straddle.Facts]
    (c : Translate.Cfg) (m : Translate.PhysMem) (va : BitVec 64) :
    ∀ fuel level base perms, base % 8 = 0 →
      ∀ d ∈ (c.walkFrom m va fuel level base perms).1, d % 8 = 0 := by
  intro fuel
  induction fuel with
  | zero => intro level base perms _ d hd; simp [Translate.Cfg.walkFrom] at hd
  | succ f ih =>
    intro level base perms hbase d hd
    unfold Translate.Cfg.walkFrom at hd
    dsimp only at hd
    split at hd
    · simp at hd
    · simp only [List.mem_cons] at hd
      rcases hd with rfl | hd
      · exact hAS.descAddr_aligned c level base va hbase
      · split at hd
        · simp at hd
        · split at hd
          · exact ih _ _ _ (hAS.nextTable_aligned c _) d hd
          · split at hd
            · repeat' (split at hd <;> try simp at hd)
              all_goals simp at hd
            · simp at hd

private theorem translate_reads_aligned8
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [hAS : IsaWitness.ModelIface.Arch.S3Straddle.Facts]
    [hPW : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    (c : Translate.Cfg) (m : Translate.PhysMem) (acc : Translate.Access) (va : BitVec 64) :
    ∀ d ∈ (Translate.translate c m acc va).reads, d % 8 = 0 := by
  by_cases hc : (c.epd || c.vaOutOfRange acc va || c.e0pd) = true
  · unfold Translate.translate; simp [hc]
  · rw [hPW.translate_reads c m acc va hc]
    exact walkFrom_reads_aligned8 c m va 4 _ _ _ (hAS.tableBase0_aligned c)

/-- Assembles `S3V2Top.Leaves` unconditionally from landed exports (22/22 closed, D1029). -/
theorem s3V2Leaves_of_remaining
    [IsaWitness.ModelIface.Step.StepFacts] :
    IsaWitness.Cycle.Proof.S3V2Top.Leaves := by
  haveI := IsaWitness.Export.S6.spePostFacts
  haveI := IsaWitness.ModelIface.Step.Export.S3DcVa.facts
  exact {
    dcByVa_sysLeafOK := IsaWitness.Export.S3StageB.dcByVa_sysLeafOK
      IsaWitness.Export.S6.s6_exceptionEntry
    call_runOK2_of_gaps_writeV2 :=
      IsaWitness.Export.S3CallDispatch.call_runOK2_of_gaps_writeV2
        IsaWitness.Cycle.Export.S3CallSub.callSub
    prog_runOK_execInvTS_sets :=
      IsaWitness.Export.S3.prog_runOK_execInvTS_sets IsaWitness.Export.C2.cfgAtControlLocal
    el3Traps_of_gapFp := IsaWitness.Export.S3StageB.el3Traps_of_gapFp
    hintEsbCall_runOK2 := IsaWitness.Export.S3StageB.hintEsbCall_runOK2
    esbFacts_of_runR := IsaWitness.Export.S3StageB.esbFacts_of_runR
    execInvW_featureAt_eq := IsaWitness.Export.S3.execInvW_featureAt_eq
    timedWait_runOK2_el3 := IsaWitness.Export.S3StageB.timedWait_runOK2_el3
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

/-- Remaining open `S3V2Top.Facts canon` obligations (3 raw fields + `dcTranslate` +
3 sub-dispatcher bundles; 19/25 fields closed on `rewrite`). -/
class S3V2FactsRemaining (canon : InventoryWitnesses) : Prop where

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

private theorem nonRaiserNoSee_of_fullData {Q : ∀ {α : Type}, State → Call α → Prop}
    {V : Prog → Prop}
    (I : IsaWitness.Forms.Api.Instance Q V)
    (hdata : I.data = IsaWitness.Forms.Table.SeeCleanData.fullData)
    (hP : SeeRetryInv.PrimNoSee) :
    SeeRetry.NonRaiserNoSee I.inventory := by
  refine ⟨fun real _ _ g W hW hg sX cs hcs x e s1 hDS hrun => ?_⟩
  unfold IsaWitness.Forms.Api.Instance.inventory at hW
  split at hW
  · rename_i d hd
    cases hW
    have hdf : IsaWitness.Forms.Table.SeeCleanData.fullData g = some d := by
      rw [← hdata]; exact hd
    by_cases h18 : g ∈ IsaWitness.Forms.Export.SeeClean.seeRaiserForms18
    · exact SeeRetryInv.Prog.NoSee.run hP
        (formsNoSee_to_cycle
          (IsaWitness.Forms.Export.SeeRetryShapes.fullData_sisd4_noSee g d h18 hg hdf cs hcs real
            x))
        hDS hrun
    · have hv := I.valid g d hd
      have hR : (cs.prog real x).Raises IsaWitness.Cycle.Proof.CensusSee.seeFreeKinds :=
        IsaWitness.Cycle.Proof.CensusMono.raises_mono
          (IsaWitness.Forms.Export.SeeClean.nonRaiser_raiseKinds_seeFree g d hdf h18)
          (hv.raiseKinds_ok cs hcs real x)
      have hC : (cs.prog real x).Calls d.calls := hv.calls_ok cs hcs real x
      exact SeeRetryInv.Prog.NoSee.run hP
        (SeeRetryInv.Prog.NoSee.of_raises_calls SeeRetryInv.see_not_mem_seeFreeKinds
          (IsaWitness.Forms.Export.SeeClean.all_noQuery g d hdf) hR hC)
        hDS hrun
  · cases hW

private theorem raiserShapes_of_fullData {Q : ∀ {α : Type}, State → Call α → Prop}
    {V : Prog → Prop}
    (I : IsaWitness.Forms.Api.Instance Q V)
    (hdata : I.data = IsaWitness.Forms.Table.SeeCleanData.fullData) :
    SeeRetryRaisers.RaiserShapes I.inventory := by
  refine ⟨fun f W hmem hW real _ _ c0 hc0 x => ?_⟩
  unfold IsaWitness.Forms.Api.Instance.inventory at hW
  split at hW
  · rename_i d hd
    cases hW
    have hdf : IsaWitness.Forms.Table.SeeCleanData.fullData f = some d := by
      rw [← hdata]; exact hd
    rcases IsaWitness.Forms.Export.SeeRetryShapes.fullData_raisers_seeShape f d hmem hdf c0 hc0
        real x with hno | ⟨ks, e, hp, hw⟩
    · exact Or.inl (formsNoSee_to_cycle hno)
    · exact Or.inr ⟨ks, e, hp, hw⟩
  · cases hW

private theorem callArgs_notEsb_to_cycle {p : Prog} {G : ArmFull.Regs → Prop}
    (h : p.CallArgs IsaWitness.Forms.Export.EsbFormOk.NotEsbCallF G) :
    p.CallArgs NotEsbCall G := by
  induction p generalizing G with
  | done => exact h
  | setRegs _ _ _ ih => exact ih h
  | bump _ _ ih => exact ih h
  | skip _ _ ih => exact ih h
  | peek _ _ ih => exact fun v => ih v (h v)
  | choose _ _ _ ih => exact fun v => ih v (h v)
  | test _ _ _ iht ihe => exact ⟨iht h.1, ihe h.2⟩
  | call c _ ih =>
    refine ⟨fun s hg => ?_, fun v => ih v (h.2 v)⟩
    have hq := h.1 s hg
    cases hc : c s with
    | userSys op =>
      cases op with
      | hint hOp =>
        cases hOp <;> try exact trivial
        rw [hc] at hq; exact hq
      | _ => exact trivial
    | _ => exact trivial
  | raise _ => exact h

private def esbConcreteFp : Footprint :=
  let cw := (IsaWitness.Forms.Impl.UserView.userLocs ++ [Loc.bInt .SEE]).filter
    (fun l => decide (l ∈ censusLocs))
  let calls := callWrites [.branchTargetException, .userSys]
  let nc := cw.filter (fun l => decide (l ∉ calls))
  execWritesFp (nc ++ calls)

private theorem esbConcreteFp_avoid : EsbAvoid esbConcreteFp := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact fun l hl => (List.all_eq_true.1 (by decide +kernel :
      esbConcreteFp.all (fun l => UserView.LocAlg.overlap (.pstate .A) l == false) = true) l hl |>
      beq_iff_eq.1)
  · exact fun l hl => (List.all_eq_true.1 (by decide +kernel :
      esbConcreteFp.all (fun l => UserView.LocAlg.overlap (.field .FeatureImpl) l == false) = true)
      l hl |> beq_iff_eq.1)
  · exact fun l hl => (List.all_eq_true.1 (by decide +kernel :
      esbConcreteFp.all (fun l => UserView.LocAlg.overlap (.bBitVec_64 .SCR_EL3) l == false) = true)
      l hl |> beq_iff_eq.1)
  · exact fun l hl => (List.all_eq_true.1 (by decide +kernel :
      esbConcreteFp.all (fun l => UserView.LocAlg.overlap (.bBitVec_64 .HCR_EL2) l == false) = true)
      l hl |> beq_iff_eq.1)
  · exact fun l hl => (List.all_eq_true.1 (by decide +kernel :
      esbConcreteFp.all (fun l => UserView.LocAlg.overlap (.bBitVec_32 ._EDSCR) l == false) = true)
      l hl |> beq_iff_eq.1)

/-- Unconditional `EsbRunR.EsbFormOk I.inventory` for all 785/785 forms when
`I.data = Forms.Table.SeeCleanData.fullData`. -/
theorem esbFormOk_of_fullData {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    (I : IsaWitness.Forms.Api.Instance Q V)
    (hdata : I.data = IsaWitness.Forms.Table.SeeCleanData.fullData) :
    EsbRunR.EsbFormOk I.inventory := by
  intro f wf hW real _ cs hcs fields
  unfold IsaWitness.Forms.Api.Instance.inventory at hW
  split at hW
  · rename_i d hd
    cases hW
    have hdf : IsaWitness.Forms.Table.SeeCleanData.fullData f = some d := by
      rw [← hdata]; exact hd
    by_cases hU : f ∈ IsaWitness.Forms.Export.EsbFormOk.userSysForms
    · by_cases hEsb : f = .esb_aarch64_instrs_system_hints
      · subst hEsb
        right
        have henc := IsaWitness.Forms.Export.EsbFormOk.esb_encode_eq d hdf fields
        have ⟨hw, hc⟩ := IsaWitness.Forms.Export.EsbFormOk.esb_writes_calls d hdf
        refine ⟨?_, ?_⟩
        · change EsbWord (d.encode fields) = true
          rw [henc]; decide
        · change EsbAvoid (execWritesFp (censusWritesNC (I.valid _ d hd).toWitness ++
            callWrites (I.valid _ d hd).toWitness.effects.calls))
          have hfp : execWritesFp (censusWritesNC (I.valid _ d hd).toWitness ++
              callWrites (I.valid _ d hd).toWitness.effects.calls) = esbConcreteFp := by
            unfold censusWritesNC censusWrites esbConcreteFp
            change execWritesFp ((d.writes.filter (fun l => decide (l ∈ censusLocs))).filter
              (fun l => decide (l ∉ callWrites d.calls)) ++ callWrites d.calls) = _
            rw [hw, hc]
          rw [hfp]
          exact esbConcreteFp_avoid
      · left
        exact callArgs_notEsb_to_cycle
          (IsaWitness.Forms.Export.EsbFormOk.userSys_nonEsb_notEsbCall f d hdf hU hEsb
            cs hcs real fields)
    · left
      have hNoU := IsaWitness.Forms.Export.EsbFormOk.nonUserSys_noUserSys f d hdf hU
      exact callArgs_notEsb_to_cycle
        (IsaWitness.Forms.Export.EsbFormOk.callArgs_notEsb_of_noUserSys hNoU
          ((I.valid f d hd).calls_ok cs hcs real fields))
  · cases hW

/-- Assembles `S3V2Top.Facts I.inventory` from landed exports + `S3V2FactsRemaining`. -/
theorem s3V2Facts_of_remaining
    (I : IsaWitness.Forms.Api.Instance @CensusEncQV2
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm))
    (hdata : I.data = IsaWitness.Forms.Table.SeeCleanData.fullData)
    [IsaWitness.ModelIface.Step.StepFacts]
    [h : S3V2FactsRemaining I.inventory] :
    IsaWitness.Cycle.Proof.S3V2Top.Facts I.inventory := by
  haveI : IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.SpePre.Facts := by
    let hO : IsaWitness.ModelIface.Arch.ArchFacts.Open.Debug.Internal.Off.SpePre.Facts :=
      inferInstance
    exact ⟨hO.spePre_quiet⟩
  haveI := IsaWitness.Export.S6.spePostFacts
  haveI := IsaWitness.ModelIface.Step.Export.S3DcVa.facts
  haveI := IsaWitness.ModelIface.Step.Export.S3Zva.facts
  haveI := IsaWitness.ModelIface.Step.Export.S3SysCallsSub.facts
  haveI := IsaWitness.ModelIface.Step.Export.S3UserSysCallsTSub.facts
  let hSA : ∀ c mem acc va, (Translate.translate c mem acc va).residuals = [] →
      (Translate.translate c mem acc va).alts.length = 1 :=
    IsaWitness.ModelIface.Arch.S3Fetch.Facts.singleAlt
  let hReachInv : S3V2F.reachExec_execInv I.inventory :=
    IsaWitness.Export.S3.reachExec_execInv I.inventory
      IsaWitness.Export.C2.cfgAtControlLocal hSA
      IsaWitness.Export.C3.walkUpdateIsFlags
      IsaWitness.Export.C3.cfgAtSharedWalkControls
      translate_reads_aligned8
      IsaWitness.Export.S4.s4_fetchInstr
  let hMemPrem : S3V2F.memPremises_reachExec I.inventory :=
    IsaWitness.Export.S3.memPremises_reachExec I.inventory
      IsaWitness.Export.C2.cfgAtControlLocal hSA
      IsaWitness.Export.S4.s4_fetchInstr
  let hReady : S3V2F.s3_partReadyExec I.inventory :=
    IsaWitness.Export.S3.s3_partReadyExec I.inventory
      IsaWitness.Export.C2.cfgAtControlLocal hSA
      IsaWitness.Export.S4.s4_fetchInstr
  let hDSFree : S3PartTakenCensusV2.S3V2F.drawsSafe_s3_free I.inventory :=
    IsaWitness.Export.S3.drawsSafe_of_instance I
  let hPrimNoSee : SeeRetryInv.PrimNoSee :=
    ⟨IsaWitness.Export.CallNoSee.primNoSee_call
      IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩
  haveI : SeeRetry.NonRaiserNoSee I.inventory :=
    nonRaiserNoSee_of_fullData I hdata hPrimNoSee
  haveI : SeeRetry.FetchRetryTarget I.inventory :=
    IsaWitness.Export.S3SeeRetry.fetchRetryTarget I.inventory
      IsaWitness.Export.C2.cfgAtControlLocal hSA
      IsaWitness.Export.S4.s4_fetchInstr
  have _ := h
  have hDSCanon : ∀ (real : Type) [IsaWitness.ModelIface.Model.SailReal real]
      [IsaWitness.ModelIface.Model.SailReal.Laws real]
      (f : Form) (W : FormWitness f), I.inventory f = some W →
      ∀ (c : Case W.spec.Fields), c ∈ W.spec.cases → ∀ x, (c.prog real x).DrawsSafe := by
    intro real _ _ f W hW c hc x
    unfold IsaWitness.Forms.Api.Instance.inventory at hW
    split at hW
    · rename_i d hd; cases hW; exact (I.valid f d hd).drawsSafe_ok c hc real x
    · cases hW
  exact {
    zva_sysLeafOK := fun {W sX} => IsaWitness.Export.S3StageB.zva_sysLeafOK
      IsaWitness.Export.S6.s6_exceptionEntry hReachInv
    census_enc_v2 := IsaWitness.Export.S3.census_of_instance I
      (fun f d hd => IsaWitness.Forms.Export.CensusFull.fullData_censusFpOK f d
        (hdata ▸ hd) (I.valid f d hd))
      (fun f d hd => IsaWitness.Forms.Export.CensusFull.fullData_raiseKinds_partTaken f d
        (hdata ▸ hd))
      (fun f d hd => IsaWitness.Forms.Export.CensusFull.fullData_ls64_calls_ok f d
        (hdata ▸ hd))
    dcLeavesResV2_proved := IsaWitness.Export.S3Dc.dcLeavesResV2_closed hReachInv
    drawsSafe_s3_free := IsaWitness.Export.S3.drawsSafe_of_instance I
    framesOk_s3_free := IsaWitness.Export.S3.framesOk_of_instance I
    failDsbTransaction_gap := IsaWitness.Export.S3StageB.failDsbTransaction_gap
    esbRunR_callArgs := IsaWitness.Export.S3StageB.esbRunR_callArgs
      IsaWitness.Export.S4.s4_fetchInstr (esbFormOk_of_fullData I hdata)
    cfgScope_sX := IsaWitness.Export.S3StageB.cfgScope_sX
    cfgScope_of_gap := IsaWitness.Export.S3StageB.cfgScope_of_gap
    reachExec_execInv := hReachInv
    s3_partReadyExec :=
      IsaWitness.Export.S3.s3_partReadyExec I.inventory
        IsaWitness.Export.C2.cfgAtControlLocal hSA
        IsaWitness.Export.S4.s4_fetchInstr
    memAtomicArgs_of_gapCtx :=
      IsaWitness.Export.S3AtomicArgs.memAtomicArgs_of_gapCtx hMemPrem hReachInv
    otherCalls_gap := IsaWitness.Export.S3OtherCalls.otherCalls_gap I.inventory
      (IsaWitness.Export.S3OtherCallsSub.otherCallsSub I.inventory
        IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S6.s6_exceptionEntry hReachInv)
    sysRegDispatchClosedPt357_proved :=
      IsaWitness.Export.S3SysRegDispatch.sysRegDispatchClosedPt357_proved I.inventory
        IsaWitness.Export.C2.cfgAtControlLocal hSA
        IsaWitness.Export.S4.s4_fetchInstr
    sysRegCallsT357_of_closedPt := IsaWitness.Export.S3StageB.sysRegCallsT357_of_closedPt
    memPremises_reachExec := hMemPrem
    seeRetryInv_of_link :=
      IsaWitness.Export.S3SeeRetryInv.seeRetryInv_of_link I.inventory
        IsaWitness.Export.C2.cfgAtControlLocal
        ⟨IsaWitness.Export.SeeFramesDebugOff.see_frames_keeps_debugOff⟩
        ⟨IsaWitness.Export.CallNoSee.primNoSee_call
          IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩
        (canonSeeClean_of_fullData I hdata)
    sysCalls_gap := IsaWitness.Export.S3SysCalls.sysCalls_gap I.inventory
      (IsaWitness.Export.S3SysCallsSub.sysCallsSub I.inventory IsaWitness.Export.S4.s4_fetchInstr)
    sysCallsT_of_writePState := IsaWitness.Export.S3StageB.sysCallsT_of_writePState
    userSysCallsT_gap :=
      IsaWitness.Export.S3UserSysCallsT.userSysCallsT_gap I.inventory
        IsaWitness.Export.S3StageB.hintEsbCall_runOK2
        IsaWitness.Export.S3UserSysCallsTSub.userSysCallsTSub
    s3_partInterrupt := IsaWitness.Export.S3Interrupt.s3_partInterrupt
    s3_partMid :=
      IsaWitness.Export.S3.s3_partMid I.inventory
        IsaWitness.Export.C2.cfgAtControlLocal hSA
        IsaWitness.Export.S4.s4_fetchInstr
    s3_partPrefix := IsaWitness.Export.S3.s3_partPrefix I.inventory
    s3_partFetch := IsaWitness.Export.S3Fetch.s3_partFetch
    s3_partSeeRetryV2_proved :=
      IsaWitness.Export.S3SeeRetry.s3_partSeeRetryV2_direct hReady hDSFree
        ⟨IsaWitness.Export.SeeFramesDebugOff.see_frames_keeps_debugOff⟩
        hPrimNoSee (raiserShapes_of_fullData I hdata) hDSCanon
  }

end IsaWitness.Release
