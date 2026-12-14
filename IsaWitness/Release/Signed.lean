module
public import IsaWitness.Release.Interface.Card
public import IsaWitness.ModelIface.Core.Export.S1
public import IsaWitness.ModelIface.Arch.Export.C3
public import IsaWitness.Cycle.Export.S7
public import IsaWitness.ModelIface.Arch.Export.S6
public import IsaWitness.ModelIface.Arch.Export.S4
public import IsaWitness.ModelIface.Arch.Export.ArchFacts
public import IsaWitness.ModelIface.Arch.Export.SpePre
public import IsaWitness.ModelIface.Arch.Export.NoUserFrames
public import IsaWitness.ModelIface.Arch.Export.EntryIesbObserved
public import IsaWitness.ModelIface.Step.Export.S5
public import IsaWitness.ModelIface.Step.Export.C1
public import IsaWitness.ModelIface.Step.Export.C2
public import IsaWitness.Cycle.Export.S3
public import IsaWitness.Forms.Export
public import IsaWitness.Forms.Export.Inventory
public import IsaWitness.Forms.Export.ViewQuiet
public import IsaWitness.Forms.Export.CallArgs
public import IsaWitness.Release.MissingSysStep
public import IsaWitness.ModelIface.Core.Export.ModelFacts
public import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
public import IsaWitness.ModelIface.Core.Export.MemCallAcc
public import IsaWitness.ModelIface.Decode.Export.S7c

/-! # Release.Signed (sink): the L1 card from the namespaces' exports

Assembles `L1Card` (signed CardAssemblyV2). S1 comes from `ModelIface.Core.Export.S1`. The fields
whose export is not in yet enter as hypotheses of `card_of_exports`: these are the open obligations
named in the land report. -/

@[expose] public section

namespace IsaWitness.Release
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.SummaryPhase0
set_option autoImplicit false

/-- S1 from the ModelIface export (28 signed theorems). -/
theorem s1Lattice : S1Lattice :=
  ⟨@IsaWitness.Export.S1.Summary.le_refl, @IsaWitness.Export.S1.Summary.le_trans,
    @IsaWitness.Export.S1.Summary.le_join_left,
    @IsaWitness.Export.S1.Summary.le_join_right,
    @IsaWitness.Export.S1.Summary.join_le, @IsaWitness.Export.S1.Summary.bot_le⟩

theorem s1Rules : S1Rules :=
  ⟨@IsaWitness.Export.S1.respects_iff_on, @IsaWitness.Export.S1.respects_mono,
    @IsaWitness.Export.S1.elChange_of_writes, @IsaWitness.Export.S1.respects_pure,
    @IsaWitness.Export.S1.respects_bind, @IsaWitness.Export.S1.respects_bind_join,
    @IsaWitness.Export.S1.respects_ite, @IsaWitness.Export.S1.respects_dite,
    @IsaWitness.Export.S1.respects_tryCatch, @IsaWitness.Export.S1.respects_readReg,
    @IsaWitness.Export.S1.respects_logEvent, @IsaWitness.Export.S1.respects_occLabel,
    @IsaWitness.Export.S1.respects_chooseAt, @IsaWitness.Export.S1.respects_choose,
    @IsaWitness.Export.S1.respects_memRead, @IsaWitness.Export.S1.respects_throwUser,
    @IsaWitness.Export.S1.respects_throwFail, @IsaWitness.Export.S1.respects_writeReg,
    @IsaWitness.Export.S1.respects_writeByte, @IsaWitness.Export.S1.respects_call,
    @IsaWitness.Export.S1.respects_closedCS⟩

theorem s1ProgRespects : S1ProgRespects := @IsaWitness.Export.S1.prog_respects

/-- Form-program quietness predicate used by `Forms.Export.Inventory` for S3 V2. -/
abbrev S3FormV : IsaWitness.Std.Prog → Prop :=
  (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm)

/-- Remaining open `Forms.Open` fields after wiring `ViewQuiet` and `CallArgs` (D934). -/
class FormsOpenRemaining : Prop where
  reads_ok : ∀ (f : Form) (d : FormData f), IsaWitness.Forms.Export.data f = some d →
    d.AllProgs (·.Reads d.reads)
  step : ∀ (f : Form) (d : FormData f), IsaWitness.Forms.Export.data f = some d → d.Step
  choices_ok : ∀ (f : Form) (d : FormData f), IsaWitness.Forms.Export.data f = some d →
    d.AllProgs (·.ChoiceSites d.choices)

theorem formsOpen_of_remaining [h : FormsOpenRemaining] :
    IsaWitness.Forms.Open @CensusEncQV2 S3FormV where
  reads_ok := h.reads_ok
  step := h.step
  choices_ok := h.choices_ok
  callArgs_ok := by
    haveI := IsaWitness.ModelIface.Core.Export.memCallAccFacts
    exact IsaWitness.Forms.Export.CallArgs.callArgs_ok
  viewQuiet_ok := IsaWitness.Forms.Export.ViewQuiet.viewQuiet_ok

/-- Canonical S3 inventory from the 785/785 `Forms.Export.Inventory` table (D886/D898). -/
noncomputable def s3Canon
    [FormsOpenRemaining]
    : InventoryWitnesses :=
  haveI := missingSysStep_inst
  haveI := formsOpen_of_remaining
  IsaWitness.Forms.Export.Inventory.canon
    (IsaWitness.Forms.Export.instance (Q := @CensusEncQV2) (V := S3FormV)) rfl

/-- D970: discharges `StepFacts` (100/101 fields closed on tip) down to the single open Arch
obligation `Open.Debug.Internal.Off.Pmu.Facts`. -/
theorem stepFacts_of_pmu
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Debug.Internal.Off.Pmu.Facts] :
    IsaWitness.ModelIface.Step.StepFacts := by
  haveI : IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.SpePre.Facts := by
    let hO : IsaWitness.ModelIface.Arch.ArchFacts.Open.Debug.Internal.Off.SpePre.Facts :=
      inferInstance
    exact ⟨hO.spePre_quiet⟩
  haveI : IsaWitness.ModelIface.Arch.ArchFacts.Open.Debug.Internal.Off.SpePost.Facts := by
    let hS := IsaWitness.Export.S6.spePostFacts
    exact ⟨hS.speHooks_off, hS.spePost_idle_run⟩
  let hArch : IsaWitness.ModelIface.Arch.ArchFacts.ForStep := inferInstance
  exact {
    ModelFacts_ForStep := inferInstance
    ModelFacts_ForArch := inferInstance
    Arch_ArchFacts_Census_C27bSelect_Facts := hArch.Census_C27bSelect
    Arch_ArchFacts_Debug_Internal_Config_Facts := hArch.Debug_Internal_Config
    Arch_ArchFacts_Debug_Internal_Off_Pmu_Facts := hArch.Debug_Internal_Off_Pmu
    Arch_ArchFacts_Debug_Internal_Off_SpePost_Facts := hArch.Debug_Internal_Off_SpePost
    Arch_ArchFacts_Debug_Internal_Off_SpePre_Facts := hArch.Debug_Internal_Off_SpePre
    Arch_ArchFacts_Debug_Internal_OffStmt_Facts := hArch.Debug_Internal_OffStmt
    Arch_ArchFacts_Exception_AbortEntryLevel_Facts := hArch.Exception_AbortEntryLevel
    Arch_ArchFacts_Exception_BranchTargetEntry_Facts := hArch.Exception_BranchTargetEntry
    Arch_ArchFacts_Exception_Ec_Facts := hArch.Exception_Ec
    Arch_ArchFacts_Exception_EntryAbortRoute_Facts := hArch.Exception_EntryAbortRoute
    Arch_ArchFacts_Exception_Feat_Facts := hArch.Exception_Feat
    Arch_ArchFacts_Exception_Internal_AbortHandoff_Facts_Part0 :=
      hArch.Exception_Internal_AbortHandoff_Facts_Part0
    Arch_ArchFacts_Exception_Internal_AbortHandoff_Facts_Part1 :=
      hArch.Exception_Internal_AbortHandoff_Facts_Part1
    Arch_ArchFacts_Exception_Internal_AbortTarget_Facts := hArch.Exception_Internal_AbortTarget
    Arch_ArchFacts_Exception_Internal_Catch_Facts := hArch.Exception_Internal_Catch
    Arch_ArchFacts_Exception_Internal_NoUserFrames_Facts := inferInstance
    Arch_ArchFacts_Exception_Internal_CatchSplit_Facts := hArch.Exception_Internal_CatchSplit
    Arch_ArchFacts_Exception_Internal_DataAbortRecord_Facts :=
      hArch.Exception_Internal_DataAbortRecord
    Arch_ArchFacts_Exception_Internal_Drive_Facts := hArch.Exception_Internal_Drive
    Arch_ArchFacts_Exception_Internal_EntryCatchRuns_Facts :=
      hArch.Exception_Internal_EntryCatchRuns
    Arch_ArchFacts_Exception_Internal_EntryCuts_Facts := hArch.Exception_Internal_EntryCuts
    Arch_ArchFacts_Exception_Internal_EntryIesbControl_Facts :=
      hArch.Exception_Internal_EntryIesbControl
    Arch_ArchFacts_Exception_Internal_EntryIesbObserved_Facts :=
      hArch.Exception_Internal_EntryIesbObserved
    Arch_ArchFacts_Exception_Internal_EntryIesbSuffix_Facts :=
      hArch.Exception_Internal_EntryIesbSuffix
    Arch_ArchFacts_Exception_Internal_EntryInterruptLevel_Facts :=
      hArch.Exception_Internal_EntryInterruptLevel
    Arch_ArchFacts_Exception_Internal_EntryInterruptRoutes_Facts :=
      hArch.Exception_Internal_EntryInterruptRoutes
    Arch_ArchFacts_Exception_Internal_EntryLiveness_Facts := hArch.Exception_Internal_EntryLiveness
    Arch_ArchFacts_Exception_Internal_EntryProfileOwner_Facts :=
      hArch.Exception_Internal_EntryProfileOwner
    Arch_ArchFacts_Exception_Internal_EntryReportRuns_Facts :=
      hArch.Exception_Internal_EntryReportRuns
    Arch_ArchFacts_Exception_Internal_EntryRestore_Facts := hArch.Exception_Internal_EntryRestore
    Arch_ArchFacts_Exception_Internal_EntrySError_Facts := hArch.Exception_Internal_EntrySError
    Arch_ArchFacts_Exception_Internal_EntrySecurityState_Facts :=
      hArch.Exception_Internal_EntrySecurityState
    Arch_ArchFacts_Exception_Internal_Frames_CacheWalkFaultFlow_Facts :=
      hArch.Exception_Internal_Frames_CacheWalkFaultFlow
    Arch_ArchFacts_Exception_Internal_Frames_CacheWalkFaultLeaves_Facts_Part0 :=
      hArch.Exception_Internal_Frames_CacheWalkFaultLeaves_Facts_Part0
    Arch_ArchFacts_Exception_Internal_Frames_CacheWalkFaultLeaves_Facts_Part1 :=
      hArch.Exception_Internal_Frames_CacheWalkFaultLeaves_Facts_Part1
    Arch_ArchFacts_Exception_Internal_Head5_Facts := hArch.Exception_Internal_Head5
    Arch_ArchFacts_Exception_Internal_IntHook_Facts := hArch.Exception_Internal_IntHook
    Arch_ArchFacts_Exception_Internal_IntHookEl0_Facts := hArch.Exception_Internal_IntHookEl0
    Arch_ArchFacts_Exception_Internal_Irq_Facts := hArch.Exception_Internal_Irq
    Arch_ArchFacts_Exception_Internal_Obs_Facts := hArch.Exception_Internal_Obs
    Arch_ArchFacts_Exception_Internal_Only_Facts := hArch.Exception_Internal_Only
    Arch_ArchFacts_Exception_Internal_Post5Split_Facts := hArch.Exception_Internal_Post5Split
    Arch_ArchFacts_Exception_Internal_PreEq_Facts := hArch.Exception_Internal_PreEq
    Arch_ArchFacts_Exception_Internal_RestoreAlg_Facts := hArch.Exception_Internal_RestoreAlg
    Arch_ArchFacts_Exception_Internal_Run_Facts := hArch.Exception_Internal_Run
    Arch_ArchFacts_Exception_Internal_Seg_Facts := hArch.Exception_Internal_Seg
    Arch_ArchFacts_Exception_Internal_Seg4Split_Facts := hArch.Exception_Internal_Seg4Split
    Arch_ArchFacts_Exception_Internal_Seg5Eq_Facts := hArch.Exception_Internal_Seg5Eq
    Arch_ArchFacts_Exception_Internal_Spsr_Facts := hArch.Exception_Internal_Spsr
    Arch_ArchFacts_Exception_Internal_Svc_Facts := hArch.Exception_Internal_Svc
    Arch_ArchFacts_Exception_Internal_Trace_Facts := hArch.Exception_Internal_Trace
    Arch_ArchFacts_Exception_Internal_TranslateFault_Facts :=
      hArch.Exception_Internal_TranslateFault
    Arch_ArchFacts_Exception_Internal_UndefEntry_Facts := hArch.Exception_Internal_UndefEntry
    Arch_ArchFacts_Exception_Internal_Vo_Facts := hArch.Exception_Internal_Vo
    Arch_ArchFacts_Exception_Internal_Walk_Facts := hArch.Exception_Internal_Walk
    Arch_ArchFacts_Exception_LowerSecurity_Facts := hArch.Exception_LowerSecurity
    Arch_ArchFacts_Fetch_FetchControl_Facts := hArch.Fetch_FetchControl
    Arch_ArchFacts_Fetch_FetchLocal_Facts := hArch.Fetch_FetchLocal
    Arch_ArchFacts_Fetch_FetchTransport_Facts := hArch.Fetch_FetchTransport
    Arch_ArchFacts_Fetch_FetchWord_Facts := hArch.Fetch_FetchWord
    Arch_ArchFacts_Fetch_V22_Facts := hArch.Fetch_V22
    Arch_ArchFacts_LoadStore_Pair_Facts := hArch.LoadStore_Pair
    Arch_ArchFacts_Memory_Internal_Atomic_Facts := hArch.Memory_Internal_Atomic
    Arch_ArchFacts_Memory_Internal_ExclusiveMonitor_Facts := hArch.Memory_Internal_ExclusiveMonitor
    Arch_ArchFacts_Memory_Internal_ExclusivePayload_Facts := hArch.Memory_Internal_ExclusivePayload
    Arch_ArchFacts_Memory_Internal_LoadRead2_Facts := hArch.Memory_Internal_LoadRead2
    Arch_ArchFacts_Memory_Internal_LoadSingle_Facts := hArch.Memory_Internal_LoadSingle
    Arch_ArchFacts_Memory_Internal_MemReadCross_Facts := hArch.Memory_Internal_MemReadCross
    Arch_ArchFacts_Memory_Internal_MemReadPair_Facts := hArch.Memory_Internal_MemReadPair
    Arch_ArchFacts_Memory_Internal_MpamIFetch_Facts := hArch.Memory_Internal_MpamIFetch
    Arch_ArchFacts_Memory_Internal_PlanLocality_Facts := hArch.Memory_Internal_PlanLocality
    Arch_ArchFacts_Memory_Internal_ReadPlanCore_Facts := hArch.Memory_Internal_ReadPlanCore
    Arch_ArchFacts_Memory_Internal_StoreCross_Facts := hArch.Memory_Internal_StoreCross
    Arch_ArchFacts_Memory_Internal_StoreLocal_Facts := hArch.Memory_Internal_StoreLocal
    Arch_ArchFacts_Memory_Internal_StoreOrd_Facts := hArch.Memory_Internal_StoreOrd
    Arch_ArchFacts_Memory_Internal_StorePair_Facts := hArch.Memory_Internal_StorePair
    Arch_ArchFacts_Memory_Internal_StorePairU_Facts := hArch.Memory_Internal_StorePairU
    Arch_ArchFacts_Memory_Internal_StoreProof_Facts := hArch.Memory_Internal_StoreProof
    Arch_ArchFacts_Memory_Internal_StoreUnaligned_Facts := hArch.Memory_Internal_StoreUnaligned
    Arch_ArchFacts_Shadow_DebugLimit_Facts := hArch.Shadow_DebugLimit
    Arch_ArchFacts_SysTableRows_Facts := hArch.SysTableRows
    Arch_ArchFacts_Translate_Internal_Det_Facts := hArch.Translate_Internal_Det
    Arch_ArchFacts_Translate_Internal_Draws_Facts := hArch.Translate_Internal_Draws
    Arch_ArchFacts_Translate_Internal_Endian_Facts := hArch.Translate_Internal_Endian
    Arch_ArchFacts_Translate_Internal_Facts_Facts := hArch.Translate_Internal_Facts
    Arch_ArchFacts_Translate_Internal_L2_AFDB_Facts := hArch.Translate_Internal_L2_AFDB
    Arch_ArchFacts_Translate_Internal_L2_Igp_Facts := hArch.Translate_Internal_L2_Igp
    Arch_ArchFacts_Translate_Internal_L2_Loop_Facts := hArch.Translate_Internal_L2_Loop
    Arch_ArchFacts_Translate_Internal_L2_Pre_Facts := hArch.Translate_Internal_L2_Pre
    Arch_ArchFacts_Translate_Internal_L2_S1Top_Facts := hArch.Translate_Internal_L2_S1Top
    Arch_ArchFacts_Translate_Internal_L2_Tail_Facts := hArch.Translate_Internal_L2_Tail
    Arch_ArchFacts_Translate_Internal_L2_TopAddr_Facts := hArch.Translate_Internal_L2_TopAddr
    Arch_ArchFacts_Translate_Internal_L2_TopFrame_Facts := hArch.Translate_Internal_L2_TopFrame
    Arch_ArchFacts_Translate_Internal_L2_TopFull_Facts := hArch.Translate_Internal_L2_TopFull
    Arch_ArchFacts_Translate_Internal_PropsWalk_Facts := hArch.Translate_Internal_PropsWalk
    Arch_ArchFacts_Translate_Internal_Run_Facts := hArch.Translate_Internal_Run
    Arch_ArchFacts_Translate_Internal_Wf_Facts := hArch.Translate_Internal_Wf
    Arch_ArchFacts_Translate_Internal_WpDet_Facts := hArch.Translate_Internal_WpDet
    Arch_ArchFacts_Translate_Proof_FetchPhysical_Facts := hArch.Translate_Proof_FetchPhysical
  }
/-- The L1 card from the exports; each remaining hypothesis is an open obligation
(no export yet). -/
theorem card_of_exports
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Debug.Internal.Off.Pmu.Facts]
    [FormsOpenRemaining]
    [IsaWitness.Cycle.Proof.S3V2Top.Leaves]
    [IsaWitness.Cycle.Proof.S3V2Top.Facts s3Canon] : L1Card :=
  haveI := stepFacts_of_pmu
  haveI := missingSysStep_inst
  haveI := formsOpen_of_remaining
  let hTot := IsaWitness.Forms.Export.Inventory.canon_total
    (IsaWitness.Forms.Export.instance (Q := @CensusEncQV2) (V := S3FormV)) rfl
  ⟨s1Lattice, s1Rules, s1ProgRespects,
    ⟨s3Canon, hTot, IsaWitness.Export.S3.witnessedRetry s3Canon hTot,
      IsaWitness.Export.S3.s3Classified s3Canon⟩,
    IsaWitness.Export.S4.s4_fetchInstr,
    (by haveI := IsaWitness.Export.S6.spePostFacts; exact IsaWitness.Export.S5.s5_endOfInstruction),
    IsaWitness.Export.S6.s6_exceptionEntry,
    IsaWitness.Export.S7.classifySound, IsaWitness.Export.S7.classifyComplete,
    IsaWitness.Export.S7.classifyDecodeAgrees, IsaWitness.Export.S7c.decoderCoverage,
    IsaWitness.Export.C1.idRegMrsTrap,
    IsaWitness.Export.C2.cfgAtControlLocal, IsaWitness.Export.C2.translationStable,
    IsaWitness.Export.C3.walkUpdateIsFlags, IsaWitness.Export.C3.updateBytesFrame,
    IsaWitness.Export.C3.cfgAtSharedWalkControls,
    IsaWitness.Export.C3.walkUpdatePreservesEl0Read⟩

end IsaWitness.Release
end
