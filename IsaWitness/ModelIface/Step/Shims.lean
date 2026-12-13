module

public import IsaWitness.ModelIface.Core.Tools.ShimFact
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Census.C27bSelect
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.Config
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.Off.Pmu
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.Off.SpePost
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.Off.SpePre
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.OffStmt
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.AbortEntryLevel
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.BranchTargetEntry
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Ec
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.EntryAbortRoute
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Feat
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.AbortHandoff
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.AbortTarget
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Catch
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.NoUserFrames
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.CatchSplit
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.DataAbortRecord
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Drive
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntryCatchRuns
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntryCuts
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntryIesbControl
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntryIesbObserved
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntryIesbSuffix
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntryInterruptLevel
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntryInterruptRoutes
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntryLiveness
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntryProfileOwner
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntryReportRuns
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntryRestore
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntrySError
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntrySecurityState
public import
  IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Frames.CacheWalkFaultFlow
public import
  IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Frames.CacheWalkFaultLeaves
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Head5
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.IntHook
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.IntHookEl0
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Irq
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Obs
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Only
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Post5Split
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.PreEq
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.RestoreAlg
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Run
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Seg
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Seg4Split
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Seg5Eq
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Spsr
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Svc
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Trace
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.TranslateFault
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.UndefEntry
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Vo
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Walk
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.LowerSecurity
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchControl
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchLocal
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchTransport
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchWord
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.V22
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.LoadStore.Pair
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.Atomic
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.ExclusiveMonitor
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.ExclusivePayload
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.LoadRead2
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.LoadSingle
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.MemReadCross
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.MemReadPair
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.MpamIFetch
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.PlanLocality
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.ReadPlanCore
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StoreCross
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StoreLocal
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StoreOrd
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StorePair
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StorePairU
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StoreProof
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StoreUnaligned
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Shadow.DebugLimit
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.SysTableRows
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Det
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Draws
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Endian
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Facts
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.AFDB
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.Igp
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.Loop
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.Pre
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.S1Top
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.Tail
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.TopAddr
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.TopFrame
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.TopFull
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.PropsWalk
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Run
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Wf
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.WpDet
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Proof.FetchPhysical
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForStep
public import IsaWitness.Shim

/-! Ported by tools/modeliface_step/gen_step_port.py (port output, D713). -/
public section
namespace IsaWitness.ModelIface.Step

class StepFacts : Prop where
  ModelFacts_ForStep : IsaWitness.ModelIface.ModelFacts.ForStep
  ModelFacts_ForArch : IsaWitness.ModelIface.ModelFacts.ForArch
  Arch_ArchFacts_Census_C27bSelect_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Census.C27bSelect.Facts ModelFacts_ForArch
  Arch_ArchFacts_Debug_Internal_Config_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts ModelFacts_ForArch
  Arch_ArchFacts_Debug_Internal_Off_Pmu_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts ModelFacts_ForArch
  Arch_ArchFacts_Debug_Internal_Off_SpePost_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.SpePost.Facts ModelFacts_ForArch
  Arch_ArchFacts_Debug_Internal_Off_SpePre_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.SpePre.Facts ModelFacts_ForArch
  Arch_ArchFacts_Debug_Internal_OffStmt_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.OffStmt.Facts ModelFacts_ForArch
  Arch_ArchFacts_Exception_AbortEntryLevel_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Exception.AbortEntryLevel.Facts ModelFacts_ForArch
  Arch_ArchFacts_Exception_BranchTargetEntry_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Exception.BranchTargetEntry.Facts ModelFacts_ForArch
  Arch_ArchFacts_Exception_Ec_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Exception.Ec.Facts ModelFacts_ForArch
  Arch_ArchFacts_Exception_EntryAbortRoute_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Exception.EntryAbortRoute.Facts ModelFacts_ForArch
  Arch_ArchFacts_Exception_Feat_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Exception.Feat.Facts ModelFacts_ForArch
  Arch_ArchFacts_Exception_Internal_AbortHandoff_Facts_Part0 :
    @IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortHandoff.Facts.Part0
      ModelFacts_ForArch
  Arch_ArchFacts_Exception_Internal_AbortHandoff_Facts_Part1 :
    @IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortHandoff.Facts.Part1
      ModelFacts_ForArch
  Arch_ArchFacts_Exception_Internal_AbortTarget_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortTarget.Facts ModelFacts_ForArch
  Arch_ArchFacts_Exception_Internal_Catch_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Catch.Facts ModelFacts_ForArch
  Arch_ArchFacts_Exception_Internal_NoUserFrames_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.NoUserFrames.Facts
      ModelFacts_ForArch
  Arch_ArchFacts_Exception_Internal_CatchSplit_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.CatchSplit.Facts ModelFacts_ForArch
  Arch_ArchFacts_Exception_Internal_DataAbortRecord_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.DataAbortRecord.Facts
      ModelFacts_ForArch
  Arch_ArchFacts_Exception_Internal_Drive_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Drive.Facts ModelFacts_ForArch
  Arch_ArchFacts_Exception_Internal_EntryCatchRuns_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryCatchRuns.Facts ModelFacts_ForArch
  Arch_ArchFacts_Exception_Internal_EntryCuts_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryCuts.Facts ModelFacts_ForArch
  Arch_ArchFacts_Exception_Internal_EntryIesbControl_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryIesbControl.Facts
      ModelFacts_ForArch
  Arch_ArchFacts_Exception_Internal_EntryIesbObserved_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryIesbObserved.Facts
      ModelFacts_ForArch
  Arch_ArchFacts_Exception_Internal_EntryIesbSuffix_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryIesbSuffix.Facts
      ModelFacts_ForArch
  Arch_ArchFacts_Exception_Internal_EntryInterruptLevel_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryInterruptLevel.Facts
      ModelFacts_ForArch
  Arch_ArchFacts_Exception_Internal_EntryInterruptRoutes_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryInterruptRoutes.Facts
      ModelFacts_ForArch
  Arch_ArchFacts_Exception_Internal_EntryLiveness_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryLiveness.Facts ModelFacts_ForArch
  Arch_ArchFacts_Exception_Internal_EntryProfileOwner_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryProfileOwner.Facts
      ModelFacts_ForArch
  Arch_ArchFacts_Exception_Internal_EntryReportRuns_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryReportRuns.Facts
      ModelFacts_ForArch
  Arch_ArchFacts_Exception_Internal_EntryRestore_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryRestore.Facts ModelFacts_ForArch
  Arch_ArchFacts_Exception_Internal_EntrySError_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntrySError.Facts ModelFacts_ForArch
  Arch_ArchFacts_Exception_Internal_EntrySecurityState_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntrySecurityState.Facts
      ModelFacts_ForArch
  Arch_ArchFacts_Exception_Internal_Frames_CacheWalkFaultFlow_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Frames.CacheWalkFaultFlow.Facts
      ModelFacts_ForArch
  Arch_ArchFacts_Exception_Internal_Frames_CacheWalkFaultLeaves_Facts_Part0 :
    @IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Frames.CacheWalkFaultLeaves.Facts.Part0
      ModelFacts_ForArch
  Arch_ArchFacts_Exception_Internal_Frames_CacheWalkFaultLeaves_Facts_Part1 :
    @IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Frames.CacheWalkFaultLeaves.Facts.Part1
      ModelFacts_ForArch
  Arch_ArchFacts_Exception_Internal_Head5_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Head5.Facts ModelFacts_ForArch
  Arch_ArchFacts_Exception_Internal_IntHook_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.IntHook.Facts ModelFacts_ForArch
  Arch_ArchFacts_Exception_Internal_IntHookEl0_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.IntHookEl0.Facts ModelFacts_ForArch
  Arch_ArchFacts_Exception_Internal_Irq_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Irq.Facts ModelFacts_ForArch
  Arch_ArchFacts_Exception_Internal_Obs_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Obs.Facts ModelFacts_ForArch
  Arch_ArchFacts_Exception_Internal_Only_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Only.Facts ModelFacts_ForArch
  Arch_ArchFacts_Exception_Internal_Post5Split_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Post5Split.Facts ModelFacts_ForArch
  Arch_ArchFacts_Exception_Internal_PreEq_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.PreEq.Facts ModelFacts_ForArch
  Arch_ArchFacts_Exception_Internal_RestoreAlg_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts ModelFacts_ForArch
  Arch_ArchFacts_Exception_Internal_Run_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Run.Facts ModelFacts_ForArch
  Arch_ArchFacts_Exception_Internal_Seg_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Seg.Facts ModelFacts_ForArch
  Arch_ArchFacts_Exception_Internal_Seg4Split_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Seg4Split.Facts ModelFacts_ForArch
  Arch_ArchFacts_Exception_Internal_Seg5Eq_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Seg5Eq.Facts ModelFacts_ForArch
  Arch_ArchFacts_Exception_Internal_Spsr_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Spsr.Facts ModelFacts_ForArch
  Arch_ArchFacts_Exception_Internal_Svc_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Svc.Facts ModelFacts_ForArch
  Arch_ArchFacts_Exception_Internal_Trace_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Trace.Facts ModelFacts_ForArch
  Arch_ArchFacts_Exception_Internal_TranslateFault_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.TranslateFault.Facts ModelFacts_ForArch
  Arch_ArchFacts_Exception_Internal_UndefEntry_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.UndefEntry.Facts ModelFacts_ForArch
  Arch_ArchFacts_Exception_Internal_Vo_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Vo.Facts ModelFacts_ForArch
  Arch_ArchFacts_Exception_Internal_Walk_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Walk.Facts ModelFacts_ForArch
  Arch_ArchFacts_Exception_LowerSecurity_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Exception.LowerSecurity.Facts ModelFacts_ForArch
  Arch_ArchFacts_Fetch_FetchControl_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts ModelFacts_ForArch
  Arch_ArchFacts_Fetch_FetchLocal_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchLocal.Facts ModelFacts_ForArch
  Arch_ArchFacts_Fetch_FetchTransport_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts ModelFacts_ForArch
  Arch_ArchFacts_Fetch_FetchWord_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts ModelFacts_ForArch
  Arch_ArchFacts_Fetch_V22_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Fetch.V22.Facts ModelFacts_ForArch
  Arch_ArchFacts_LoadStore_Pair_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.LoadStore.Pair.Facts ModelFacts_ForArch
  Arch_ArchFacts_Memory_Internal_Atomic_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.Atomic.Facts ModelFacts_ForArch
  Arch_ArchFacts_Memory_Internal_ExclusiveMonitor_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.ExclusiveMonitor.Facts ModelFacts_ForArch
  Arch_ArchFacts_Memory_Internal_ExclusivePayload_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.ExclusivePayload.Facts ModelFacts_ForArch
  Arch_ArchFacts_Memory_Internal_LoadRead2_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.LoadRead2.Facts ModelFacts_ForArch
  Arch_ArchFacts_Memory_Internal_LoadSingle_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.LoadSingle.Facts ModelFacts_ForArch
  Arch_ArchFacts_Memory_Internal_MemReadCross_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.MemReadCross.Facts ModelFacts_ForArch
  Arch_ArchFacts_Memory_Internal_MemReadPair_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.MemReadPair.Facts ModelFacts_ForArch
  Arch_ArchFacts_Memory_Internal_MpamIFetch_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.MpamIFetch.Facts ModelFacts_ForArch
  Arch_ArchFacts_Memory_Internal_PlanLocality_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.PlanLocality.Facts ModelFacts_ForArch
  Arch_ArchFacts_Memory_Internal_ReadPlanCore_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.ReadPlanCore.Facts ModelFacts_ForArch
  Arch_ArchFacts_Memory_Internal_StoreCross_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreCross.Facts ModelFacts_ForArch
  Arch_ArchFacts_Memory_Internal_StoreLocal_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts ModelFacts_ForArch
  Arch_ArchFacts_Memory_Internal_StoreOrd_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreOrd.Facts ModelFacts_ForArch
  Arch_ArchFacts_Memory_Internal_StorePair_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts ModelFacts_ForArch
  Arch_ArchFacts_Memory_Internal_StorePairU_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePairU.Facts ModelFacts_ForArch
  Arch_ArchFacts_Memory_Internal_StoreProof_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts ModelFacts_ForArch
  Arch_ArchFacts_Memory_Internal_StoreUnaligned_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts ModelFacts_ForArch
  Arch_ArchFacts_Shadow_DebugLimit_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Shadow.DebugLimit.Facts ModelFacts_ForArch
  Arch_ArchFacts_SysTableRows_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.SysTableRows.Facts ModelFacts_ForArch
  Arch_ArchFacts_Translate_Internal_Det_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Det.Facts ModelFacts_ForArch
  Arch_ArchFacts_Translate_Internal_Draws_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Draws.Facts ModelFacts_ForArch
  Arch_ArchFacts_Translate_Internal_Endian_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Endian.Facts ModelFacts_ForArch
  Arch_ArchFacts_Translate_Internal_Facts_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts ModelFacts_ForArch
  Arch_ArchFacts_Translate_Internal_L2_AFDB_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts ModelFacts_ForArch
  Arch_ArchFacts_Translate_Internal_L2_Igp_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts ModelFacts_ForArch
  Arch_ArchFacts_Translate_Internal_L2_Loop_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts ModelFacts_ForArch
  Arch_ArchFacts_Translate_Internal_L2_Pre_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts ModelFacts_ForArch
  Arch_ArchFacts_Translate_Internal_L2_S1Top_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts ModelFacts_ForArch
  Arch_ArchFacts_Translate_Internal_L2_Tail_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts ModelFacts_ForArch
  Arch_ArchFacts_Translate_Internal_L2_TopAddr_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts ModelFacts_ForArch
  Arch_ArchFacts_Translate_Internal_L2_TopFrame_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts ModelFacts_ForArch
  Arch_ArchFacts_Translate_Internal_L2_TopFull_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts ModelFacts_ForArch
  Arch_ArchFacts_Translate_Internal_PropsWalk_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts ModelFacts_ForArch
  Arch_ArchFacts_Translate_Internal_Run_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Run.Facts ModelFacts_ForArch
  Arch_ArchFacts_Translate_Internal_Wf_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Wf.Facts ModelFacts_ForArch
  Arch_ArchFacts_Translate_Internal_WpDet_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts ModelFacts_ForArch
  Arch_ArchFacts_Translate_Proof_FetchPhysical_Facts :
    @IsaWitness.ModelIface.Arch.ArchFacts.Translate.Proof.FetchPhysical.Facts ModelFacts_ForArch
attribute [instance] StepFacts.ModelFacts_ForStep
attribute [instance] StepFacts.ModelFacts_ForArch
attribute [instance] StepFacts.Arch_ArchFacts_Census_C27bSelect_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Debug_Internal_Config_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Debug_Internal_Off_Pmu_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Debug_Internal_Off_SpePost_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Debug_Internal_Off_SpePre_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Debug_Internal_OffStmt_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Exception_AbortEntryLevel_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Exception_BranchTargetEntry_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Exception_Ec_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Exception_EntryAbortRoute_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Exception_Feat_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Exception_Internal_AbortHandoff_Facts_Part0
attribute [instance] StepFacts.Arch_ArchFacts_Exception_Internal_AbortHandoff_Facts_Part1
attribute [instance] StepFacts.Arch_ArchFacts_Exception_Internal_AbortTarget_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Exception_Internal_Catch_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Exception_Internal_NoUserFrames_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Exception_Internal_CatchSplit_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Exception_Internal_DataAbortRecord_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Exception_Internal_Drive_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Exception_Internal_EntryCatchRuns_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Exception_Internal_EntryCuts_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Exception_Internal_EntryIesbControl_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Exception_Internal_EntryIesbObserved_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Exception_Internal_EntryIesbSuffix_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Exception_Internal_EntryInterruptLevel_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Exception_Internal_EntryInterruptRoutes_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Exception_Internal_EntryLiveness_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Exception_Internal_EntryProfileOwner_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Exception_Internal_EntryReportRuns_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Exception_Internal_EntryRestore_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Exception_Internal_EntrySError_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Exception_Internal_EntrySecurityState_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Exception_Internal_Frames_CacheWalkFaultFlow_Facts
attribute [instance]
  StepFacts.Arch_ArchFacts_Exception_Internal_Frames_CacheWalkFaultLeaves_Facts_Part0
attribute [instance]
  StepFacts.Arch_ArchFacts_Exception_Internal_Frames_CacheWalkFaultLeaves_Facts_Part1
attribute [instance] StepFacts.Arch_ArchFacts_Exception_Internal_Head5_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Exception_Internal_IntHook_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Exception_Internal_IntHookEl0_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Exception_Internal_Irq_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Exception_Internal_Obs_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Exception_Internal_Only_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Exception_Internal_Post5Split_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Exception_Internal_PreEq_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Exception_Internal_RestoreAlg_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Exception_Internal_Run_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Exception_Internal_Seg_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Exception_Internal_Seg4Split_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Exception_Internal_Seg5Eq_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Exception_Internal_Spsr_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Exception_Internal_Svc_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Exception_Internal_Trace_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Exception_Internal_TranslateFault_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Exception_Internal_UndefEntry_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Exception_Internal_Vo_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Exception_Internal_Walk_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Exception_LowerSecurity_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Fetch_FetchControl_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Fetch_FetchLocal_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Fetch_FetchTransport_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Fetch_FetchWord_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Fetch_V22_Facts
attribute [instance] StepFacts.Arch_ArchFacts_LoadStore_Pair_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Memory_Internal_Atomic_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Memory_Internal_ExclusiveMonitor_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Memory_Internal_ExclusivePayload_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Memory_Internal_LoadRead2_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Memory_Internal_LoadSingle_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Memory_Internal_MemReadCross_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Memory_Internal_MemReadPair_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Memory_Internal_MpamIFetch_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Memory_Internal_PlanLocality_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Memory_Internal_ReadPlanCore_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Memory_Internal_StoreCross_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Memory_Internal_StoreLocal_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Memory_Internal_StoreOrd_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Memory_Internal_StorePairU_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Memory_Internal_StoreProof_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Memory_Internal_StoreUnaligned_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Shadow_DebugLimit_Facts
attribute [instance] StepFacts.Arch_ArchFacts_SysTableRows_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Translate_Internal_Det_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Translate_Internal_Draws_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Translate_Internal_Endian_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Translate_Internal_Facts_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Translate_Internal_L2_AFDB_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Translate_Internal_L2_Igp_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Translate_Internal_L2_Loop_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Translate_Internal_L2_Pre_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Translate_Internal_L2_S1Top_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Translate_Internal_L2_Tail_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Translate_Internal_L2_TopAddr_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Translate_Internal_L2_TopFrame_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Translate_Internal_L2_TopFull_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Translate_Internal_PropsWalk_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Translate_Internal_Run_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Translate_Internal_Wf_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Translate_Internal_WpDet_Facts
attribute [instance] StepFacts.Arch_ArchFacts_Translate_Proof_FetchPhysical_Facts

end IsaWitness.ModelIface.Step

-- D818: v10 names of the IsaWitness.Shim aliases, as export aliases (no new constants)
namespace IsaWitness.Std
export IsaWitness.Shim.IsaWitness.Std («ae_bte» «ae_take» «agree_PC» «agree_b32» «agree_b64»
  «agree_bBool» «agree_gpr» «bind_ok» «btc_run» «bteAt_run» «eod_off» «eod_on_btc» «feature_run»
  «halted_run» «occLabel_run» «pstate_get» «rset_self» «sail_ite_apply» «skipState_regs»
  «thisInstrAddr_run» «undef_pure» «usingAArch32_run»)
end IsaWitness.Std

namespace IsaWitness.Std.BtiStep
export IsaWitness.Shim.IsaWitness.Std.BtiStep («bumpsState_regs» «bumps_calls» «bumps_choices»
  «bumps_writes» «calls_mono» «ready_see» «run_bumps» «see_frames» «see_in» «writes_mono»)
end IsaWitness.Std.BtiStep

namespace IsaWitness.Std.Census
export IsaWitness.Shim.IsaWitness.Std.Census («modelSelectStep_eq» «modelSelector_eq»)
end IsaWitness.Std.Census

namespace IsaWitness.Std.Debug
export IsaWitness.Shim.IsaWitness.Std.Debug («edeccr_answers» «edscrHaltFields» «edscr_answers»)
end IsaWitness.Std.Debug

namespace IsaWitness.Std.Debug.Off
export IsaWitness.Shim.IsaWitness.Std.Debug.Off («cycleAmbient_pairwise» «pmu_quiet»
  «speHooks_off» «spePost_idle_run» «spePre_quiet»)
end IsaWitness.Std.Debug.Off

namespace IsaWitness.Std.Debug.UserCtx
export IsaWitness.Shim.IsaWitness.Std.Debug.UserCtx («of_ready»)
end IsaWitness.Std.Debug.UserCtx

namespace IsaWitness.Std.EodCases
export IsaWitness.Shim.IsaWitness.Std.EodCases («eodW_reads» «eod_bind»)
end IsaWitness.Std.EodCases

namespace IsaWitness.Std.Exception
export IsaWitness.Shim.IsaWitness.Std.Exception («catchPre_noUser» «mz_noUser» «mz_osec»)
export IsaWitness.Shim.IsaWitness.Std.Exception («abortTarget_el2» «abort_elevated»
  «abort_handoff_target» «bind_error» «bind_ok» «bind_user» «branchTargetException_handoff»
  «branchTargetException_handoff_with_record» «catch_split» «dataAbort_handoff_with_record»
  «draw_keeps» «edscr_read_run» «el2Enabled_congr» «elUsingA64» «elevated_bind» «elevated_ite»
  «elevated_terminal» «entryLivenessKind_iff» «entryReportReadsLength_iff» «excSyndrome_keeps»
  «exceptionClassLowerV2» «halted_run» «haltingAllowed_ok» «haveEL_run» «hcr_tge_beq»
  «instructionAbortRoute_agrees» «instructionAbortRoute_lead» «instructionAbortSyndrome_fields»
  «isFeatureImplemented_query» «isFeatureImplemented_run» «ite_bind_eq» «keeps_absyn»
  «keeps_of_run» «kr» «leadFrom_bind» «leadFrom_bindv» «leadFrom_refl» «lead_bindv» «lead_refl»
  «lr» «lr_ex» «lr_keep» «nextInstrAddr_keeps» «ordinaryInterruptCaller_fiq»
  «ordinaryInterruptCaller_irq» «ordinaryInterruptCaller_serror» «ordinaryInterrupt_elevated»
  «ordinaryInterrupt_taken» «pollRoute_aarch32» «pollRoute_addr» «pollRoute_assert»
  «pollRoute_el2Enabled» «pollRoute_occ» «pollRoute_syndrome» «post5_split» «prefix_bind»
  «prefix_ite» «prefix_ok» «prefix_pure» «prefix_read» «query_feat» «ready_same» «restore_cons»
  «restore_copy_mem» «restore_restore» «restore_self» «rq_dfault» «rq_el2Enabled» «rq_feature»
  «rq_isDebugException» «rq_isExternalAbort» «rq_isSecondStage» «rq_read_hcr» «rq_read_pstate»
  «rq_rme» «securityAtEL_noRme_ok» «securityLowerNS» «seg2_vo» «seg3_spsr» «seg4_split»
  «seg5_split» «takeException_cuts» «takeException_el0_taken» «takeTail_unfold»
  «thisInstrLength_keeps» «translateAddress_with_fault_shape» «undefEntry» «undefTarget_el2»
  «undefTarget_eq» «upd_full32» «userCtx_congr» «usingAArch32_false» «usingAArch32_nrw0» «zb32»)
end IsaWitness.Std.Exception

namespace IsaWitness.Std.Exception.Drive
export IsaWitness.Shim.IsaWitness.Std.Exception.Drive («keeps_occ_draw» «keeps_pure»)
end IsaWitness.Std.Exception.Drive

namespace IsaWitness.Std.Exception.EntryLivenessConfig
export IsaWitness.Shim.IsaWitness.Std.Exception.EntryLivenessConfig («congr» «intro»)
end IsaWitness.Std.Exception.EntryLivenessConfig

namespace IsaWitness.Std.Exception.EntryLivenessRecord
export IsaWitness.Shim.IsaWitness.Std.Exception.EntryLivenessRecord («intro»)
end IsaWitness.Std.Exception.EntryLivenessRecord

namespace IsaWitness.Std.Exception.Iesb
export IsaWitness.Shim.IsaWitness.Std.Exception.Iesb («entrySyncPlan_noUser» «entrySyncPlan_rmte»)
export IsaWitness.Shim.IsaWitness.Std.Exception.Iesb («afterSync_quiet» «currentSecurity_regs»
  «elUsingAArch32_regs» «seg2_normalize_sync» «serror_preserves_of_a64» «takeException_observed»
  «takeException_runs_plan»)
end IsaWitness.Std.Exception.Iesb

namespace IsaWitness.Std.Exception.IntHookEl0
export IsaWitness.Shim.IsaWitness.Std.Exception.IntHookEl0 («interruptHook_el0» «keeps_of_rframe»
  «pendPhys_rframe»)
end IsaWitness.Std.Exception.IntHookEl0

namespace IsaWitness.Std.Forms.AddSubShift
export IsaWitness.Shim.IsaWitness.Std.Forms.AddSubShift («rd64_agree» «readsList_bti»)
end IsaWitness.Std.Forms.AddSubShift

namespace IsaWitness.Std.Forms.Branch
export IsaWitness.Shim.IsaWitness.Std.Forms.Branch («hcrxPlan»)
end IsaWitness.Std.Forms.Branch

namespace IsaWitness.Std.Forms.ScalarFP.ProgramEffects
export IsaWitness.Shim.IsaWitness.Std.Forms.ScalarFP.ProgramEffects («bump» «call» «choose» «done»
  «peek» «raise» «setRegs» «test»)
end IsaWitness.Std.Forms.ScalarFP.ProgramEffects

namespace IsaWitness.Std.GprResult
export IsaWitness.Shim.IsaWitness.Std.GprResult («frames» «run» «write_agree»)
end IsaWitness.Std.GprResult

namespace IsaWitness.Std.Kit.Closure.CS
export IsaWitness.Shim.IsaWitness.Std.Kit.Closure.CS («armTryCatchG» «assertG» «bindE» «csClosed»
  «csKeep_iff» «diteE» «diteG» «forInIntE» «forInIntG» «forInListE» «forInListG» «iteE» «iteG»
  «liftE» «mapE» «mapG» «memWriteG» «monadLiftE» «natFixG» «ndrecG» «pickG» «pureE» «rangeG»
  «realG» «runME» «runSME» «sailTryCatchG» «sqrtG» «throwE» «throwSME» «untilE» «untilG» «whileE»
  «whileG» «writeBytesG» «writeRegK»)
end IsaWitness.Std.Kit.Closure.CS

namespace IsaWitness.Std.Kit.Closure.RL
export IsaWitness.Shim.IsaWitness.Std.Kit.Closure.RL («armTryCatchG» «assertG» «bindE» «diteE»
  «diteG» «forInIntE» «forInIntG» «forInListE» «forInListG» «iteE» «iteG» «liftE» «mapE» «mapG»
  «memWriteG» «monadLiftE» «natFixG» «ndrecG» «pickG» «pureE» «rangeG» «realG» «runME» «runSME»
  «sailTryCatchG» «sqrtG» «throwE» «throwSME» «untilE» «untilG» «whileE» «whileG» «writeBytesG»)
end IsaWitness.Std.Kit.Closure.RL

namespace IsaWitness.Std.Kit.Closure.UserOnly
export IsaWitness.Shim.IsaWitness.Std.Kit.Closure.UserOnly («bindEarly» «bindUser» «iteUser»
  «liftEarly» «ofAlwaysOk» «ok_of_userOnly_of_noUser» «pureEarly» «pureUser» «readBytesBacked»
  «readUser» «runUserSME» «runs_iff» «throwEarly» «userOnly_iff» «writeUser»)
end IsaWitness.Std.Kit.Closure.UserOnly

namespace IsaWitness.Std.Kit.Closure.WKeep
export IsaWitness.Shim.IsaWitness.Std.Kit.Closure.WKeep («of_eq» «run_eq» «wClosed» «wKeep_iff»
  «writeRegW»)
end IsaWitness.Std.Kit.Closure.WKeep

namespace IsaWitness.Std.Kit.Core.FuelLoops
export IsaWitness.Shim.IsaWitness.Std.Kit.Core.FuelLoops («until_eq»)
end IsaWitness.Std.Kit.Core.FuelLoops

namespace IsaWitness.Std.Kit.Core.ObservationFrame
export IsaWitness.Shim.IsaWitness.Std.Kit.Core.ObservationFrame («preserves_of_eq»)
end IsaWitness.Std.Kit.Core.ObservationFrame

namespace IsaWitness.Std.LdstKit
export IsaWitness.Shim.IsaWitness.Std.LdstKit («accGPR0_agree» «accGPRProg_reads» «accSites_agree»
  «atomicLd_run» «baseProg_run» «bigEndian_run» «bind_dead» «bump_fx» «exclStoreSingle_run»
  «frozenStructure_eq» «gpr_mem» «ldstReads_bti» «loadProg_fx» «loadProg_reads» «memReady_regs»
  «memSet1_ok_el0» «memSet_ok_el0» «nop_run» «rank_cases» «read_ok_el0» «regime0Sites_agree»
  «s1Regime0_run'» «sctlr0_agree» «sctlr1_run» «sctlrRead_run» «setX_fx» «skipState_append»
  «spCheckProg_run» «speSIMDFP_frames» «speTail_fx» «speTail_reads» «speTail_run» «spe_frames»
  «storeDataProg_reads» «storeProg_fx» «storeProg_reads» «store_ok_el0» «sysEq_of_agree»
  «toReadsList» «unknown_run» «wbTailSP_run» «wbTailX_run» «wbTail_fx» «wbTail_reads» «wbld_pair»
  «x_frames»)
end IsaWitness.Std.LdstKit

namespace IsaWitness.Std.LdstKit.BigEnd
export IsaWitness.Shim.IsaWitness.Std.LdstKit.BigEnd («bigEndProg_reads» «bigEndProg_run»
  «bigEndState_regs» «bigEndian_run» «bigEndian_run'»)
end IsaWitness.Std.LdstKit.BigEnd

namespace IsaWitness.Std.LdstKit.StructureSize
export IsaWitness.Shim.IsaWitness.Std.LdstKit.StructureSize («valid»)
end IsaWitness.Std.LdstKit.StructureSize

namespace IsaWitness.Std.LdstKit.VectorTransferSize
export IsaWitness.Shim.IsaWitness.Std.LdstKit.VectorTransferSize («width»)
end IsaWitness.Std.LdstKit.VectorTransferSize

namespace IsaWitness.Std.Loc
export IsaWitness.Shim.IsaWitness.Std.Loc («copy_frame»)
end IsaWitness.Std.Loc

namespace IsaWitness.Std.Mem
export IsaWitness.Shim.IsaWitness.Std.Mem («accASIMDProg_run» «accDescProg_run» «accGPRProg_run»
  «adDraw_eq» «altSpace0_run» «bindME_ok» «createAccDescExLDST_run» «createAccDescGPR_run»
  «default_run» «effEL_cases» «el2_run» «elUsing3_false» «genMpamCur_run» «genMpamIFetch_run»
  «isVirtual_run» «ite_apply_neg» «ite_apply_pos» «mapV_run» «mpam1_run» «mpam3_run»
  «mpamEnabled_run» «runME_bind_inr» «runME_bind_ok» «runME_lift_ok» «security0State_eq»
  «security0_ne_root» «securityStateAtEL0_run» «securityStateAtEL_run'» «skipState_append»
  «skipState_cons» «skipState_nil'»)
end IsaWitness.Std.Mem

namespace IsaWitness.Std.Mem.ExclusiveMonitor
export IsaWitness.Shim.IsaWitness.Std.Mem.ExclusiveMonitor («exclusiveMonitorsPass_run»
  «passAt_run» «setExclusiveMonitors_run»)
end IsaWitness.Std.Mem.ExclusiveMonitor

namespace IsaWitness.Std.Mem.Store
export IsaWitness.Shim.IsaWitness.Std.Mem.Store («addInt_natCast» «alignedGprReadCall»
  «alignmentEnforced_det» «applyUpdate_isSome» «byte_eq» «byte_extract» «castWidth_eq_cast»
  «devpage2_run» «extractLsb'_castWidth» «frame_bigEndState» «frame_bump» «frame_skip»
  «inQuantity16_of» «inQuantity16_of_aligned» «inScope_transport» «isAligned1_false»
  «isAligned1_of» «memOf_applyUpdate» «memRead2_quantitySingle_run» «memRead2_quantity_run»
  «memSet2_alignedTransfer_run» «memSet2_pairQ_run» «memSet2_unalignedPairQ_run»
  «memSet2_unalignedQ_run» «okResult_update_leaf» «physMemWrite_run» «planUpd_outside_leaves»
  «readAlignGate» «readAlignment» «readHalf_eq» «readPlan_entry» «readPlan_entry_mem»
  «readPlan_length» «readSecond_quantity» «readSingleChunk_run» «reads_acc_irrel» «runVal_regs»
  «runs_map» «runs_of_runVal» «sailMemWrite_run» «slice_ne» «storeBytes_eq_range»
  «storeBytes_getElem?_out» «storePair_run» «storeSingle_run» «transferRead_eq» «transferRead_run»
  «translate_after_updates» «unalignedDataLoadFaults_run» «unalignedFaultsL_run»
  «unalignedFaults_run» «valid_of_okResult»)
end IsaWitness.Std.Mem.Store

namespace IsaWitness.Std.Mem.Store.Atomic
export IsaWitness.Shim.IsaWitness.Std.Mem.Store.Atomic («bigEndFalse» «castWord» «dataAfterRead»
  «dataRead» «deadWord» «modelResultMatcher» «narrowWord»)
end IsaWitness.Std.Mem.Store.Atomic

namespace IsaWitness.Std.Mem.Store.DataLoadAcc
export IsaWitness.Shim.IsaWitness.Std.Mem.Store.DataLoadAcc («be»)
end IsaWitness.Std.Mem.Store.DataLoadAcc

namespace IsaWitness.Std.Mem.Store.FrameOk
export IsaWitness.Shim.IsaWitness.Std.Mem.Store.FrameOk («undefBV» «undefConstraint» «undefPMRS»)
end IsaWitness.Std.Mem.Store.FrameOk

namespace IsaWitness.Std.Mem.Store.ReadPost
export IsaWitness.Shim.IsaWitness.Std.Mem.Store.ReadPost («before» «cast»)
end IsaWitness.Std.Mem.Store.ReadPost

namespace IsaWitness.Std.Mem.Store.Runs
export IsaWitness.Shim.IsaWitness.Std.Mem.Store.Runs («ofOk»)
end IsaWitness.Std.Mem.Store.Runs

namespace IsaWitness.Std.Mem.Store.StoreAcc
export IsaWitness.Shim.IsaWitness.Std.Mem.Store.StoreAcc («be»)
end IsaWitness.Std.Mem.Store.StoreAcc

namespace IsaWitness.Std.Mem.Store.StorePost
export IsaWitness.Shim.IsaWitness.Std.Mem.Store.StorePost («before»)
end IsaWitness.Std.Mem.Store.StorePost

namespace IsaWitness.Std.MemStep
export IsaWitness.Shim.IsaWitness.Std.MemStep («memReady_decode» «memReady_of»)
end IsaWitness.Std.MemStep

namespace IsaWitness.Std.Memory
export IsaWitness.Shim.IsaWitness.Std.Memory («config_occ»)
end IsaWitness.Std.Memory

namespace IsaWitness.Std.ModelGen
export IsaWitness.Shim.IsaWitness.Std.ModelGen («run_AccessDescriptor» «run_ExceptionRecord»
  «run_PASpace»)
end IsaWitness.Std.ModelGen

namespace IsaWitness.Std.ProfOp
export IsaWitness.Shim.IsaWitness.Std.ProfOp («run_speOnIsb»)
end IsaWitness.Std.ProfOp

namespace IsaWitness.Std.Prog
export IsaWitness.Shim.IsaWitness.Std.Prog («run_bump» «run_call» «run_choose» «run_done»
  «run_peek» «run_raise» «run_setRegs» «run_skip» «run_test» «thenProg_run»)
end IsaWitness.Std.Prog

namespace IsaWitness.Std.RangeFold
export IsaWitness.Shim.IsaWitness.Std.RangeFold («mem_bounds» «mem_boundsFrom» «runIndexed»)
end IsaWitness.Std.RangeFold

namespace IsaWitness.Std.RangeTransfer
export IsaWitness.Shim.IsaWitness.Std.RangeTransfer («model_run» «program_property»)
end IsaWitness.Std.RangeTransfer

namespace IsaWitness.Std.ReadyBtiStep
export IsaWitness.Shim.IsaWitness.Std.ReadyBtiStep («preparedConfig»)
end IsaWitness.Std.ReadyBtiStep

namespace IsaWitness.Std.Regime
export IsaWitness.Shim.IsaWitness.Std.Regime («bind_okS» «bit1_cases» «bit2_cases»
  «branchAddr0_regs» «bump_regs» «effTbi0_regs» «effTbi0_run» «effTbiOk_of» «el2Enabled_regs»
  «el2Enabled_run» «el2_ne» «el3_ne» «elIsInHost0_regs» «elIsInHost0_run» «elK_regs» «elK_run»
  «elUsing_false» «elUsing_regs» «elUsing_run» «haveAArch32EL_false» «haveAArch32EL_run»
  «haveAArch64_run» «haveEL_run» «isSecureBelowEL3_regs» «isSecureBelowEL3_run»
  «isSecureEL2Enabled_regs» «isSecureEL2Enabled_run» «pure_apply» «s1Regime0_cases» «s1Regime0_ne»
  «s1Regime0_regs» «s1Regime0_run» «secureOnly_run» «unknownBool_run»)
end IsaWitness.Std.Regime

namespace IsaWitness.Std.Regs
export IsaWitness.Shim.IsaWitness.Std.Regs («sp_read_el0» «x_read16_total_spec»
  «x_read32_total_spec» «x_read64_total_spec» «x_read8_total_spec» «x_write32_total_spec»
  «x_write64_total_spec»)
end IsaWitness.Std.Regs

namespace IsaWitness.Std.Shadow
export IsaWitness.Shim.IsaWitness.Std.Shadow («c27cLimit_debugCountLimit»)
end IsaWitness.Std.Shadow

namespace IsaWitness.Std.SimdAccess
export IsaWitness.Shim.IsaWitness.Std.SimdAccess («agree_features» «agree_pstateField»
  «askEL2_run» «askHost_run» «checkAdvSimd_run» «checkFPEnabled_regs» «checkFpen_run»
  «el2EnabledSites» «el2Query_run» «el3Priority_run» «el3TrapUndefined_run» «elUsingSites»
  «exceptionSyndrome_run» «fpTrap_result» «haveEL2_eq» «haveEL3_eq» «isInHost_run» «lift_ok»
  «lift_read» «syndrome_regs»)
end IsaWitness.Std.SimdAccess

namespace IsaWitness.Std.SimdLength
export IsaWitness.Shim.IsaWitness.Std.SimdLength («currentLength_run» «currentNSVL_run»
  «currentSVL_run» «implementedNonStreaming_run» «implementedStreaming_run» «intCastMin»
  «lengthSetup_run» «require_run» «roundedLength_valid»)
end IsaWitness.Std.SimdLength

namespace IsaWitness.Std.SimdReg
export IsaWitness.Shim.IsaWitness.Std.SimdReg («agree_Z» «agree_bInt» «updateZ_frames»
  «vectorUpdate_eq»)
end IsaWitness.Std.SimdReg

namespace IsaWitness.Std.SummaryPhase0.Gen
export IsaWitness.Shim.IsaWitness.Std.SummaryPhase0.Gen («armTryCatchG» «forInListE» «forInListG»
  «liftE» «natFixG» «runME» «sailTryCatchG» «sqrtG» «throwE» «untilG» «writeBytesG»)
end IsaWitness.Std.SummaryPhase0.Gen

namespace IsaWitness.Std.SveAccess
export IsaWitness.Shim.IsaWitness.Std.SveAccess («enterTrap_run»)
end IsaWitness.Std.SveAccess

namespace IsaWitness.Std.SysTable
export IsaWitness.Shim.IsaWitness.Std.SysTable («checkSystemAccess_off» «currentELTail_el0»
  «enterLift» «exceptPureBind» «fpcrRead_gate» «fpcrWrite_gate» «fpsrRead_gate» «fpsrWrite_gate»
  «pmuAccessible» «pmuMask_run» «rawRead_run» «rawWriteT_restoringXt» «rawWrite_restoringXt»
  «rawWrite_run» «runLift» «xSetSpec»)
end IsaWitness.Std.SysTable

namespace IsaWitness.Std.SysTable.Wrappers
export IsaWitness.Shim.IsaWitness.Std.SysTable.Wrappers («dczid_el0_read» «fpcr_read» «fpcr_write»
  «fpsr_read» «fpsr_write» «nzcv_read» «nzcv_write» «tpidr_el0_read» «tpidr_el0_write»
  «tpidrro_el0_read»)
end IsaWitness.Std.SysTable.Wrappers

namespace IsaWitness.Std.Translate
export IsaWitness.Shim.IsaWitness.Std.Translate («fAlts_outcome» «readSetLocal» «translate_cases»
  «translate_noleaf» «translate_ok_shape» «translate_reads» «translate_walkErr»
  «walkFrom_leaf_read»)
end IsaWitness.Std.Translate

namespace IsaWitness.Std.Translate.Proof
export IsaWitness.Shim.IsaWitness.Std.Translate.Proof («afAllowed_ok» «castWidth_toNat»
  «cfgAt_facts» «cfgAt_ns_eq_of_regs» «cfgAt_regs_only» «cfgAt_some_of_regs» «createAddress_run»
  «createFaulty_q» «dbAllowed_ok» «el2Enabled_det» «el2Enabled_frame» «elUsing_frame»
  «inScope_same_regs_mem» «memAccesses_append» «noFault1_fields_q» «noFault1_q» «normalNC_run»
  «physMemRead4_ok» «regsAt_data» «s1_body_clamp» «scope_nonsecure_eval» «scope_security»
  «sextract_toNat» «translateAddress» «translateEquiv» «txsz_clamp»)
end IsaWitness.Std.Translate.Proof

namespace IsaWitness.Std.Translate.Proof.EvalTo
export IsaWitness.Shim.IsaWitness.Std.Translate.Proof.EvalTo («bind» «ofDetH» «pure»)
end IsaWitness.Std.Translate.Proof.EvalTo

namespace IsaWitness.Std.Translate.Proof.Frame
export IsaWitness.Shim.IsaWitness.Std.Translate.Proof.Frame («ev» «refl» «trans»)
end IsaWitness.Std.Translate.Proof.Frame

namespace IsaWitness.Std.Translate.Proof.FrameEv
export IsaWitness.Shim.IsaWitness.Std.Translate.Proof.FrameEv («then_upd»)
end IsaWitness.Std.Translate.Proof.FrameEv

namespace IsaWitness.Std.Translate.Proof.FrameOk
export IsaWitness.Shim.IsaWitness.Std.Translate.Proof.FrameOk («bind» «map» «occ» «ofQuiet»
  «undefAD» «undefAccD» «undefBool» «undefBvAt» «undefFR» «undefSS» «undefTLBL» «undefTTWS»
  «unkAD» «unkBits» «unkTTW»)
end IsaWitness.Std.Translate.Proof.FrameOk

namespace IsaWitness.Std.Translate.Proof.FrameUpd
export IsaWitness.Shim.IsaWitness.Std.Translate.Proof.FrameUpd («then_frame»)
end IsaWitness.Std.Translate.Proof.FrameUpd

namespace IsaWitness.Std.Translate.Proof.OkAll
export IsaWitness.Shim.IsaWitness.Std.Translate.Proof.OkAll («bind» «ite» «pure»)
end IsaWitness.Std.Translate.Proof.OkAll

namespace IsaWitness.Std.Translate.Proof.Quiet
export IsaWitness.Shim.IsaWitness.Std.Translate.Proof.Quiet («bind» «boolAt» «bv» «eq»
  «fullAddress» «intAt» «physMemRetStatus» «pick» «pure»)
end IsaWitness.Std.Translate.Proof.Quiet

namespace IsaWitness.Std.Translate.Proof.Runs
export IsaWitness.Shim.IsaWitness.Std.Translate.Proof.Runs («assert» «bind» «frameOk» «ite» «mono»
  «occLabel» «ofEvalTo» «pure» «quiet» «regsQ» «regsRuns»)
end IsaWitness.Std.Translate.Proof.Runs

namespace IsaWitness.Std.Translate.Proof.RunsE
export IsaWitness.Shim.IsaWitness.Std.Translate.Proof.RunsE («bind» «lift» «liftFrame» «map»
  «pure»)
end IsaWitness.Std.Translate.Proof.RunsE

namespace IsaWitness.Std.UserView
export IsaWitness.Shim.IsaWitness.Std.UserView («checkSoftwareStep_off» «execConfig_of_readCfg»
  «fetchWord_physBytes» «fetchWord_translateLane» «generateNS» «ifetchAcc_run» «memReadP_readCfg»
  «okResult_singleton» «projMem_fetch_update» «readCfg_occ» «translate_ok_gp»)
end IsaWitness.Std.UserView

namespace IsaWitness.Std.UserView.Decode.CacheWalk
export IsaWitness.Shim.IsaWitness.Std.UserView.Decode.CacheWalk («decodeTable_level»
  «initialWalk_level» «nextLeaf64_level» «nextTable64_level» «permission_fault_fields»
  «physRead_noFault» «physWrite_noFault» «startLevel_bound»)
end IsaWitness.Std.UserView.Decode.CacheWalk

namespace IsaWitness.Std.UserView.Decode.CacheWalk.OkAt
export IsaWitness.Shim.IsaWitness.Std.UserView.Decode.CacheWalk.OkAt («bind» «ofRuns» «pure»
  «skip»)
end IsaWitness.Std.UserView.Decode.CacheWalk.OkAt

namespace IsaWitness.Std.UserView.Decode.CacheWalk.OkE
export IsaWitness.Shim.IsaWitness.Std.UserView.Decode.CacheWalk.OkE («bind» «ite» «lift» «map»
  «ofRunsE» «pure» «returned» «run» «skip» «until» «untilPost»)
end IsaWitness.Std.UserView.Decode.CacheWalk.OkE

namespace IsaWitness.Std.VectorEnable
export IsaWitness.Shim.IsaWitness.Std.VectorEnable («askEnabled_run» «el0Mode_run»
  «isOriginalSVEEnabled_run»)
end IsaWitness.Std.VectorEnable

namespace IsaWitness.Std.VectorHalves
export IsaWitness.Shim.IsaWitness.Std.VectorHalves («getWrite»)
end IsaWitness.Std.VectorHalves

namespace IsaWitness.Std.VectorResult
export IsaWitness.Shim.IsaWitness.Std.VectorResult («result_run»)
end IsaWitness.Std.VectorResult
export IsaWitness.Shim.IsaWitness.Std.UserView.FetchCongr («cfgAt_Btype» «cfgAt_Step» «cfgAt_Igp»
    «keep_AArch64_S1Enabled» «keep_CurrentSecurityState» «keep_AArch64_GenerateDebugExceptions»
    «keep_HaltOnBreakpointOrWatchpoint»)
