module
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Open
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.ForStep
public import IsaWitness.ModelIface.Arch.Census.C27bSelect
import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S05P00
public import IsaWitness.ModelIface.Arch.Debug.Internal.Config
public import IsaWitness.ModelIface.Arch.Debug.Internal.OffStmt
public import IsaWitness.ModelIface.Arch.Exception.Ec
public import IsaWitness.ModelIface.Arch.Exception.Feat
public import IsaWitness.ModelIface.Arch.Exception.Internal.Catch
public import IsaWitness.ModelIface.Arch.Exception.Internal.CatchSplit
public import IsaWitness.ModelIface.Arch.Exception.Internal.Drive
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryCuts
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryIesbControl
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryIesbSuffix
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryProfileOwner
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryRestore
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntrySError
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntrySecurityState
public import IsaWitness.ModelIface.Arch.Exception.Internal.Frames.CacheWalkFaultFlow
public import IsaWitness.ModelIface.Arch.Exception.Internal.Frames.CacheWalkFaultLeaves
public import IsaWitness.ModelIface.Arch.Exception.Internal.Head5
public import IsaWitness.ModelIface.Arch.Exception.Internal.IntHook
public import IsaWitness.ModelIface.Arch.Exception.Internal.Irq
public import IsaWitness.ModelIface.Arch.Exception.Internal.Obs
public import IsaWitness.ModelIface.Arch.Exception.Internal.Only
public import IsaWitness.ModelIface.Arch.Exception.Internal.Post5Split
public import IsaWitness.ModelIface.Arch.Exception.Internal.PreEq
public import IsaWitness.ModelIface.Arch.Exception.Internal.RestoreAlg
public import IsaWitness.ModelIface.Arch.Exception.Internal.RestoreCompose
public import IsaWitness.ModelIface.Arch.Exception.Internal.Run
public import IsaWitness.ModelIface.Arch.Exception.Internal.Seg
public import IsaWitness.ModelIface.Arch.Exception.Internal.Seg4Split
public import IsaWitness.ModelIface.Arch.Exception.Internal.Seg5Eq
public import IsaWitness.ModelIface.Arch.Exception.Internal.Spsr
public import IsaWitness.ModelIface.Arch.Exception.Internal.Svc
public import IsaWitness.ModelIface.Arch.Exception.Internal.Trace
public import IsaWitness.ModelIface.Arch.Exception.Internal.UndefEntry
public import IsaWitness.ModelIface.Arch.Exception.Internal.Vo
public import IsaWitness.ModelIface.Arch.Exception.Internal.Walk
public import IsaWitness.ModelIface.Arch.Exception.LowerSecurity
public import IsaWitness.ModelIface.Arch.Fetch.FetchLocal
public import IsaWitness.ModelIface.Arch.Fetch.V22
public import IsaWitness.ModelIface.Arch.Memory.Internal.ExclusiveMonitor
public import IsaWitness.ModelIface.Arch.Memory.Internal.MpamIFetch
public import IsaWitness.ModelIface.Arch.Shadow.DebugLimit
public import IsaWitness.ModelIface.Arch.Translate.Internal.Det
public import IsaWitness.ModelIface.Arch.Translate.Internal.Draws
public import IsaWitness.ModelIface.Arch.Translate.Internal.Endian
public import IsaWitness.ModelIface.Arch.Translate.Internal.Facts
public import IsaWitness.ModelIface.Arch.Translate.Internal.PropsWalk
public import IsaWitness.ModelIface.Arch.Translate.Internal.Run
public import IsaWitness.ModelIface.Arch.Translate.Internal.Wf
public import IsaWitness.ModelIface.Arch.Translate.Proof.FetchPhysical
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
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.RestoreCompose
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.RestoreComposeMono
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
public import IsaWitness.ModelIface.Arch.LoadStore.Pair
public import IsaWitness.ModelIface.Arch.Memory.Internal.StoreCross
public import IsaWitness.ModelIface.Arch.Memory.Internal.StoreLocal
public import IsaWitness.ModelIface.Arch.Memory.Internal.StorePair
public import IsaWitness.ModelIface.Arch.Memory.Internal.UserSysFootprint.DcZva
public import IsaWitness.ModelIface.Arch.Memory.Internal.Atomic
public import IsaWitness.ModelIface.Arch.Memory.Internal.ExclusivePayload
public import IsaWitness.ModelIface.Arch.Memory.Internal.LoadRead2
public import IsaWitness.ModelIface.Arch.Memory.Internal.LoadSingle
public import IsaWitness.ModelIface.Arch.Memory.Internal.MemReadCross
public import IsaWitness.ModelIface.Arch.Memory.Internal.MemReadPair
public import IsaWitness.ModelIface.Arch.Memory.Internal.PlanLocality
public import IsaWitness.ModelIface.Arch.Memory.Internal.ReadPlanCore
public import IsaWitness.ModelIface.Arch.Memory.Internal.StoreOrd
public import IsaWitness.ModelIface.Arch.Memory.Internal.StorePairU
public import IsaWitness.ModelIface.Arch.Memory.Internal.StoreProof
public import IsaWitness.ModelIface.Arch.Memory.Internal.StoreUnaligned
public import IsaWitness.ModelIface.Core.Interface.ModelFactsAdd.PairReads
public import IsaWitness.ModelIface.Arch.Fetch.FetchControl
public import IsaWitness.ModelIface.Arch.Fetch.FetchTransport
public import IsaWitness.ModelIface.Arch.Fetch.FetchWord
public import IsaWitness.ModelIface.Arch.Translate.Internal.L2.AFDB
public import IsaWitness.ModelIface.Arch.Translate.Internal.L2.Pre
public import IsaWitness.ModelIface.Arch.Translate.Internal.L2.Tail
public import IsaWitness.ModelIface.Arch.Translate.Internal.L2.TopFrame
public import IsaWitness.ModelIface.Arch.Translate.Internal.WpDet
public import IsaWitness.ModelIface.Arch.Translate.Internal.IgpCongr.OpenInst
public import IsaWitness.ModelIface.Arch.Exception.Internal.TranslateFault
public import IsaWitness.ModelIface.Arch.Exception.BranchTargetEntry
public import IsaWitness.ModelIface.Arch.Exception.EntryAbortRoute
public import IsaWitness.ModelIface.Arch.Exception.Internal.AbortHandoff
public import IsaWitness.ModelIface.Arch.Exception.Internal.AbortTarget
public import IsaWitness.ModelIface.Arch.Exception.Internal.DataAbortRecord
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryCatchRuns
public import IsaWitness.ModelIface.Arch.Exception.AbortEntryLevel
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryIesbObserved
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryInterruptLevel
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryInterruptRoutes
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryLiveness
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryReportRuns
public import IsaWitness.ModelIface.Arch.Exception.Internal.IntHookEl0
public import IsaWitness.ModelIface.Arch.SysTableRows
public import IsaWitness.ModelIface.Arch.Translate.Internal.L2.Igp
public import IsaWitness.ModelIface.Arch.Translate.Internal.L2.Loop
public import IsaWitness.ModelIface.Arch.Translate.Internal.L2.S1Top
public import IsaWitness.ModelIface.Arch.Translate.Internal.L2.TopAddr
public import IsaWitness.ModelIface.Arch.Translate.Internal.L2.TopFull
public section
/-!
# IsaWitness.ModelIface.Arch.Export.ArchFacts

[X], D617; GENERATED by `tools/modeliface_model/gen_archfacts.py`. Release uses these instances to
discharge the `ModelFacts.*` hypotheses of Arch and Step.
-/

-- (l4-fidelity, D821) own namespace: the anonymous instances here and in Core.Export.ModelFacts
-- were both auto-named `instFacts_N` at the root, so Release could not import both.
namespace IsaWitness.Export.ArchFacts

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] :
IsaWitness.ModelIface.Arch.ArchFacts.Census.C27bSelect.Facts where
  modelSelectStep_eq := @IsaWitness.Std.Census.modelSelectStep_eq hMF
  modelSelector_eq := @IsaWitness.Std.Census.modelSelector_eq hMF

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] :
IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts where
  edeccr_answers := @IsaWitness.Std.Debug.edeccr_answers hMF
  edscrHaltFields := @IsaWitness.Std.Debug.edscrHaltFields hMF
  edscr_answers := @IsaWitness.Std.Debug.edscr_answers hMF

open IsaWitness.ModelIface.Arch.ArchFacts.Open.Debug.Internal.Off.Pmu in
instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hO : Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts where
  cycleAmbient_pairwise := @Facts.cycleAmbient_pairwise hMF hO
  pmu_quiet := @Facts.pmu_quiet hMF hO

open IsaWitness.ModelIface.Arch.ArchFacts.Open.Debug.Internal.Off.SpePost in
instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hO : Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.SpePost.Facts where
  speHooks_off := @Facts.speHooks_off hMF hO
  spePost_idle_run := @Facts.spePost_idle_run hMF hO

open IsaWitness.ModelIface.Arch.ArchFacts.Open.Debug.Internal.Off.SpePre in
instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hO : Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.SpePre.Facts where
  spePre_quiet := @Facts.spePre_quiet hMF hO

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] :
IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.OffStmt.Facts where
  UserCtx_of_ready := @IsaWitness.Std.Debug.UserCtx.of_ready hMF

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Exception.AbortEntryLevel.Facts where
  abort_elevated := IsaWitness.Std.Exception.abort_elevated

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Exception.BranchTargetEntry.Facts where
  branchTargetException_handoff := IsaWitness.Std.Exception.branchTargetException_handoff
  branchTargetException_handoff_with_record :=
      IsaWitness.Std.Exception.branchTargetException_handoff_with_record

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] :
IsaWitness.ModelIface.Arch.ArchFacts.Exception.Ec.Facts where
  exceptionClassLowerV2 := @IsaWitness.Std.Exception.exceptionClassLowerV2 hMF

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Exception.EntryAbortRoute.Facts where
  instructionAbortRoute_agrees := IsaWitness.Std.Exception.instructionAbortRoute_agrees
  instructionAbortRoute_lead := IsaWitness.Std.Exception.instructionAbortRoute_lead
  instructionAbortSyndrome_fields := IsaWitness.Std.Exception.instructionAbortSyndrome_fields

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] :
IsaWitness.ModelIface.Arch.ArchFacts.Exception.Feat.Facts where
  isFeatureImplemented_query := @IsaWitness.Std.Exception.isFeatureImplemented_query hMF
  isFeatureImplemented_run := @IsaWitness.Std.Exception.isFeatureImplemented_run hMF
  usingAArch32_false := @IsaWitness.Std.Exception.usingAArch32_false hMF

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortHandoff.Facts.Part0 where
  keeps_absyn := IsaWitness.Std.Exception.keeps_absyn
  keeps_of_run := IsaWitness.Std.Exception.keeps_of_run
  rq_dfault := IsaWitness.Std.Exception.rq_dfault
  rq_el2Enabled := IsaWitness.Std.Exception.rq_el2Enabled
  rq_feature := IsaWitness.Std.Exception.rq_feature
  rq_isDebugException := IsaWitness.Std.Exception.rq_isDebugException
  rq_isExternalAbort := IsaWitness.Std.Exception.rq_isExternalAbort
  rq_isSecondStage := IsaWitness.Std.Exception.rq_isSecondStage
  rq_rme := IsaWitness.Std.Exception.rq_rme
  userCtx_congr := IsaWitness.Std.Exception.userCtx_congr

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortHandoff.Facts.Part1 where
  el2Enabled_congr := IsaWitness.Std.Exception.el2Enabled_congr

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortTarget.Facts where
  abortTarget_el2 := IsaWitness.Std.Exception.abortTarget_el2
  abort_handoff_target := IsaWitness.Std.Exception.abort_handoff_target

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] :
IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Catch.Facts where
  upd_full32 := @IsaWitness.Std.Exception.upd_full32 hMF
  zb32 := @IsaWitness.Std.Exception.zb32 hMF

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] :
IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.CatchSplit.Facts where
  catch_split := @IsaWitness.Std.Exception.catch_split hMF

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.DataAbortRecord.Facts where
  dataAbort_handoff_with_record := IsaWitness.Std.Exception.dataAbort_handoff_with_record

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] :
IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Drive.Facts where
  keeps_occ_draw := @IsaWitness.Std.Exception.Drive.keeps_occ_draw hMF
  keeps_pure := @IsaWitness.Std.Exception.Drive.keeps_pure hMF

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryCatchRuns.Facts where
  haltingAllowed_ok := IsaWitness.Std.Exception.haltingAllowed_ok
  securityAtEL_noRme_ok := IsaWitness.Std.Exception.securityAtEL_noRme_ok

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] :
IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryCuts.Facts where
  takeException_cuts := @IsaWitness.Std.Exception.takeException_cuts hMF

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] :
IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryIesbControl.Facts where
  afterSync_quiet := @IsaWitness.Std.Exception.Iesb.afterSync_quiet hMF
  takeException_runs_plan := @IsaWitness.Std.Exception.Iesb.takeException_runs_plan hMF

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] :
IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryIesbObserved.Facts where
  takeException_observed := IsaWitness.Std.Exception.Iesb.takeException_observed

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] :
IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryIesbSuffix.Facts where
  seg2_normalize_sync := @IsaWitness.Std.Exception.Iesb.seg2_normalize_sync hMF

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryInterruptLevel.Facts where
  elevated_bind := IsaWitness.Std.Exception.elevated_bind
  elevated_ite := IsaWitness.Std.Exception.elevated_ite
  elevated_terminal := IsaWitness.Std.Exception.elevated_terminal
  ordinaryInterrupt_elevated := IsaWitness.Std.Exception.ordinaryInterrupt_elevated
  pollRoute_aarch32 := IsaWitness.Std.Exception.pollRoute_aarch32
  pollRoute_addr := IsaWitness.Std.Exception.pollRoute_addr
  pollRoute_assert := IsaWitness.Std.Exception.pollRoute_assert
  pollRoute_el2Enabled := IsaWitness.Std.Exception.pollRoute_el2Enabled
  pollRoute_occ := IsaWitness.Std.Exception.pollRoute_occ
  pollRoute_syndrome := IsaWitness.Std.Exception.pollRoute_syndrome
  prefix_bind := IsaWitness.Std.Exception.prefix_bind
  prefix_ite := IsaWitness.Std.Exception.prefix_ite
  prefix_ok := IsaWitness.Std.Exception.prefix_ok
  prefix_pure := IsaWitness.Std.Exception.prefix_pure
  prefix_read := IsaWitness.Std.Exception.prefix_read
  ready_same := IsaWitness.Std.Exception.ready_same

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryInterruptRoutes.Facts where
  EntryLivenessConfig_congr := IsaWitness.Std.Exception.EntryLivenessConfig.congr
  ordinaryInterruptCaller_fiq := IsaWitness.Std.Exception.ordinaryInterruptCaller_fiq
  ordinaryInterruptCaller_irq := IsaWitness.Std.Exception.ordinaryInterruptCaller_irq
  ordinaryInterruptCaller_serror := IsaWitness.Std.Exception.ordinaryInterruptCaller_serror
  ordinaryInterrupt_taken := IsaWitness.Std.Exception.ordinaryInterrupt_taken

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryLiveness.Facts where
  EntryLivenessConfig_intro := IsaWitness.Std.Exception.EntryLivenessConfig.intro
  EntryLivenessRecord_intro := IsaWitness.Std.Exception.EntryLivenessRecord.intro
  entryLivenessKind_iff := IsaWitness.Std.Exception.entryLivenessKind_iff
  takeException_el0_taken := IsaWitness.Std.Exception.takeException_el0_taken

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] :
IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryProfileOwner.Facts where
  elUsingAArch32_regs := @IsaWitness.Std.Exception.Iesb.elUsingAArch32_regs hMF

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryReportRuns.Facts where
  entryReportReadsLength_iff := IsaWitness.Std.Exception.entryReportReadsLength_iff

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] :
IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryRestore.Facts where
  restore_copy_mem := @IsaWitness.Std.Exception.restore_copy_mem hMF

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] :
IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntrySError.Facts where
  serror_preserves_of_a64 := @IsaWitness.Std.Exception.Iesb.serror_preserves_of_a64 hMF

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] :
IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntrySecurityState.Facts where
  currentSecurity_regs := @IsaWitness.Std.Exception.Iesb.currentSecurity_regs hMF

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] :
IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Frames.CacheWalkFaultFlow.Facts where
  OkAt_bind := @IsaWitness.Std.UserView.Decode.CacheWalk.OkAt.bind hMF
  OkAt_ofRuns := @IsaWitness.Std.UserView.Decode.CacheWalk.OkAt.ofRuns hMF
  OkAt_pure := @IsaWitness.Std.UserView.Decode.CacheWalk.OkAt.pure hMF
  OkAt_skip := @IsaWitness.Std.UserView.Decode.CacheWalk.OkAt.skip hMF
  OkE_bind := @IsaWitness.Std.UserView.Decode.CacheWalk.OkE.bind hMF
  OkE_ite := @IsaWitness.Std.UserView.Decode.CacheWalk.OkE.ite hMF
  OkE_lift := @IsaWitness.Std.UserView.Decode.CacheWalk.OkE.lift hMF
  OkE_map := @IsaWitness.Std.UserView.Decode.CacheWalk.OkE.map hMF
  OkE_ofRunsE := @IsaWitness.Std.UserView.Decode.CacheWalk.OkE.ofRunsE hMF
  OkE_pure := @IsaWitness.Std.UserView.Decode.CacheWalk.OkE.pure hMF
  OkE_returned := @IsaWitness.Std.UserView.Decode.CacheWalk.OkE.returned hMF
  OkE_run := @IsaWitness.Std.UserView.Decode.CacheWalk.OkE.run hMF
  OkE_skip := @IsaWitness.Std.UserView.Decode.CacheWalk.OkE.skip hMF
  OkE_until := @IsaWitness.Std.UserView.Decode.CacheWalk.OkE.until hMF
  OkE_untilPost := @IsaWitness.Std.UserView.Decode.CacheWalk.OkE.untilPost hMF

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] :
IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Frames.CacheWalkFaultLeaves.Facts.Part0
where
  decodeTable_level := @IsaWitness.Std.UserView.Decode.CacheWalk.decodeTable_level hMF
  initialWalk_level := @IsaWitness.Std.UserView.Decode.CacheWalk.initialWalk_level hMF
  nextLeaf64_level := @IsaWitness.Std.UserView.Decode.CacheWalk.nextLeaf64_level hMF
  nextTable64_level := @IsaWitness.Std.UserView.Decode.CacheWalk.nextTable64_level hMF
  physRead_noFault := @IsaWitness.Std.UserView.Decode.CacheWalk.physRead_noFault hMF
  physWrite_noFault := @IsaWitness.Std.UserView.Decode.CacheWalk.physWrite_noFault hMF
  startLevel_bound := @IsaWitness.Std.UserView.Decode.CacheWalk.startLevel_bound hMF

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] :
IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Frames.CacheWalkFaultLeaves.Facts.Part1
where
  permission_fault_fields := @IsaWitness.Std.UserView.Decode.CacheWalk.permission_fault_fields hMF

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] :
IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Head5.Facts where
  bind_ok := @IsaWitness.Std.Exception.bind_ok hMF

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] :
IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.IntHook.Facts where
  draw_keeps := @IsaWitness.Std.Exception.draw_keeps hMF
  leadFrom_bind := @IsaWitness.Std.Exception.leadFrom_bind hMF
  leadFrom_bindv := @IsaWitness.Std.Exception.leadFrom_bindv hMF
  leadFrom_refl := @IsaWitness.Std.Exception.leadFrom_refl hMF

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.IntHookEl0.Facts where
  interruptHook_el0 := IsaWitness.Std.Exception.IntHookEl0.interruptHook_el0
  keeps_of_rframe := IsaWitness.Std.Exception.IntHookEl0.keeps_of_rframe
  pendPhys_rframe := IsaWitness.Std.Exception.IntHookEl0.pendPhys_rframe

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] :
IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Irq.Facts where
  hcr_tge_beq := @IsaWitness.Std.Exception.hcr_tge_beq hMF

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] :
IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Obs.Facts where
  bind_error := @IsaWitness.Std.Exception.bind_error hMF

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] :
IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Only.Facts where
  query_feat := @IsaWitness.Std.Exception.query_feat hMF
  usingAArch32_nrw0 := @IsaWitness.Std.Exception.usingAArch32_nrw0 hMF

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] :
IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Post5Split.Facts where
  post5_split := @IsaWitness.Std.Exception.post5_split hMF

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] :
IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.PreEq.Facts where
  ite_bind_eq := @IsaWitness.Std.Exception.ite_bind_eq hMF

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] :
IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts where
  restore_cons := @IsaWitness.Std.Exception.restore_cons hMF
  restore_restore := @IsaWitness.Std.Exception.restore_restore hMF
  restore_self := @IsaWitness.Std.Exception.restore_self hMF

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] :
IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts where
  restore_append := @IsaWitness.Std.Exception.restore_append hMF
  restore_perm := @IsaWitness.Std.Exception.restore_perm hMF

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] :
IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts where
  restore_trans := @IsaWitness.Std.Exception.restore_trans hMF
  restore_frame_mono := @IsaWitness.Std.Exception.restore_frame_mono hMF

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] :
IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Run.Facts where
  edscr_read_run := @IsaWitness.Std.Exception.edscr_read_run hMF
  halted_run := @IsaWitness.Std.Exception.halted_run hMF
  haveEL_run := @IsaWitness.Std.Exception.haveEL_run hMF

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] :
IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Seg.Facts where
  takeTail_unfold := @IsaWitness.Std.Exception.takeTail_unfold hMF

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] :
IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Seg4Split.Facts where
  seg4_split := @IsaWitness.Std.Exception.seg4_split hMF

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] :
IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Seg5Eq.Facts where
  seg5_split := @IsaWitness.Std.Exception.seg5_split hMF

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] :
IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Spsr.Facts where
  seg3_spsr := @IsaWitness.Std.Exception.seg3_spsr hMF

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] :
IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Svc.Facts where
  excSyndrome_keeps := @IsaWitness.Std.Exception.excSyndrome_keeps hMF
  lead_bindv := @IsaWitness.Std.Exception.lead_bindv hMF
  lead_refl := @IsaWitness.Std.Exception.lead_refl hMF
  nextInstrAddr_keeps := @IsaWitness.Std.Exception.nextInstrAddr_keeps hMF
  thisInstrLength_keeps := @IsaWitness.Std.Exception.thisInstrLength_keeps hMF

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] :
IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Trace.Facts where
  bind_user := @IsaWitness.Std.Exception.bind_user hMF

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hIgp : IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
    [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.TranslateFault.Facts where
  translateAddress_with_fault_shape :=
    @IsaWitness.Std.Exception.translateAddress_with_fault_shape hMF hIgp hPR

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] :
IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.UndefEntry.Facts where
  undefEntry := @IsaWitness.Std.Exception.undefEntry hMF
  undefTarget_el2 := @IsaWitness.Std.Exception.undefTarget_el2 hMF
  undefTarget_eq := @IsaWitness.Std.Exception.undefTarget_eq hMF

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] :
IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Vo.Facts where
  seg2_vo := @IsaWitness.Std.Exception.seg2_vo hMF

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] :
IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Walk.Facts where
  kr := @IsaWitness.Std.Exception.kr hMF
  lr := @IsaWitness.Std.Exception.lr hMF
  lr_ex := @IsaWitness.Std.Exception.lr_ex hMF
  lr_keep := @IsaWitness.Std.Exception.lr_keep hMF
  rq_read_hcr := @IsaWitness.Std.Exception.rq_read_hcr hMF
  rq_read_pstate := @IsaWitness.Std.Exception.rq_read_pstate hMF

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] :
IsaWitness.ModelIface.Arch.ArchFacts.Exception.LowerSecurity.Facts where
  elUsingA64 := @IsaWitness.Std.Exception.elUsingA64 hMF
  securityLowerNS := @IsaWitness.Std.Exception.securityLowerNS hMF

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts where
  checkSoftwareStep_off := @IsaWitness.Std.UserView.checkSoftwareStep_off hMF hPR
  generateNS := @IsaWitness.Std.UserView.generateNS hMF hPR
  ifetchAcc_run := @IsaWitness.Std.UserView.ifetchAcc_run hMF hPR

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] :
IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchLocal.Facts where
  projMem_fetch_update := @IsaWitness.Std.UserView.projMem_fetch_update hMF

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts where
  cfgAt_ns_eq_of_regs := @IsaWitness.Std.Translate.Proof.cfgAt_ns_eq_of_regs hMF hPR
  cfgAt_regs_only := @IsaWitness.Std.Translate.Proof.cfgAt_regs_only hMF hPR
  cfgAt_some_of_regs := @IsaWitness.Std.Translate.Proof.cfgAt_some_of_regs hMF hPR
  inScope_same_regs_mem := @IsaWitness.Std.Translate.Proof.inScope_same_regs_mem hMF hPR
  scope_nonsecure_eval := @IsaWitness.Std.Translate.Proof.scope_nonsecure_eval hMF hPR
  scope_security := @IsaWitness.Std.Translate.Proof.scope_security hMF hPR

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts where
  fetchWord_physBytes := @IsaWitness.Std.UserView.fetchWord_physBytes hMF hPR
  fetchWord_translateLane := @IsaWitness.Std.UserView.fetchWord_translateLane hMF hPR
  okResult_singleton := @IsaWitness.Std.UserView.okResult_singleton hMF hPR

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] :
IsaWitness.ModelIface.Arch.ArchFacts.Fetch.V22.Facts where
  translate_ok_gp := @IsaWitness.Std.UserView.translate_ok_gp hMF

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.LoadStore.Pair.Facts where
  bigEndian_run := @IsaWitness.Std.LdstKit.bigEndian_run hMF hPR

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [hTranslateInternalL2TopAddr :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
    [hTranslateInternalL2TopFull :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts]
    [hTranslateInternalL2TopFrame :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
    [hTranslateInternalWpDet : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts]
    [hTranslateInternalL2Loop :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts]
    [hTranslateInternalL2Pre : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts]
    [hTranslateInternalL2AFDB :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts]
    [hTranslateInternalL2Igp : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts]
    [hTranslateInternalL2S1Top :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts]
    [hTranslateInternalL2Tail :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts]
    [hFetchFetchTransport : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [hFetchFetchControl : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
    [hFetchFetchWord : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.Atomic.Facts where
  bigEndFalse := IsaWitness.Std.Mem.Store.Atomic.bigEndFalse
  castWord := IsaWitness.Std.Mem.Store.Atomic.castWord
  dataAfterRead := IsaWitness.Std.Mem.Store.Atomic.dataAfterRead
  dataRead := IsaWitness.Std.Mem.Store.Atomic.dataRead
  deadWord := IsaWitness.Std.Mem.Store.Atomic.deadWord
  modelResultMatcher := IsaWitness.Std.Mem.Store.Atomic.modelResultMatcher
  narrowWord := IsaWitness.Std.Mem.Store.Atomic.narrowWord

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] :
IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.ExclusiveMonitor.Facts where
  exclusiveMonitorsPass_run := @IsaWitness.Std.Mem.ExclusiveMonitor.exclusiveMonitorsPass_run hMF
  passAt_run := @IsaWitness.Std.Mem.ExclusiveMonitor.passAt_run hMF
  setExclusiveMonitors_run := @IsaWitness.Std.Mem.ExclusiveMonitor.setExclusiveMonitors_run hMF

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [hTranslateInternalL2TopAddr :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
    [hTranslateInternalL2TopFull :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts]
    [hTranslateInternalL2TopFrame :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
    [hTranslateInternalWpDet : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts]
    [hTranslateInternalL2Loop :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts]
    [hTranslateInternalL2Pre : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts]
    [hTranslateInternalL2AFDB :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts]
    [hTranslateInternalL2Igp : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts]
    [hTranslateInternalL2S1Top :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts]
    [hTranslateInternalL2Tail :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts]
    [hFetchFetchTransport : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [hFetchFetchControl : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
    [hFetchFetchWord : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.ExclusivePayload.Facts where
  alignedGprReadCall := IsaWitness.Std.Mem.Store.alignedGprReadCall

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [hTranslateInternalL2TopAddr :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
    [hTranslateInternalL2TopFull :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts]
    [hTranslateInternalL2TopFrame :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
    [hTranslateInternalWpDet : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts]
    [hTranslateInternalL2Loop :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts]
    [hTranslateInternalL2Pre : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts]
    [hTranslateInternalL2AFDB :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts]
    [hTranslateInternalL2Igp : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts]
    [hTranslateInternalL2S1Top :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts]
    [hTranslateInternalL2Tail :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts]
    [hFetchFetchTransport : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [hFetchFetchControl : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
    [hFetchFetchWord : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.LoadRead2.Facts where
  memRead2_quantitySingle_run := IsaWitness.Std.Mem.Store.memRead2_quantitySingle_run

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [hTranslateInternalL2TopAddr :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
    [hTranslateInternalL2TopFull :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts]
    [hTranslateInternalL2TopFrame :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
    [hTranslateInternalWpDet : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts]
    [hTranslateInternalL2Loop :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts]
    [hTranslateInternalL2Pre : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts]
    [hTranslateInternalL2AFDB :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts]
    [hTranslateInternalL2Igp : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts]
    [hTranslateInternalL2S1Top :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts]
    [hTranslateInternalL2Tail :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts]
    [hFetchFetchTransport : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [hFetchFetchControl : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
    [hFetchFetchWord : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.LoadSingle.Facts where
  readSingleChunk_run := IsaWitness.Std.Mem.Store.readSingleChunk_run
  transferRead_eq := IsaWitness.Std.Mem.Store.transferRead_eq
  transferRead_run := IsaWitness.Std.Mem.Store.transferRead_run

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [hTranslateInternalL2TopAddr :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
    [hTranslateInternalL2TopFull :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts]
    [hTranslateInternalL2TopFrame :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
    [hTranslateInternalWpDet : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts]
    [hTranslateInternalL2Loop :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts]
    [hTranslateInternalL2Pre : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts]
    [hTranslateInternalL2AFDB :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts]
    [hTranslateInternalL2Igp : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts]
    [hTranslateInternalL2S1Top :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts]
    [hTranslateInternalL2Tail :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts]
    [hFetchFetchTransport : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [hFetchFetchControl : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
    [hFetchFetchWord : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.MemReadCross.Facts where
  DataLoadAcc_be := IsaWitness.Std.Mem.Store.DataLoadAcc.be
  unalignedFaultsL_run := IsaWitness.Std.Mem.Store.unalignedFaultsL_run

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [hTranslateInternalL2TopAddr :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
    [hTranslateInternalL2TopFull :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts]
    [hTranslateInternalL2TopFrame :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
    [hTranslateInternalWpDet : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts]
    [hTranslateInternalL2Loop :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts]
    [hTranslateInternalL2Pre : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts]
    [hTranslateInternalL2AFDB :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts]
    [hTranslateInternalL2Igp : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts]
    [hTranslateInternalL2S1Top :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts]
    [hTranslateInternalL2Tail :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts]
    [hFetchFetchTransport : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [hFetchFetchControl : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
    [hFetchFetchWord : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.MemReadPair.Facts where
  memRead2_quantity_run := IsaWitness.Std.Mem.Store.memRead2_quantity_run
  readAlignGate := IsaWitness.Std.Mem.Store.readAlignGate
  readAlignment := IsaWitness.Std.Mem.Store.readAlignment
  readHalf_eq := IsaWitness.Std.Mem.Store.readHalf_eq
  readSecond_quantity := IsaWitness.Std.Mem.Store.readSecond_quantity
  unalignedDataLoadFaults_run := IsaWitness.Std.Mem.Store.unalignedDataLoadFaults_run

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] :
IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.MpamIFetch.Facts where
  genMpamIFetch_run := @IsaWitness.Std.Mem.genMpamIFetch_run hMF

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [hTranslateInternalL2TopAddr :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
    [hTranslateInternalL2TopFull :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts]
    [hTranslateInternalL2TopFrame :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
    [hTranslateInternalWpDet : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts]
    [hTranslateInternalL2Loop :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts]
    [hTranslateInternalL2Pre : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts]
    [hTranslateInternalL2AFDB :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts]
    [hTranslateInternalL2Igp : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts]
    [hTranslateInternalL2S1Top :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts]
    [hTranslateInternalL2Tail :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts]
    [hFetchFetchTransport : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [hFetchFetchControl : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
    [hFetchFetchWord : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.PlanLocality.Facts where
  planUpd_outside_leaves := IsaWitness.Std.Mem.Store.planUpd_outside_leaves

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [hTranslateInternalL2TopAddr :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
    [hTranslateInternalL2TopFull :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts]
    [hTranslateInternalL2TopFrame :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
    [hTranslateInternalWpDet : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts]
    [hTranslateInternalL2Loop :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts]
    [hTranslateInternalL2Pre : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts]
    [hTranslateInternalL2AFDB :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts]
    [hTranslateInternalL2Igp : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts]
    [hTranslateInternalL2S1Top :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts]
    [hTranslateInternalL2Tail :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts]
    [hFetchFetchTransport : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [hFetchFetchControl : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
    [hFetchFetchWord : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.ReadPlanCore.Facts where
  readPlan_entry := IsaWitness.Std.Mem.Store.readPlan_entry
  readPlan_entry_mem := IsaWitness.Std.Mem.Store.readPlan_entry_mem
  readPlan_length := IsaWitness.Std.Mem.Store.readPlan_length

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [hTranslateInternalL2TopAddr :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
    [hTranslateInternalL2TopFull :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts]
    [hTranslateInternalL2TopFrame :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
    [hTranslateInternalWpDet : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts]
    [hTranslateInternalL2Loop :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts]
    [hTranslateInternalL2Pre : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts]
    [hTranslateInternalL2AFDB :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts]
    [hTranslateInternalL2Igp : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts]
    [hTranslateInternalL2S1Top :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts]
    [hTranslateInternalL2Tail :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts]
    [hFetchFetchTransport : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [hFetchFetchControl : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
    [hFetchFetchWord : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreCross.Facts where
  devpage2_run := @IsaWitness.Std.Mem.Store.devpage2_run hMF hTranslateInternalL2TopAddr
      hTranslateInternalL2TopFull hTranslateInternalL2TopFrame hTranslateInternalWpDet
      hTranslateInternalL2Loop hTranslateInternalL2Pre hTranslateInternalL2AFDB
      hTranslateInternalL2Igp hTranslateInternalL2S1Top hTranslateInternalL2Tail
      hFetchFetchTransport hFetchFetchControl hFetchFetchWord hPR
  valid_of_okResult := @IsaWitness.Std.Mem.Store.valid_of_okResult hMF hTranslateInternalL2TopAddr
      hTranslateInternalL2TopFull hTranslateInternalL2TopFrame hTranslateInternalWpDet
      hTranslateInternalL2Loop hTranslateInternalL2Pre hTranslateInternalL2AFDB
      hTranslateInternalL2Igp hTranslateInternalL2S1Top hTranslateInternalL2Tail
      hFetchFetchTransport hFetchFetchControl hFetchFetchWord hPR

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [hTranslateInternalL2TopAddr :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
    [hTranslateInternalL2TopFull :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts]
    [hTranslateInternalL2TopFrame :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
    [hTranslateInternalWpDet : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts]
    [hTranslateInternalL2Loop :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts]
    [hTranslateInternalL2Pre : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts]
    [hTranslateInternalL2AFDB :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts]
    [hTranslateInternalL2Igp : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts]
    [hTranslateInternalL2S1Top :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts]
    [hTranslateInternalL2Tail :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts]
    [hFetchFetchTransport : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [hFetchFetchControl : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
    [hFetchFetchWord : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts where
  okResult_update_leaf := @IsaWitness.Std.Mem.Store.okResult_update_leaf hMF
      hTranslateInternalL2TopAddr hTranslateInternalL2TopFull hTranslateInternalL2TopFrame
      hTranslateInternalWpDet hTranslateInternalL2Loop hTranslateInternalL2Pre
      hTranslateInternalL2AFDB hTranslateInternalL2Igp hTranslateInternalL2S1Top
      hTranslateInternalL2Tail hFetchFetchTransport hFetchFetchControl hFetchFetchWord hPR
  reads_acc_irrel := @IsaWitness.Std.Mem.Store.reads_acc_irrel hMF hTranslateInternalL2TopAddr
      hTranslateInternalL2TopFull hTranslateInternalL2TopFrame hTranslateInternalWpDet
      hTranslateInternalL2Loop hTranslateInternalL2Pre hTranslateInternalL2AFDB
      hTranslateInternalL2Igp hTranslateInternalL2S1Top hTranslateInternalL2Tail
      hFetchFetchTransport hFetchFetchControl hFetchFetchWord hPR
  translate_after_updates := @IsaWitness.Std.Mem.Store.translate_after_updates hMF
      hTranslateInternalL2TopAddr hTranslateInternalL2TopFull hTranslateInternalL2TopFrame
      hTranslateInternalWpDet hTranslateInternalL2Loop hTranslateInternalL2Pre
      hTranslateInternalL2AFDB hTranslateInternalL2Igp hTranslateInternalL2S1Top
      hTranslateInternalL2Tail hFetchFetchTransport hFetchFetchControl hFetchFetchWord hPR

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [hTranslateInternalL2TopAddr :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
    [hTranslateInternalL2TopFull :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts]
    [hTranslateInternalL2TopFrame :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
    [hTranslateInternalWpDet : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts]
    [hTranslateInternalL2Loop :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts]
    [hTranslateInternalL2Pre : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts]
    [hTranslateInternalL2AFDB :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts]
    [hTranslateInternalL2Igp : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts]
    [hTranslateInternalL2S1Top :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts]
    [hTranslateInternalL2Tail :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts]
    [hFetchFetchTransport : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [hFetchFetchControl : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
    [hFetchFetchWord : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreOrd.Facts where
  memSet2_alignedTransfer_run := IsaWitness.Std.Mem.Store.memSet2_alignedTransfer_run

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [hTranslateInternalL2TopAddr :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
    [hTranslateInternalL2TopFull :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts]
    [hTranslateInternalL2TopFrame :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
    [hTranslateInternalWpDet : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts]
    [hTranslateInternalL2Loop :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts]
    [hTranslateInternalL2Pre : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts]
    [hTranslateInternalL2AFDB :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts]
    [hTranslateInternalL2Igp : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts]
    [hTranslateInternalL2S1Top :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts]
    [hTranslateInternalL2Tail :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts]
    [hFetchFetchTransport : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [hFetchFetchControl : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
    [hFetchFetchWord : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts where
  FrameOk_undefBV := @IsaWitness.Std.Mem.Store.FrameOk.undefBV hMF hTranslateInternalL2TopAddr
      hTranslateInternalL2TopFull hTranslateInternalL2TopFrame hTranslateInternalWpDet
      hTranslateInternalL2Loop hTranslateInternalL2Pre hTranslateInternalL2AFDB
      hTranslateInternalL2Igp hTranslateInternalL2S1Top hTranslateInternalL2Tail
      hFetchFetchTransport hFetchFetchControl hFetchFetchWord hPR
  addInt_natCast := @IsaWitness.Std.Mem.Store.addInt_natCast hMF hTranslateInternalL2TopAddr
      hTranslateInternalL2TopFull hTranslateInternalL2TopFrame hTranslateInternalWpDet
      hTranslateInternalL2Loop hTranslateInternalL2Pre hTranslateInternalL2AFDB
      hTranslateInternalL2Igp hTranslateInternalL2S1Top hTranslateInternalL2Tail
      hFetchFetchTransport hFetchFetchControl hFetchFetchWord hPR
  applyUpdate_isSome := @IsaWitness.Std.Mem.Store.applyUpdate_isSome hMF hTranslateInternalL2TopAddr
      hTranslateInternalL2TopFull hTranslateInternalL2TopFrame hTranslateInternalWpDet
      hTranslateInternalL2Loop hTranslateInternalL2Pre hTranslateInternalL2AFDB
      hTranslateInternalL2Igp hTranslateInternalL2S1Top hTranslateInternalL2Tail
      hFetchFetchTransport hFetchFetchControl hFetchFetchWord hPR
  byte_extract := @IsaWitness.Std.Mem.Store.byte_extract hMF hTranslateInternalL2TopAddr
      hTranslateInternalL2TopFull hTranslateInternalL2TopFrame hTranslateInternalWpDet
      hTranslateInternalL2Loop hTranslateInternalL2Pre hTranslateInternalL2AFDB
      hTranslateInternalL2Igp hTranslateInternalL2S1Top hTranslateInternalL2Tail
      hFetchFetchTransport hFetchFetchControl hFetchFetchWord hPR
  inQuantity16_of := @IsaWitness.Std.Mem.Store.inQuantity16_of hMF hTranslateInternalL2TopAddr
      hTranslateInternalL2TopFull hTranslateInternalL2TopFrame hTranslateInternalWpDet
      hTranslateInternalL2Loop hTranslateInternalL2Pre hTranslateInternalL2AFDB
      hTranslateInternalL2Igp hTranslateInternalL2S1Top hTranslateInternalL2Tail
      hFetchFetchTransport hFetchFetchControl hFetchFetchWord hPR
  inQuantity16_of_aligned := @IsaWitness.Std.Mem.Store.inQuantity16_of_aligned hMF
      hTranslateInternalL2TopAddr hTranslateInternalL2TopFull hTranslateInternalL2TopFrame
      hTranslateInternalWpDet hTranslateInternalL2Loop hTranslateInternalL2Pre
      hTranslateInternalL2AFDB hTranslateInternalL2Igp hTranslateInternalL2S1Top
      hTranslateInternalL2Tail hFetchFetchTransport hFetchFetchControl hFetchFetchWord hPR
  inScope_transport := @IsaWitness.Std.Mem.Store.inScope_transport hMF hTranslateInternalL2TopAddr
      hTranslateInternalL2TopFull hTranslateInternalL2TopFrame hTranslateInternalWpDet
      hTranslateInternalL2Loop hTranslateInternalL2Pre hTranslateInternalL2AFDB
      hTranslateInternalL2Igp hTranslateInternalL2S1Top hTranslateInternalL2Tail
      hFetchFetchTransport hFetchFetchControl hFetchFetchWord hPR
  memOf_applyUpdate := @IsaWitness.Std.Mem.Store.memOf_applyUpdate hMF hTranslateInternalL2TopAddr
      hTranslateInternalL2TopFull hTranslateInternalL2TopFrame hTranslateInternalWpDet
      hTranslateInternalL2Loop hTranslateInternalL2Pre hTranslateInternalL2AFDB
      hTranslateInternalL2Igp hTranslateInternalL2S1Top hTranslateInternalL2Tail
      hFetchFetchTransport hFetchFetchControl hFetchFetchWord hPR
  memSet2_pairQ_run := @IsaWitness.Std.Mem.Store.memSet2_pairQ_run hMF hTranslateInternalL2TopAddr
      hTranslateInternalL2TopFull hTranslateInternalL2TopFrame hTranslateInternalWpDet
      hTranslateInternalL2Loop hTranslateInternalL2Pre hTranslateInternalL2AFDB
      hTranslateInternalL2Igp hTranslateInternalL2S1Top hTranslateInternalL2Tail
      hFetchFetchTransport hFetchFetchControl hFetchFetchWord hPR
  runVal_regs := @IsaWitness.Std.Mem.Store.runVal_regs hMF hTranslateInternalL2TopAddr
      hTranslateInternalL2TopFull hTranslateInternalL2TopFrame hTranslateInternalWpDet
      hTranslateInternalL2Loop hTranslateInternalL2Pre hTranslateInternalL2AFDB
      hTranslateInternalL2Igp hTranslateInternalL2S1Top hTranslateInternalL2Tail
      hFetchFetchTransport hFetchFetchControl hFetchFetchWord hPR
  storeBytes_eq_range := @IsaWitness.Std.Mem.Store.storeBytes_eq_range hMF
      hTranslateInternalL2TopAddr hTranslateInternalL2TopFull hTranslateInternalL2TopFrame
      hTranslateInternalWpDet hTranslateInternalL2Loop hTranslateInternalL2Pre
      hTranslateInternalL2AFDB hTranslateInternalL2Igp hTranslateInternalL2S1Top
      hTranslateInternalL2Tail hFetchFetchTransport hFetchFetchControl hFetchFetchWord hPR
  storeBytes_getElem?_out := @IsaWitness.Std.Mem.Store.storeBytes_getElem?_out hMF
      hTranslateInternalL2TopAddr hTranslateInternalL2TopFull hTranslateInternalL2TopFrame
      hTranslateInternalWpDet hTranslateInternalL2Loop hTranslateInternalL2Pre
      hTranslateInternalL2AFDB hTranslateInternalL2Igp hTranslateInternalL2S1Top
      hTranslateInternalL2Tail hFetchFetchTransport hFetchFetchControl hFetchFetchWord hPR
  storePair_run := @IsaWitness.Std.Mem.Store.storePair_run hMF hTranslateInternalL2TopAddr
      hTranslateInternalL2TopFull hTranslateInternalL2TopFrame hTranslateInternalWpDet
      hTranslateInternalL2Loop hTranslateInternalL2Pre hTranslateInternalL2AFDB
      hTranslateInternalL2Igp hTranslateInternalL2S1Top hTranslateInternalL2Tail
      hFetchFetchTransport hFetchFetchControl hFetchFetchWord hPR

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [hTranslateInternalL2TopAddr :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
    [hTranslateInternalL2TopFull :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts]
    [hTranslateInternalL2TopFrame :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
    [hTranslateInternalWpDet : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts]
    [hTranslateInternalL2Loop :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts]
    [hTranslateInternalL2Pre : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts]
    [hTranslateInternalL2AFDB :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts]
    [hTranslateInternalL2Igp : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts]
    [hTranslateInternalL2S1Top :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts]
    [hTranslateInternalL2Tail :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts]
    [hFetchFetchTransport : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [hFetchFetchControl : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
    [hFetchFetchWord : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePairU.Facts where
  memSet2_unalignedPairQ_run := @IsaWitness.Std.Mem.Store.memSet2_unalignedPairQ_run hMF
      hTranslateInternalL2TopAddr hTranslateInternalL2TopFull hTranslateInternalL2TopFrame
      hTranslateInternalWpDet hTranslateInternalL2Loop hTranslateInternalL2Pre
      hTranslateInternalL2AFDB hTranslateInternalL2Igp hTranslateInternalL2S1Top
      hTranslateInternalL2Tail hFetchFetchTransport hFetchFetchControl hFetchFetchWord hPR

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [hTranslateInternalL2TopAddr :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
    [hTranslateInternalL2TopFull :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts]
    [hTranslateInternalL2TopFrame :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
    [hTranslateInternalWpDet : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts]
    [hTranslateInternalL2Loop :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts]
    [hTranslateInternalL2Pre : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts]
    [hTranslateInternalL2AFDB :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts]
    [hTranslateInternalL2Igp : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts]
    [hTranslateInternalL2S1Top :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts]
    [hTranslateInternalL2Tail :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts]
    [hFetchFetchTransport : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [hFetchFetchControl : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
    [hFetchFetchWord : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts where
  FrameOk_undefConstraint := @IsaWitness.Std.Mem.Store.FrameOk.undefConstraint hMF
      hTranslateInternalL2TopAddr hTranslateInternalL2TopFull hTranslateInternalL2TopFrame
      hTranslateInternalWpDet hTranslateInternalL2Loop hTranslateInternalL2Pre
      hTranslateInternalL2AFDB hTranslateInternalL2Igp hTranslateInternalL2S1Top
      hTranslateInternalL2Tail hFetchFetchTransport hFetchFetchControl hFetchFetchWord hPR
  FrameOk_undefPMRS := @IsaWitness.Std.Mem.Store.FrameOk.undefPMRS hMF hTranslateInternalL2TopAddr
      hTranslateInternalL2TopFull hTranslateInternalL2TopFrame hTranslateInternalWpDet
      hTranslateInternalL2Loop hTranslateInternalL2Pre hTranslateInternalL2AFDB
      hTranslateInternalL2Igp hTranslateInternalL2S1Top hTranslateInternalL2Tail
      hFetchFetchTransport hFetchFetchControl hFetchFetchWord hPR
  ReadPost_before := @IsaWitness.Std.Mem.Store.ReadPost.before hMF hTranslateInternalL2TopAddr
      hTranslateInternalL2TopFull hTranslateInternalL2TopFrame hTranslateInternalWpDet
      hTranslateInternalL2Loop hTranslateInternalL2Pre hTranslateInternalL2AFDB
      hTranslateInternalL2Igp hTranslateInternalL2S1Top hTranslateInternalL2Tail
      hFetchFetchTransport hFetchFetchControl hFetchFetchWord hPR
  ReadPost_cast := @IsaWitness.Std.Mem.Store.ReadPost.cast hMF hTranslateInternalL2TopAddr
      hTranslateInternalL2TopFull hTranslateInternalL2TopFrame hTranslateInternalWpDet
      hTranslateInternalL2Loop hTranslateInternalL2Pre hTranslateInternalL2AFDB
      hTranslateInternalL2Igp hTranslateInternalL2S1Top hTranslateInternalL2Tail
      hFetchFetchTransport hFetchFetchControl hFetchFetchWord hPR
  Runs_ofOk := @IsaWitness.Std.Mem.Store.Runs.ofOk hMF hTranslateInternalL2TopAddr
      hTranslateInternalL2TopFull hTranslateInternalL2TopFrame hTranslateInternalWpDet
      hTranslateInternalL2Loop hTranslateInternalL2Pre hTranslateInternalL2AFDB
      hTranslateInternalL2Igp hTranslateInternalL2S1Top hTranslateInternalL2Tail
      hFetchFetchTransport hFetchFetchControl hFetchFetchWord hPR
  StoreAcc_be := @IsaWitness.Std.Mem.Store.StoreAcc.be hMF hTranslateInternalL2TopAddr
      hTranslateInternalL2TopFull hTranslateInternalL2TopFrame hTranslateInternalWpDet
      hTranslateInternalL2Loop hTranslateInternalL2Pre hTranslateInternalL2AFDB
      hTranslateInternalL2Igp hTranslateInternalL2S1Top hTranslateInternalL2Tail
      hFetchFetchTransport hFetchFetchControl hFetchFetchWord hPR
  StorePost_before := @IsaWitness.Std.Mem.Store.StorePost.before hMF hTranslateInternalL2TopAddr
      hTranslateInternalL2TopFull hTranslateInternalL2TopFrame hTranslateInternalWpDet
      hTranslateInternalL2Loop hTranslateInternalL2Pre hTranslateInternalL2AFDB
      hTranslateInternalL2Igp hTranslateInternalL2S1Top hTranslateInternalL2Tail
      hFetchFetchTransport hFetchFetchControl hFetchFetchWord hPR
  byte_eq := @IsaWitness.Std.Mem.Store.byte_eq hMF hTranslateInternalL2TopAddr
      hTranslateInternalL2TopFull hTranslateInternalL2TopFrame hTranslateInternalWpDet
      hTranslateInternalL2Loop hTranslateInternalL2Pre hTranslateInternalL2AFDB
      hTranslateInternalL2Igp hTranslateInternalL2S1Top hTranslateInternalL2Tail
      hFetchFetchTransport hFetchFetchControl hFetchFetchWord hPR
  castWidth_eq_cast := @IsaWitness.Std.Mem.Store.castWidth_eq_cast hMF hTranslateInternalL2TopAddr
      hTranslateInternalL2TopFull hTranslateInternalL2TopFrame hTranslateInternalWpDet
      hTranslateInternalL2Loop hTranslateInternalL2Pre hTranslateInternalL2AFDB
      hTranslateInternalL2Igp hTranslateInternalL2S1Top hTranslateInternalL2Tail
      hFetchFetchTransport hFetchFetchControl hFetchFetchWord hPR
  extractLsb'_castWidth := @IsaWitness.Std.Mem.Store.extractLsb'_castWidth hMF
      hTranslateInternalL2TopAddr hTranslateInternalL2TopFull hTranslateInternalL2TopFrame
      hTranslateInternalWpDet hTranslateInternalL2Loop hTranslateInternalL2Pre
      hTranslateInternalL2AFDB hTranslateInternalL2Igp hTranslateInternalL2S1Top
      hTranslateInternalL2Tail hFetchFetchTransport hFetchFetchControl hFetchFetchWord hPR
  frame_bigEndState := @IsaWitness.Std.Mem.Store.frame_bigEndState hMF hTranslateInternalL2TopAddr
      hTranslateInternalL2TopFull hTranslateInternalL2TopFrame hTranslateInternalWpDet
      hTranslateInternalL2Loop hTranslateInternalL2Pre hTranslateInternalL2AFDB
      hTranslateInternalL2Igp hTranslateInternalL2S1Top hTranslateInternalL2Tail
      hFetchFetchTransport hFetchFetchControl hFetchFetchWord hPR
  frame_bump := @IsaWitness.Std.Mem.Store.frame_bump hMF hTranslateInternalL2TopAddr
      hTranslateInternalL2TopFull hTranslateInternalL2TopFrame hTranslateInternalWpDet
      hTranslateInternalL2Loop hTranslateInternalL2Pre hTranslateInternalL2AFDB
      hTranslateInternalL2Igp hTranslateInternalL2S1Top hTranslateInternalL2Tail
      hFetchFetchTransport hFetchFetchControl hFetchFetchWord hPR
  frame_skip := @IsaWitness.Std.Mem.Store.frame_skip hMF hTranslateInternalL2TopAddr
      hTranslateInternalL2TopFull hTranslateInternalL2TopFrame hTranslateInternalWpDet
      hTranslateInternalL2Loop hTranslateInternalL2Pre hTranslateInternalL2AFDB
      hTranslateInternalL2Igp hTranslateInternalL2S1Top hTranslateInternalL2Tail
      hFetchFetchTransport hFetchFetchControl hFetchFetchWord hPR
  isAligned1_of := @IsaWitness.Std.Mem.Store.isAligned1_of hMF hTranslateInternalL2TopAddr
      hTranslateInternalL2TopFull hTranslateInternalL2TopFrame hTranslateInternalWpDet
      hTranslateInternalL2Loop hTranslateInternalL2Pre hTranslateInternalL2AFDB
      hTranslateInternalL2Igp hTranslateInternalL2S1Top hTranslateInternalL2Tail
      hFetchFetchTransport hFetchFetchControl hFetchFetchWord hPR
  physMemWrite_run := @IsaWitness.Std.Mem.Store.physMemWrite_run hMF hTranslateInternalL2TopAddr
      hTranslateInternalL2TopFull hTranslateInternalL2TopFrame hTranslateInternalWpDet
      hTranslateInternalL2Loop hTranslateInternalL2Pre hTranslateInternalL2AFDB
      hTranslateInternalL2Igp hTranslateInternalL2S1Top hTranslateInternalL2Tail
      hFetchFetchTransport hFetchFetchControl hFetchFetchWord hPR
  runs_map := @IsaWitness.Std.Mem.Store.runs_map hMF hTranslateInternalL2TopAddr
      hTranslateInternalL2TopFull hTranslateInternalL2TopFrame hTranslateInternalWpDet
      hTranslateInternalL2Loop hTranslateInternalL2Pre hTranslateInternalL2AFDB
      hTranslateInternalL2Igp hTranslateInternalL2S1Top hTranslateInternalL2Tail
      hFetchFetchTransport hFetchFetchControl hFetchFetchWord hPR
  sailMemWrite_run := @IsaWitness.Std.Mem.Store.sailMemWrite_run hMF hTranslateInternalL2TopAddr
      hTranslateInternalL2TopFull hTranslateInternalL2TopFrame hTranslateInternalWpDet
      hTranslateInternalL2Loop hTranslateInternalL2Pre hTranslateInternalL2AFDB
      hTranslateInternalL2Igp hTranslateInternalL2S1Top hTranslateInternalL2Tail
      hFetchFetchTransport hFetchFetchControl hFetchFetchWord hPR
  slice_ne := @IsaWitness.Std.Mem.Store.slice_ne hMF hTranslateInternalL2TopAddr
      hTranslateInternalL2TopFull hTranslateInternalL2TopFrame hTranslateInternalWpDet
      hTranslateInternalL2Loop hTranslateInternalL2Pre hTranslateInternalL2AFDB
      hTranslateInternalL2Igp hTranslateInternalL2S1Top hTranslateInternalL2Tail
      hFetchFetchTransport hFetchFetchControl hFetchFetchWord hPR
  storeSingle_run := @IsaWitness.Std.Mem.Store.storeSingle_run hMF hTranslateInternalL2TopAddr
      hTranslateInternalL2TopFull hTranslateInternalL2TopFrame hTranslateInternalWpDet
      hTranslateInternalL2Loop hTranslateInternalL2Pre hTranslateInternalL2AFDB
      hTranslateInternalL2Igp hTranslateInternalL2S1Top hTranslateInternalL2Tail
      hFetchFetchTransport hFetchFetchControl hFetchFetchWord hPR

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [hTranslateInternalL2TopAddr :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
    [hTranslateInternalL2TopFull :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts]
    [hTranslateInternalL2TopFrame :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
    [hTranslateInternalWpDet : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts]
    [hTranslateInternalL2Loop :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts]
    [hTranslateInternalL2Pre : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts]
    [hTranslateInternalL2AFDB :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts]
    [hTranslateInternalL2Igp : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts]
    [hTranslateInternalL2S1Top :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts]
    [hTranslateInternalL2Tail :
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts]
    [hFetchFetchTransport : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [hFetchFetchControl : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
    [hFetchFetchWord : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts where
  alignmentEnforced_det := @IsaWitness.Std.Mem.Store.alignmentEnforced_det hMF
      hTranslateInternalL2TopAddr hTranslateInternalL2TopFull hTranslateInternalL2TopFrame
      hTranslateInternalWpDet hTranslateInternalL2Loop hTranslateInternalL2Pre
      hTranslateInternalL2AFDB hTranslateInternalL2Igp hTranslateInternalL2S1Top
      hTranslateInternalL2Tail hFetchFetchTransport hFetchFetchControl hFetchFetchWord hPR
  isAligned1_false := @IsaWitness.Std.Mem.Store.isAligned1_false hMF hTranslateInternalL2TopAddr
      hTranslateInternalL2TopFull hTranslateInternalL2TopFrame hTranslateInternalWpDet
      hTranslateInternalL2Loop hTranslateInternalL2Pre hTranslateInternalL2AFDB
      hTranslateInternalL2Igp hTranslateInternalL2S1Top hTranslateInternalL2Tail
      hFetchFetchTransport hFetchFetchControl hFetchFetchWord hPR
  memSet2_unalignedQ_run := @IsaWitness.Std.Mem.Store.memSet2_unalignedQ_run hMF
      hTranslateInternalL2TopAddr hTranslateInternalL2TopFull hTranslateInternalL2TopFrame
      hTranslateInternalWpDet hTranslateInternalL2Loop hTranslateInternalL2Pre
      hTranslateInternalL2AFDB hTranslateInternalL2Igp hTranslateInternalL2S1Top
      hTranslateInternalL2Tail hFetchFetchTransport hFetchFetchControl hFetchFetchWord hPR
  runs_of_runVal := @IsaWitness.Std.Mem.Store.runs_of_runVal hMF hTranslateInternalL2TopAddr
      hTranslateInternalL2TopFull hTranslateInternalL2TopFrame hTranslateInternalWpDet
      hTranslateInternalL2Loop hTranslateInternalL2Pre hTranslateInternalL2AFDB
      hTranslateInternalL2Igp hTranslateInternalL2S1Top hTranslateInternalL2Tail
      hFetchFetchTransport hFetchFetchControl hFetchFetchWord hPR
  unalignedFaults_run := @IsaWitness.Std.Mem.Store.unalignedFaults_run hMF
      hTranslateInternalL2TopAddr hTranslateInternalL2TopFull hTranslateInternalL2TopFrame
      hTranslateInternalWpDet hTranslateInternalL2Loop hTranslateInternalL2Pre
      hTranslateInternalL2AFDB hTranslateInternalL2Igp hTranslateInternalL2S1Top
      hTranslateInternalL2Tail hFetchFetchTransport hFetchFetchControl hFetchFetchWord hPR

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] :
IsaWitness.ModelIface.Arch.ArchFacts.Shadow.DebugLimit.Facts where
  c27cLimit_debugCountLimit := @IsaWitness.Std.Shadow.c27cLimit_debugCountLimit hMF

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.SysTableRows.Facts where
  xSetSpec := IsaWitness.Std.SysTable.xSetSpec

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] :
IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Det.Facts where
  EvalTo_bind := @IsaWitness.Std.Translate.Proof.EvalTo.bind hMF
  EvalTo_pure := @IsaWitness.Std.Translate.Proof.EvalTo.pure hMF

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] :
IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Draws.Facts where
  Quiet_bind := @IsaWitness.Std.Translate.Proof.Quiet.bind hMF
  Quiet_boolAt := @IsaWitness.Std.Translate.Proof.Quiet.boolAt hMF
  Quiet_bv := @IsaWitness.Std.Translate.Proof.Quiet.bv hMF
  Quiet_eq := @IsaWitness.Std.Translate.Proof.Quiet.eq hMF
  Quiet_fullAddress := @IsaWitness.Std.Translate.Proof.Quiet.fullAddress hMF
  Quiet_intAt := @IsaWitness.Std.Translate.Proof.Quiet.intAt hMF
  Quiet_physMemRetStatus := @IsaWitness.Std.Translate.Proof.Quiet.physMemRetStatus hMF
  Quiet_pick := @IsaWitness.Std.Translate.Proof.Quiet.pick hMF
  Quiet_pure := @IsaWitness.Std.Translate.Proof.Quiet.pure hMF

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] :
IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Endian.Facts where
  castWidth_toNat := @IsaWitness.Std.Translate.Proof.castWidth_toNat hMF
  sextract_toNat := @IsaWitness.Std.Translate.Proof.sextract_toNat hMF

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] :
IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts where
  cfgAt_facts := @IsaWitness.Std.Translate.Proof.cfgAt_facts hMF

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts where
  afAllowed_ok := @IsaWitness.Std.Translate.Proof.afAllowed_ok hMF hPR
  dbAllowed_ok := @IsaWitness.Std.Translate.Proof.dbAllowed_ok hMF hPR

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hIgp : IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts where
  regsAt_data := @IsaWitness.Std.Translate.Proof.regsAt_data hMF hIgp

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hIgp : IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
    [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts where
  FrameEv_then_upd := @IsaWitness.Std.Translate.Proof.FrameEv.then_upd hMF hIgp hPR
  s1_body_clamp := @IsaWitness.Std.Translate.Proof.s1_body_clamp hMF hIgp hPR

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts where
  txsz_clamp := @IsaWitness.Std.Translate.Proof.txsz_clamp hMF hPR

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hIgp : IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
    [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts where
  FrameOk_undefAccD := @IsaWitness.Std.Translate.Proof.FrameOk.undefAccD hMF hIgp hPR
  FrameOk_undefTLBL := @IsaWitness.Std.Translate.Proof.FrameOk.undefTLBL hMF hIgp hPR
  FrameOk_undefTTWS := @IsaWitness.Std.Translate.Proof.FrameOk.undefTTWS hMF hIgp hPR
  FrameUpd_then_frame := @IsaWitness.Std.Translate.Proof.FrameUpd.then_frame hMF hIgp hPR
  Runs_ofEvalTo := @IsaWitness.Std.Translate.Proof.Runs.ofEvalTo hMF hIgp hPR
  memAccesses_append := @IsaWitness.Std.Translate.Proof.memAccesses_append hMF hIgp hPR

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts where
  createAddress_run := @IsaWitness.Std.Translate.Proof.createAddress_run hMF hPR
  normalNC_run := @IsaWitness.Std.Translate.Proof.normalNC_run hMF hPR

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hIgp : IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
    [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts where
  translateAddress := @IsaWitness.Std.Translate.Proof.translateAddress hMF hIgp hPR
  translateEquiv := @IsaWitness.Std.Translate.Proof.translateEquiv hMF hIgp hPR

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts where
  el2Enabled_frame := @IsaWitness.Std.Translate.Proof.el2Enabled_frame hMF hPR
  elUsing_frame := @IsaWitness.Std.Translate.Proof.elUsing_frame hMF hPR

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hIgp : IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
    [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts where
  FrameOk_undefSS := @IsaWitness.Std.Translate.Proof.FrameOk.undefSS hMF hIgp hPR
  Runs_regsQ := @IsaWitness.Std.Translate.Proof.Runs.regsQ hMF hIgp hPR
  createFaulty_q := @IsaWitness.Std.Translate.Proof.createFaulty_q hMF hIgp hPR
  noFault1_fields_q := @IsaWitness.Std.Translate.Proof.noFault1_fields_q hMF hIgp hPR
  noFault1_q := @IsaWitness.Std.Translate.Proof.noFault1_q hMF hIgp hPR

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] :
IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts where
  fAlts_outcome := @IsaWitness.Std.Translate.fAlts_outcome hMF
  readSetLocal := @IsaWitness.Std.Translate.readSetLocal hMF
  translate_cases := @IsaWitness.Std.Translate.translate_cases hMF
  translate_noleaf := @IsaWitness.Std.Translate.translate_noleaf hMF
  translate_ok_shape := @IsaWitness.Std.Translate.translate_ok_shape hMF
  translate_reads := @IsaWitness.Std.Translate.translate_reads hMF
  translate_walkErr := @IsaWitness.Std.Translate.translate_walkErr hMF
  walkFrom_leaf_read := @IsaWitness.Std.Translate.walkFrom_leaf_read hMF

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] :
IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Run.Facts where
  Frame_ev := @IsaWitness.Std.Translate.Proof.Frame.ev hMF
  Frame_refl := @IsaWitness.Std.Translate.Proof.Frame.refl hMF
  Frame_trans := @IsaWitness.Std.Translate.Proof.Frame.trans hMF
  FrameOk_bind := @IsaWitness.Std.Translate.Proof.FrameOk.bind hMF
  FrameOk_map := @IsaWitness.Std.Translate.Proof.FrameOk.map hMF
  FrameOk_occ := @IsaWitness.Std.Translate.Proof.FrameOk.occ hMF
  FrameOk_ofQuiet := @IsaWitness.Std.Translate.Proof.FrameOk.ofQuiet hMF
  FrameOk_undefAD := @IsaWitness.Std.Translate.Proof.FrameOk.undefAD hMF
  FrameOk_undefBool := @IsaWitness.Std.Translate.Proof.FrameOk.undefBool hMF
  FrameOk_undefBvAt := @IsaWitness.Std.Translate.Proof.FrameOk.undefBvAt hMF
  FrameOk_undefFR := @IsaWitness.Std.Translate.Proof.FrameOk.undefFR hMF
  FrameOk_unkAD := @IsaWitness.Std.Translate.Proof.FrameOk.unkAD hMF
  FrameOk_unkBits := @IsaWitness.Std.Translate.Proof.FrameOk.unkBits hMF
  FrameOk_unkTTW := @IsaWitness.Std.Translate.Proof.FrameOk.unkTTW hMF
  Runs_assert := @IsaWitness.Std.Translate.Proof.Runs.assert hMF
  Runs_bind := @IsaWitness.Std.Translate.Proof.Runs.bind hMF
  Runs_frameOk := @IsaWitness.Std.Translate.Proof.Runs.frameOk hMF
  Runs_ite := @IsaWitness.Std.Translate.Proof.Runs.ite hMF
  Runs_mono := @IsaWitness.Std.Translate.Proof.Runs.mono hMF
  Runs_occLabel := @IsaWitness.Std.Translate.Proof.Runs.occLabel hMF
  Runs_pure := @IsaWitness.Std.Translate.Proof.Runs.pure hMF
  Runs_quiet := @IsaWitness.Std.Translate.Proof.Runs.quiet hMF
  Runs_regsRuns := @IsaWitness.Std.Translate.Proof.Runs.regsRuns hMF
  RunsE_bind := @IsaWitness.Std.Translate.Proof.RunsE.bind hMF
  RunsE_lift := @IsaWitness.Std.Translate.Proof.RunsE.lift hMF
  RunsE_liftFrame := @IsaWitness.Std.Translate.Proof.RunsE.liftFrame hMF
  RunsE_map := @IsaWitness.Std.Translate.Proof.RunsE.map hMF
  RunsE_pure := @IsaWitness.Std.Translate.Proof.RunsE.pure hMF

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] :
IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Wf.Facts where
  OkAll_bind := @IsaWitness.Std.Translate.Proof.OkAll.bind hMF
  OkAll_ite := @IsaWitness.Std.Translate.Proof.OkAll.ite hMF
  OkAll_pure := @IsaWitness.Std.Translate.Proof.OkAll.pure hMF

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts where
  EvalTo_ofDetH := @IsaWitness.Std.Translate.Proof.EvalTo.ofDetH hMF hPR
  el2Enabled_det := @IsaWitness.Std.Translate.Proof.el2Enabled_det hMF hPR

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] :
IsaWitness.ModelIface.Arch.ArchFacts.Translate.Proof.FetchPhysical.Facts where
  physMemRead4_ok := @IsaWitness.Std.Translate.Proof.physMemRead4_ok hMF

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Debug.Internal.Off.Pmu.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Debug.Internal.Off.SpePost.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Debug.Internal.Off.SpePre.Facts]
    :
IsaWitness.ModelIface.Arch.ArchFacts.ForStep where
  Census_C27bSelect := inferInstance
  Debug_Internal_Config := inferInstance
  Debug_Internal_Off_Pmu := inferInstance
  Debug_Internal_Off_SpePost := inferInstance
  Debug_Internal_Off_SpePre := inferInstance
  Debug_Internal_OffStmt := inferInstance
  Exception_AbortEntryLevel := inferInstance
  Exception_BranchTargetEntry := inferInstance
  Exception_Ec := inferInstance
  Exception_EntryAbortRoute := inferInstance
  Exception_Feat := inferInstance
  Exception_Internal_AbortHandoff_Facts_Part0 := inferInstance
  Exception_Internal_AbortHandoff_Facts_Part1 := inferInstance
  Exception_Internal_AbortTarget := inferInstance
  Exception_Internal_Catch := inferInstance
  Exception_Internal_CatchSplit := inferInstance
  Exception_Internal_DataAbortRecord := inferInstance
  Exception_Internal_Drive := inferInstance
  Exception_Internal_EntryCatchRuns := inferInstance
  Exception_Internal_EntryCuts := inferInstance
  Exception_Internal_EntryIesbControl := inferInstance
  Exception_Internal_EntryIesbObserved := inferInstance
  Exception_Internal_EntryIesbSuffix := inferInstance
  Exception_Internal_EntryInterruptLevel := inferInstance
  Exception_Internal_EntryInterruptRoutes := inferInstance
  Exception_Internal_EntryLiveness := inferInstance
  Exception_Internal_EntryProfileOwner := inferInstance
  Exception_Internal_EntryReportRuns := inferInstance
  Exception_Internal_EntryRestore := inferInstance
  Exception_Internal_EntrySError := inferInstance
  Exception_Internal_EntrySecurityState := inferInstance
  Exception_Internal_Frames_CacheWalkFaultFlow := inferInstance
  Exception_Internal_Frames_CacheWalkFaultLeaves_Facts_Part0 := inferInstance
  Exception_Internal_Frames_CacheWalkFaultLeaves_Facts_Part1 := inferInstance
  Exception_Internal_Head5 := inferInstance
  Exception_Internal_IntHook := inferInstance
  Exception_Internal_IntHookEl0 := inferInstance
  Exception_Internal_Irq := inferInstance
  Exception_Internal_Obs := inferInstance
  Exception_Internal_Only := inferInstance
  Exception_Internal_Post5Split := inferInstance
  Exception_Internal_PreEq := inferInstance
  Exception_Internal_RestoreAlg := inferInstance
  Exception_Internal_Run := inferInstance
  Exception_Internal_Seg := inferInstance
  Exception_Internal_Seg4Split := inferInstance
  Exception_Internal_Seg5Eq := inferInstance
  Exception_Internal_Spsr := inferInstance
  Exception_Internal_Svc := inferInstance
  Exception_Internal_Trace := inferInstance
  Exception_Internal_TranslateFault := inferInstance
  Exception_Internal_UndefEntry := inferInstance
  Exception_Internal_Vo := inferInstance
  Exception_Internal_Walk := inferInstance
  Exception_LowerSecurity := inferInstance
  Fetch_FetchControl := inferInstance
  Fetch_FetchLocal := inferInstance
  Fetch_FetchTransport := inferInstance
  Fetch_FetchWord := inferInstance
  Fetch_V22 := inferInstance
  LoadStore_Pair := inferInstance
  Memory_Internal_Atomic := inferInstance
  Memory_Internal_ExclusiveMonitor := inferInstance
  Memory_Internal_ExclusivePayload := inferInstance
  Memory_Internal_LoadRead2 := inferInstance
  Memory_Internal_LoadSingle := inferInstance
  Memory_Internal_MemReadCross := inferInstance
  Memory_Internal_MemReadPair := inferInstance
  Memory_Internal_MpamIFetch := inferInstance
  Memory_Internal_PlanLocality := inferInstance
  Memory_Internal_ReadPlanCore := inferInstance
  Memory_Internal_StoreCross := inferInstance
  Memory_Internal_StoreLocal := inferInstance
  Memory_Internal_StoreOrd := inferInstance
  Memory_Internal_StorePair := inferInstance
  Memory_Internal_StorePairU := inferInstance
  Memory_Internal_StoreProof := inferInstance
  Memory_Internal_StoreUnaligned := inferInstance
  Shadow_DebugLimit := inferInstance
  SysTableRows := inferInstance
  Translate_Internal_Det := inferInstance
  Translate_Internal_Draws := inferInstance
  Translate_Internal_Endian := inferInstance
  Translate_Internal_Facts := inferInstance
  Translate_Internal_L2_AFDB := inferInstance
  Translate_Internal_L2_Igp := inferInstance
  Translate_Internal_L2_Loop := inferInstance
  Translate_Internal_L2_Pre := inferInstance
  Translate_Internal_L2_S1Top := inferInstance
  Translate_Internal_L2_Tail := inferInstance
  Translate_Internal_L2_TopAddr := inferInstance
  Translate_Internal_L2_TopFrame := inferInstance
  Translate_Internal_L2_TopFull := inferInstance
  Translate_Internal_PropsWalk := inferInstance
  Translate_Internal_Run := inferInstance
  Translate_Internal_Wf := inferInstance
  Translate_Internal_WpDet := inferInstance
  Translate_Proof_FetchPhysical := inferInstance

end IsaWitness.Export.ArchFacts
