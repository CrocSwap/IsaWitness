module
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Open
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.ForStep
public import IsaWitness.ModelIface.Arch.Census.C27bSelect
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
public section
/-!
# IsaWitness.ModelIface.Arch.Export.ArchFacts

[X], D617; GENERATED by `tools/modeliface_model/gen_archfacts.py`. Release uses these instances to
discharge the `ModelFacts.*` hypotheses of Arch and Step.
-/

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] :
IsaWitness.ModelIface.Arch.ArchFacts.Census.C27bSelect.Facts where
  modelSelectStep_eq := @IsaWitness.Std.Census.modelSelectStep_eq hMF
  modelSelector_eq := @IsaWitness.Std.Census.modelSelector_eq hMF

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] :
IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts where
  edeccr_answers := @IsaWitness.Std.Debug.edeccr_answers hMF
  edscrHaltFields := @IsaWitness.Std.Debug.edscrHaltFields hMF
  edscr_answers := @IsaWitness.Std.Debug.edscr_answers hMF

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hO : IsaWitness.ModelIface.Arch.ArchFacts.Open.Debug.Internal.Off.Pmu.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts where
  cycleAmbient_pairwise :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Debug.Internal.Off.Pmu.Facts.cycleAmbient_pairwise
          hMF hO
  pmu_quiet :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Debug.Internal.Off.Pmu.Facts.pmu_quiet hMF hO

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hO : IsaWitness.ModelIface.Arch.ArchFacts.Open.Debug.Internal.Off.SpePost.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.SpePost.Facts where
  speHooks_off :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Debug.Internal.Off.SpePost.Facts.speHooks_off hMF
          hO
  spePost_idle_run :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Debug.Internal.Off.SpePost.Facts.spePost_idle_run
          hMF hO

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hO : IsaWitness.ModelIface.Arch.ArchFacts.Open.Debug.Internal.Off.SpePre.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.SpePre.Facts where
  spePre_quiet :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Debug.Internal.Off.SpePre.Facts.spePre_quiet hMF hO

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] :
IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.OffStmt.Facts where
  UserCtx_of_ready := @IsaWitness.Std.Debug.UserCtx.of_ready hMF

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hO : IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.AbortEntryLevel.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Exception.AbortEntryLevel.Facts where
  abort_elevated :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.AbortEntryLevel.Facts.abort_elevated hMF
          hO

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hO : IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.BranchTargetEntry.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Exception.BranchTargetEntry.Facts where
  branchTargetException_handoff :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.BranchTargetEntry.Facts.branchTargetException_handoff hMF hO
  branchTargetException_handoff_with_record :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.BranchTargetEntry.Facts.branchTargetException_handoff_with_record hMF hO

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] :
IsaWitness.ModelIface.Arch.ArchFacts.Exception.Ec.Facts where
  exceptionClassLowerV2 := @IsaWitness.Std.Exception.exceptionClassLowerV2 hMF

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hO : IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.EntryAbortRoute.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Exception.EntryAbortRoute.Facts where
  instructionAbortRoute_agrees :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.EntryAbortRoute.Facts.instructionAbortRoute_agrees hMF hO
  instructionAbortRoute_lead :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.EntryAbortRoute.Facts.instructionAbortRoute_lead hMF hO
  instructionAbortSyndrome_fields :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.EntryAbortRoute.Facts.instructionAbortSyndrome_fields hMF hO

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] :
IsaWitness.ModelIface.Arch.ArchFacts.Exception.Feat.Facts where
  isFeatureImplemented_query := @IsaWitness.Std.Exception.isFeatureImplemented_query hMF
  isFeatureImplemented_run := @IsaWitness.Std.Exception.isFeatureImplemented_run hMF
  usingAArch32_false := @IsaWitness.Std.Exception.usingAArch32_false hMF

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hO : IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.AbortHandoff.Facts.Part0] :
IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortHandoff.Facts.Part0 where
  keeps_absyn :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.AbortHandoff.Facts.Part0.keeps_absyn hMF hO
  keeps_of_run :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.AbortHandoff.Facts.Part0.keeps_of_run hMF hO
  rq_dfault :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.AbortHandoff.Facts.Part0.rq_dfault hMF hO
  rq_el2Enabled :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.AbortHandoff.Facts.Part0.rq_el2Enabled hMF hO
  rq_feature :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.AbortHandoff.Facts.Part0.rq_feature hMF hO
  rq_isDebugException :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.AbortHandoff.Facts.Part0.rq_isDebugException hMF hO
  rq_isExternalAbort :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.AbortHandoff.Facts.Part0.rq_isExternalAbort hMF hO
  rq_isSecondStage :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.AbortHandoff.Facts.Part0.rq_isSecondStage hMF hO
  rq_rme :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.AbortHandoff.Facts.Part0.rq_rme
          hMF hO
  userCtx_congr :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.AbortHandoff.Facts.Part0.userCtx_congr hMF hO

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hO : IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.AbortHandoff.Facts.Part1] :
IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortHandoff.Facts.Part1 where
  el2Enabled_congr :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.AbortHandoff.Facts.Part1.el2Enabled_congr hMF hO

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hO : IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.AbortTarget.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortTarget.Facts where
  abortTarget_el2 :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.AbortTarget.Facts.abortTarget_el2 hMF hO
  abort_handoff_target :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.AbortTarget.Facts.abort_handoff_target hMF hO

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] :
IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Catch.Facts where
  upd_full32 := @IsaWitness.Std.Exception.upd_full32 hMF
  zb32 := @IsaWitness.Std.Exception.zb32 hMF

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] :
IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.CatchSplit.Facts where
  catch_split := @IsaWitness.Std.Exception.catch_split hMF

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hO : IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.DataAbortRecord.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.DataAbortRecord.Facts where
  dataAbort_handoff_with_record :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.DataAbortRecord.Facts.dataAbort_handoff_with_record hMF hO

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] :
IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Drive.Facts where
  keeps_occ_draw := @IsaWitness.Std.Exception.Drive.keeps_occ_draw hMF
  keeps_pure := @IsaWitness.Std.Exception.Drive.keeps_pure hMF

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hO : IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.EntryCatchRuns.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryCatchRuns.Facts where
  haltingAllowed_ok :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.EntryCatchRuns.Facts.haltingAllowed_ok hMF hO
  securityAtEL_noRme_ok :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.EntryCatchRuns.Facts.securityAtEL_noRme_ok hMF hO

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] :
IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryCuts.Facts where
  takeException_cuts := @IsaWitness.Std.Exception.takeException_cuts hMF

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] :
IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryIesbControl.Facts where
  afterSync_quiet := @IsaWitness.Std.Exception.Iesb.afterSync_quiet hMF
  takeException_runs_plan := @IsaWitness.Std.Exception.Iesb.takeException_runs_plan hMF

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hO : IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.EntryIesbObserved.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryIesbObserved.Facts where
  takeException_observed :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.EntryIesbObserved.Facts.takeException_observed hMF hO

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] :
IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryIesbSuffix.Facts where
  seg2_normalize_sync := @IsaWitness.Std.Exception.Iesb.seg2_normalize_sync hMF

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hO : IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.EntryInterruptLevel.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryInterruptLevel.Facts where
  elevated_bind :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.EntryInterruptLevel.Facts.elevated_bind hMF hO
  elevated_ite :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.EntryInterruptLevel.Facts.elevated_ite hMF hO
  elevated_terminal :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.EntryInterruptLevel.Facts.elevated_terminal hMF hO
  ordinaryInterrupt_elevated :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.EntryInterruptLevel.Facts.ordinaryInterrupt_elevated hMF hO
  pollRoute_aarch32 :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.EntryInterruptLevel.Facts.pollRoute_aarch32 hMF hO
  pollRoute_addr :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.EntryInterruptLevel.Facts.pollRoute_addr hMF hO
  pollRoute_assert :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.EntryInterruptLevel.Facts.pollRoute_assert hMF hO
  pollRoute_el2Enabled :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.EntryInterruptLevel.Facts.pollRoute_el2Enabled hMF hO
  pollRoute_occ :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.EntryInterruptLevel.Facts.pollRoute_occ hMF hO
  pollRoute_syndrome :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.EntryInterruptLevel.Facts.pollRoute_syndrome hMF hO
  prefix_bind :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.EntryInterruptLevel.Facts.prefix_bind hMF hO
  prefix_ite :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.EntryInterruptLevel.Facts.prefix_ite hMF hO
  prefix_ok :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.EntryInterruptLevel.Facts.prefix_ok hMF hO
  prefix_pure :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.EntryInterruptLevel.Facts.prefix_pure hMF hO
  prefix_read :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.EntryInterruptLevel.Facts.prefix_read hMF hO
  ready_same :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.EntryInterruptLevel.Facts.ready_same hMF hO

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hO : IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.EntryInterruptRoutes.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryInterruptRoutes.Facts where
  EntryLivenessConfig_congr :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.EntryInterruptRoutes.Facts.EntryLivenessConfig_congr hMF hO
  ordinaryInterruptCaller_fiq :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.EntryInterruptRoutes.Facts.ordinaryInterruptCaller_fiq hMF hO
  ordinaryInterruptCaller_irq :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.EntryInterruptRoutes.Facts.ordinaryInterruptCaller_irq hMF hO
  ordinaryInterruptCaller_serror :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.EntryInterruptRoutes.Facts.ordinaryInterruptCaller_serror hMF hO
  ordinaryInterrupt_taken :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.EntryInterruptRoutes.Facts.ordinaryInterrupt_taken hMF hO

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hO : IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.EntryLiveness.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryLiveness.Facts where
  EntryLivenessConfig_intro :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.EntryLiveness.Facts.EntryLivenessConfig_intro hMF hO
  EntryLivenessRecord_intro :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.EntryLiveness.Facts.EntryLivenessRecord_intro hMF hO
  entryLivenessKind_iff :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.EntryLiveness.Facts.entryLivenessKind_iff hMF hO
  takeException_el0_taken :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.EntryLiveness.Facts.takeException_el0_taken hMF hO

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] :
IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryProfileOwner.Facts where
  elUsingAArch32_regs := @IsaWitness.Std.Exception.Iesb.elUsingAArch32_regs hMF

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hO : IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.EntryReportRuns.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryReportRuns.Facts where
  entryReportReadsLength_iff :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.EntryReportRuns.Facts.entryReportReadsLength_iff hMF hO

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
    [hO : IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.IntHookEl0.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.IntHookEl0.Facts where
  interruptHook_el0 :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.IntHookEl0.Facts.interruptHook_el0 hMF hO
  keeps_of_rframe :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.IntHookEl0.Facts.keeps_of_rframe hMF hO
  pendPhys_rframe :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.IntHookEl0.Facts.pendPhys_rframe hMF hO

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
    [hO : IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.TranslateFault.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.TranslateFault.Facts where
  translateAddress_with_fault_shape :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.TranslateFault.Facts.translateAddress_with_fault_shape hMF hO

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
    [hO : IsaWitness.ModelIface.Arch.ArchFacts.Open.Fetch.FetchControl.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts where
  checkSoftwareStep_off :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Fetch.FetchControl.Facts.checkSoftwareStep_off hMF
          hO
  generateNS :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Fetch.FetchControl.Facts.generateNS hMF hO
  ifetchAcc_run :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Fetch.FetchControl.Facts.ifetchAcc_run hMF hO

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] :
IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchLocal.Facts where
  projMem_fetch_update := @IsaWitness.Std.UserView.projMem_fetch_update hMF

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hO : IsaWitness.ModelIface.Arch.ArchFacts.Open.Fetch.FetchTransport.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts where
  cfgAt_ns_eq_of_regs :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Fetch.FetchTransport.Facts.cfgAt_ns_eq_of_regs hMF
          hO
  cfgAt_regs_only :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Fetch.FetchTransport.Facts.cfgAt_regs_only hMF hO
  cfgAt_some_of_regs :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Fetch.FetchTransport.Facts.cfgAt_some_of_regs hMF
          hO
  inScope_same_regs_mem :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Fetch.FetchTransport.Facts.inScope_same_regs_mem
          hMF hO
  scope_nonsecure_eval :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Fetch.FetchTransport.Facts.scope_nonsecure_eval
          hMF hO
  scope_security :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Fetch.FetchTransport.Facts.scope_security hMF hO

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hO : IsaWitness.ModelIface.Arch.ArchFacts.Open.Fetch.FetchWord.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts where
  fetchWord_physBytes :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Fetch.FetchWord.Facts.fetchWord_physBytes hMF hO
  fetchWord_translateLane :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Fetch.FetchWord.Facts.fetchWord_translateLane hMF
          hO
  okResult_singleton :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Fetch.FetchWord.Facts.okResult_singleton hMF hO

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] :
IsaWitness.ModelIface.Arch.ArchFacts.Fetch.V22.Facts where
  translate_ok_gp := @IsaWitness.Std.UserView.translate_ok_gp hMF

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hO : IsaWitness.ModelIface.Arch.ArchFacts.Open.LoadStore.Pair.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.LoadStore.Pair.Facts where
  bigEndian_run :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.LoadStore.Pair.Facts.bigEndian_run hMF hO

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hO : IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.Atomic.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.Atomic.Facts where
  bigEndFalse :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.Atomic.Facts.bigEndFalse hMF hO
  castWord :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.Atomic.Facts.castWord hMF hO
  dataAfterRead :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.Atomic.Facts.dataAfterRead hMF hO
  dataRead :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.Atomic.Facts.dataRead hMF hO
  deadWord :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.Atomic.Facts.deadWord hMF hO
  modelResultMatcher :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.Atomic.Facts.modelResultMatcher
          hMF hO
  narrowWord :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.Atomic.Facts.narrowWord hMF hO

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] :
IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.ExclusiveMonitor.Facts where
  exclusiveMonitorsPass_run := @IsaWitness.Std.Mem.ExclusiveMonitor.exclusiveMonitorsPass_run hMF
  passAt_run := @IsaWitness.Std.Mem.ExclusiveMonitor.passAt_run hMF
  setExclusiveMonitors_run := @IsaWitness.Std.Mem.ExclusiveMonitor.setExclusiveMonitors_run hMF

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hO : IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.ExclusivePayload.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.ExclusivePayload.Facts where
  alignedGprReadCall :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.ExclusivePayload.Facts.alignedGprReadCall hMF hO

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hO : IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.LoadRead2.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.LoadRead2.Facts where
  memRead2_quantitySingle_run :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.LoadRead2.Facts.memRead2_quantitySingle_run hMF hO

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hO : IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.LoadSingle.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.LoadSingle.Facts where
  readSingleChunk_run :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.LoadSingle.Facts.readSingleChunk_run hMF hO
  transferRead_eq :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.LoadSingle.Facts.transferRead_eq
          hMF hO
  transferRead_run :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.LoadSingle.Facts.transferRead_run
          hMF hO

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hO : IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.MemReadCross.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.MemReadCross.Facts where
  DataLoadAcc_be :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.MemReadCross.Facts.DataLoadAcc_be
          hMF hO
  unalignedFaultsL_run :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.MemReadCross.Facts.unalignedFaultsL_run hMF hO

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hO : IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.MemReadPair.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.MemReadPair.Facts where
  memRead2_quantity_run :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.MemReadPair.Facts.memRead2_quantity_run hMF hO
  readAlignGate :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.MemReadPair.Facts.readAlignGate
          hMF hO
  readAlignment :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.MemReadPair.Facts.readAlignment
          hMF hO
  readHalf_eq :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.MemReadPair.Facts.readHalf_eq hMF
          hO
  readSecond_quantity :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.MemReadPair.Facts.readSecond_quantity hMF hO
  unalignedDataLoadFaults_run :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.MemReadPair.Facts.unalignedDataLoadFaults_run hMF hO

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] :
IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.MpamIFetch.Facts where
  genMpamIFetch_run := @IsaWitness.Std.Mem.genMpamIFetch_run hMF

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hO : IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.PlanLocality.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.PlanLocality.Facts where
  planUpd_outside_leaves :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.PlanLocality.Facts.planUpd_outside_leaves hMF hO

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hO : IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.ReadPlanCore.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.ReadPlanCore.Facts where
  readPlan_entry :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.ReadPlanCore.Facts.readPlan_entry
          hMF hO
  readPlan_entry_mem :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.ReadPlanCore.Facts.readPlan_entry_mem hMF hO
  readPlan_length :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.ReadPlanCore.Facts.readPlan_length
          hMF hO

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hO : IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.StoreCross.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreCross.Facts where
  devpage2_run :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.StoreCross.Facts.devpage2_run hMF
          hO
  valid_of_okResult :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.StoreCross.Facts.valid_of_okResult
          hMF hO

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hO : IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.StoreLocal.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts where
  okResult_update_leaf :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.StoreLocal.Facts.okResult_update_leaf hMF hO
  reads_acc_irrel :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.StoreLocal.Facts.reads_acc_irrel
          hMF hO
  translate_after_updates :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.StoreLocal.Facts.translate_after_updates hMF hO

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hO : IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.StoreOrd.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreOrd.Facts where
  memSet2_alignedTransfer_run :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.StoreOrd.Facts.memSet2_alignedTransfer_run hMF hO

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hO : IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.StorePair.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts where
  FrameOk_undefBV :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.StorePair.Facts.FrameOk_undefBV
          hMF hO
  addInt_natCast :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.StorePair.Facts.addInt_natCast hMF
          hO
  applyUpdate_isSome :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.StorePair.Facts.applyUpdate_isSome
          hMF hO
  byte_extract :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.StorePair.Facts.byte_extract hMF hO
  inQuantity16_of :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.StorePair.Facts.inQuantity16_of
          hMF hO
  inQuantity16_of_aligned :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.StorePair.Facts.inQuantity16_of_aligned hMF hO
  inScope_transport :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.StorePair.Facts.inScope_transport
          hMF hO
  memOf_applyUpdate :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.StorePair.Facts.memOf_applyUpdate
          hMF hO
  memSet2_pairQ_run :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.StorePair.Facts.memSet2_pairQ_run
          hMF hO
  runVal_regs :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.StorePair.Facts.runVal_regs hMF hO
  storeBytes_eq_range :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.StorePair.Facts.storeBytes_eq_range hMF hO
  storeBytes_getElem?_out :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.StorePair.Facts.storeBytes_getElem?_out hMF hO
  storePair_run :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.StorePair.Facts.storePair_run hMF
          hO

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hO : IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.StorePairU.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePairU.Facts where
  memSet2_unalignedPairQ_run :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.StorePairU.Facts.memSet2_unalignedPairQ_run hMF hO

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hO : IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.StoreProof.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts where
  FrameOk_undefConstraint :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.StoreProof.Facts.FrameOk_undefConstraint hMF hO
  FrameOk_undefPMRS :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.StoreProof.Facts.FrameOk_undefPMRS
          hMF hO
  ReadPost_before :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.StoreProof.Facts.ReadPost_before
          hMF hO
  ReadPost_cast :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.StoreProof.Facts.ReadPost_cast hMF
          hO
  Runs_ofOk :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.StoreProof.Facts.Runs_ofOk hMF hO
  StoreAcc_be :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.StoreProof.Facts.StoreAcc_be hMF hO
  StorePost_before :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.StoreProof.Facts.StorePost_before
          hMF hO
  byte_eq :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.StoreProof.Facts.byte_eq hMF hO
  castWidth_eq_cast :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.StoreProof.Facts.castWidth_eq_cast
          hMF hO
  extractLsb'_castWidth :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.StoreProof.Facts.extractLsb'_castWidth hMF hO
  frame_bigEndState :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.StoreProof.Facts.frame_bigEndState
          hMF hO
  frame_bump :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.StoreProof.Facts.frame_bump hMF hO
  frame_skip :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.StoreProof.Facts.frame_skip hMF hO
  isAligned1_of :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.StoreProof.Facts.isAligned1_of hMF
          hO
  physMemWrite_run :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.StoreProof.Facts.physMemWrite_run
          hMF hO
  runs_map :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.StoreProof.Facts.runs_map hMF hO
  sailMemWrite_run :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.StoreProof.Facts.sailMemWrite_run
          hMF hO
  slice_ne :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.StoreProof.Facts.slice_ne hMF hO
  storeSingle_run :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.StoreProof.Facts.storeSingle_run
          hMF hO

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hO : IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.StoreUnaligned.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts where
  alignmentEnforced_det :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.StoreUnaligned.Facts.alignmentEnforced_det hMF hO
  isAligned1_false :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.StoreUnaligned.Facts.isAligned1_false hMF hO
  memSet2_unalignedQ_run :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.StoreUnaligned.Facts.memSet2_unalignedQ_run hMF hO
  runs_of_runVal :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.StoreUnaligned.Facts.runs_of_runVal hMF hO
  unalignedFaults_run :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.StoreUnaligned.Facts.unalignedFaults_run hMF hO

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] :
IsaWitness.ModelIface.Arch.ArchFacts.Shadow.DebugLimit.Facts where
  c27cLimit_debugCountLimit := @IsaWitness.Std.Shadow.c27cLimit_debugCountLimit hMF

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hO : IsaWitness.ModelIface.Arch.ArchFacts.Open.SysTableRows.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.SysTableRows.Facts where
  xSetSpec := @IsaWitness.ModelIface.Arch.ArchFacts.Open.SysTableRows.Facts.xSetSpec hMF hO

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
    [hO : IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.L2.AFDB.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts where
  afAllowed_ok :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.L2.AFDB.Facts.afAllowed_ok hMF
          hO
  dbAllowed_ok :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.L2.AFDB.Facts.dbAllowed_ok hMF
          hO

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hO : IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.L2.Igp.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts where
  regsAt_data :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.L2.Igp.Facts.regsAt_data hMF hO

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hO : IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.L2.Loop.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts where
  FrameEv_then_upd :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.L2.Loop.Facts.FrameEv_then_upd
          hMF hO
  s1_body_clamp :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.L2.Loop.Facts.s1_body_clamp hMF
          hO

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hO : IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.L2.Pre.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts where
  txsz_clamp :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.L2.Pre.Facts.txsz_clamp hMF hO

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hO : IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.L2.S1Top.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts where
  FrameOk_undefAccD :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.L2.S1Top.Facts.FrameOk_undefAccD hMF hO
  FrameOk_undefTLBL :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.L2.S1Top.Facts.FrameOk_undefTLBL hMF hO
  FrameOk_undefTTWS :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.L2.S1Top.Facts.FrameOk_undefTTWS hMF hO
  FrameUpd_then_frame :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.L2.S1Top.Facts.FrameUpd_then_frame hMF hO
  Runs_ofEvalTo :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.L2.S1Top.Facts.Runs_ofEvalTo
          hMF hO
  memAccesses_append :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.L2.S1Top.Facts.memAccesses_append hMF hO

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hO : IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.L2.Tail.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts where
  createAddress_run :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.L2.Tail.Facts.createAddress_run
          hMF hO
  normalNC_run :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.L2.Tail.Facts.normalNC_run hMF
          hO

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hO : IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.L2.TopAddr.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts where
  translateAddress :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.L2.TopAddr.Facts.translateAddress hMF hO
  translateEquiv :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.L2.TopAddr.Facts.translateEquiv
          hMF hO

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hO : IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.L2.TopFrame.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts where
  el2Enabled_frame :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.L2.TopFrame.Facts.el2Enabled_frame hMF hO
  elUsing_frame :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.L2.TopFrame.Facts.elUsing_frame
          hMF hO

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hO : IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.L2.TopFull.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts where
  FrameOk_undefSS :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.L2.TopFull.Facts.FrameOk_undefSS hMF hO
  Runs_regsQ :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.L2.TopFull.Facts.Runs_regsQ hMF
          hO
  createFaulty_q :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.L2.TopFull.Facts.createFaulty_q
          hMF hO
  noFault1_fields_q :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.L2.TopFull.Facts.noFault1_fields_q hMF hO
  noFault1_q :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.L2.TopFull.Facts.noFault1_q hMF
          hO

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
    [hO : IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.WpDet.Facts] :
IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts where
  EvalTo_ofDetH :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.WpDet.Facts.EvalTo_ofDetH hMF hO
  el2Enabled_det :=
      @IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.WpDet.Facts.el2Enabled_det hMF
          hO

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] :
IsaWitness.ModelIface.Arch.ArchFacts.Translate.Proof.FetchPhysical.Facts where
  physMemRead4_ok := @IsaWitness.Std.Translate.Proof.physMemRead4_ok hMF

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Debug.Internal.Off.Pmu.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Debug.Internal.Off.SpePost.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Debug.Internal.Off.SpePre.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.AbortEntryLevel.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.BranchTargetEntry.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.EntryAbortRoute.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.AbortHandoff.Facts.Part0]
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.AbortHandoff.Facts.Part1]
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.AbortTarget.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.DataAbortRecord.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.EntryCatchRuns.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.EntryIesbObserved.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.EntryInterruptLevel.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.EntryInterruptRoutes.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.EntryLiveness.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.EntryReportRuns.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.IntHookEl0.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.TranslateFault.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Fetch.FetchControl.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Fetch.FetchTransport.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.LoadStore.Pair.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.Atomic.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.ExclusivePayload.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.LoadRead2.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.LoadSingle.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.MemReadCross.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.MemReadPair.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.PlanLocality.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.ReadPlanCore.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.StoreCross.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.StoreLocal.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.StoreOrd.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.StorePair.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.StorePairU.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.StoreProof.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Memory.Internal.StoreUnaligned.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.SysTableRows.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.L2.AFDB.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.L2.Igp.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.L2.Loop.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.L2.Pre.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.L2.S1Top.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.L2.Tail.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.L2.TopAddr.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.L2.TopFrame.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.L2.TopFull.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.WpDet.Facts]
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
