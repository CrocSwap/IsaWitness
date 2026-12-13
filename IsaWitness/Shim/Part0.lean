/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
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
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.CatchSplit
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.DataAbortRecord
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Drive
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntryCatchRuns
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntryCuts
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntryIesbControl
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntryIesbObserved
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntryIesbSuffix
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntryInterruptLevel
public import
  IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntryInterruptRoutes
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
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Choice.Internal.DeadDraw
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.ObservationFrame
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SourceLoopFrames
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SuccessFrame
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Tactic
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Comm
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Comm.Field
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Copy
@[expose] public section

/-! D818 shim set, part 0: each `IsaWitness.Shim.<v10 name>` is the ModelFacts/ArchFacts field it
aliases. The one owner of these aliases (Arch and Step import it); `open IsaWitness.Shim` makes the
v10 full names resolve, `open IsaWitness.Shim.<ns>` the short ones. Generated by genshim.py. -/

shim_fact IsaWitness.Shim.IsaWitness.Std.BtiStep.bumpsState_regs :=
  IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts.bumpsState_regs
shim_fact IsaWitness.Shim.IsaWitness.Std.BtiStep.bumps_calls :=
  IsaWitness.ModelIface.ModelFacts.Kit.BtiEffects.Facts.bumps_calls
shim_fact IsaWitness.Shim.IsaWitness.Std.BtiStep.bumps_choices :=
  IsaWitness.ModelIface.ModelFacts.Kit.BtiEffects.Facts.bumps_choices
shim_fact IsaWitness.Shim.IsaWitness.Std.BtiStep.bumps_writes :=
  IsaWitness.ModelIface.ModelFacts.Kit.BtiEffects.Facts.bumps_writes
shim_fact IsaWitness.Shim.IsaWitness.Std.BtiStep.calls_mono :=
  IsaWitness.ModelIface.ModelFacts.Kit.BtiEffects.Facts.calls_mono
shim_fact IsaWitness.Shim.IsaWitness.Std.BtiStep.ready_see :=
  IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts.ready_see
shim_fact IsaWitness.Shim.IsaWitness.Std.BtiStep.run_bumps :=
  IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts.run_bumps
shim_fact IsaWitness.Shim.IsaWitness.Std.BtiStep.see_frames :=
  IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts.see_frames
shim_fact IsaWitness.Shim.IsaWitness.Std.BtiStep.see_in :=
  IsaWitness.ModelIface.ModelFacts.Kit.BtiEffects.Facts.see_in
shim_fact IsaWitness.Shim.IsaWitness.Std.BtiStep.writes_mono :=
  IsaWitness.ModelIface.ModelFacts.Kit.BtiEffects.Facts.writes_mono
shim_fact IsaWitness.Shim.IsaWitness.Std.Census.modelSelectStep_eq :=
  IsaWitness.ModelIface.Arch.ArchFacts.Census.C27bSelect.Facts.modelSelectStep_eq
shim_fact IsaWitness.Shim.IsaWitness.Std.Census.modelSelector_eq :=
  IsaWitness.ModelIface.Arch.ArchFacts.Census.C27bSelect.Facts.modelSelector_eq
shim_fact IsaWitness.Shim.IsaWitness.Std.Debug.Off.cycleAmbient_pairwise :=
  IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts.cycleAmbient_pairwise
shim_fact IsaWitness.Shim.IsaWitness.Std.Debug.Off.pmu_quiet :=
  IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts.pmu_quiet
shim_fact IsaWitness.Shim.IsaWitness.Std.Debug.Off.speHooks_off :=
  IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.SpePost.Facts.speHooks_off
shim_fact IsaWitness.Shim.IsaWitness.Std.Debug.Off.spePost_idle_run :=
  IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.SpePost.Facts.spePost_idle_run
shim_fact IsaWitness.Shim.IsaWitness.Std.Debug.Off.spePre_quiet :=
  IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.SpePre.Facts.spePre_quiet
shim_fact IsaWitness.Shim.IsaWitness.Std.Debug.UserCtx.of_ready :=
  IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.OffStmt.Facts.UserCtx_of_ready
shim_fact IsaWitness.Shim.IsaWitness.Std.Debug.edeccr_answers :=
  IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts.edeccr_answers
shim_fact IsaWitness.Shim.IsaWitness.Std.Debug.edscrHaltFields :=
  IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts.edscrHaltFields
shim_fact IsaWitness.Shim.IsaWitness.Std.Debug.edscr_answers :=
  IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts.edscr_answers
shim_fact IsaWitness.Shim.IsaWitness.Std.EodCases.eodW_reads :=
  IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts.eodW_reads
shim_fact IsaWitness.Shim.IsaWitness.Std.EodCases.eod_bind :=
  IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts.eod_bind
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.Drive.keeps_occ_draw :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Drive.Facts.keeps_occ_draw
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.Drive.keeps_pure :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Drive.Facts.keeps_pure
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.EntryLivenessConfig.congr :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryInterruptRoutes.Facts.EntryLivenessConfig_congr
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.EntryLivenessConfig.intro :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryLiveness.Facts.EntryLivenessConfig_intro
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.EntryLivenessRecord.intro :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryLiveness.Facts.EntryLivenessRecord_intro
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.Iesb.afterSync_quiet :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryIesbControl.Facts.afterSync_quiet
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.Iesb.currentSecurity_regs :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntrySecurityState.Facts.currentSecurity_regs
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.Iesb.elUsingAArch32_regs :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryProfileOwner.Facts.elUsingAArch32_regs
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.Iesb.seg2_normalize_sync :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryIesbSuffix.Facts.seg2_normalize_sync
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.Iesb.serror_preserves_of_a64 :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntrySError.Facts.serror_preserves_of_a64
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.Iesb.takeException_observed :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryIesbObserved.Facts.takeException_observed
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.Iesb.takeException_runs_plan :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryIesbControl.Facts.takeException_runs_plan
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.IntHookEl0.interruptHook_el0 :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.IntHookEl0.Facts.interruptHook_el0
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.IntHookEl0.keeps_of_rframe :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.IntHookEl0.Facts.keeps_of_rframe
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.IntHookEl0.pendPhys_rframe :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.IntHookEl0.Facts.pendPhys_rframe
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.abortTarget_el2 :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortTarget.Facts.abortTarget_el2
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.abort_elevated :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.AbortEntryLevel.Facts.abort_elevated
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.abort_handoff_target :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortTarget.Facts.abort_handoff_target
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.bind_error :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Obs.Facts.bind_error
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.bind_ok :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Head5.Facts.bind_ok
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.bind_user :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Trace.Facts.bind_user
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.branchTargetException_handoff :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.BranchTargetEntry.Facts.branchTargetException_handoff
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.branchTargetException_handoff_with_record :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.BranchTargetEntry.Facts.branchTargetException_handoff_with_record
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.catch_split :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.CatchSplit.Facts.catch_split
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.dataAbort_handoff_with_record :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.DataAbortRecord.Facts.dataAbort_handoff_with_record
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.draw_keeps :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.IntHook.Facts.draw_keeps
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.edscr_read_run :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Run.Facts.edscr_read_run
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.el2Enabled_congr :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortHandoff.Facts.Part1.el2Enabled_congr
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.elUsingA64 :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.LowerSecurity.Facts.elUsingA64
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.elevated_bind :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryInterruptLevel.Facts.elevated_bind
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.elevated_ite :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryInterruptLevel.Facts.elevated_ite
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.elevated_terminal :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryInterruptLevel.Facts.elevated_terminal
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.entryLivenessKind_iff :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryLiveness.Facts.entryLivenessKind_iff
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.entryReportReadsLength_iff :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryReportRuns.Facts.entryReportReadsLength_iff
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.excSyndrome_keeps :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Svc.Facts.excSyndrome_keeps
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.exceptionClassLowerV2 :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Ec.Facts.exceptionClassLowerV2
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.halted_run :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Run.Facts.halted_run
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.haltingAllowed_ok :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryCatchRuns.Facts.haltingAllowed_ok
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.haveEL_run :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Run.Facts.haveEL_run
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.hcr_tge_beq :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Irq.Facts.hcr_tge_beq
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.instructionAbortRoute_agrees :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.EntryAbortRoute.Facts.instructionAbortRoute_agrees
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.instructionAbortRoute_lead :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.EntryAbortRoute.Facts.instructionAbortRoute_lead
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.instructionAbortSyndrome_fields :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.EntryAbortRoute.Facts.instructionAbortSyndrome_fields
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.isFeatureImplemented_query :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Feat.Facts.isFeatureImplemented_query
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.isFeatureImplemented_run :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Feat.Facts.isFeatureImplemented_run
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.ite_bind_eq :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.PreEq.Facts.ite_bind_eq
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.keeps_absyn :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortHandoff.Facts.Part0.keeps_absyn
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.keeps_of_run :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortHandoff.Facts.Part0.keeps_of_run
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.kr :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Walk.Facts.kr
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.leadFrom_bind :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.IntHook.Facts.leadFrom_bind
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.leadFrom_bindv :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.IntHook.Facts.leadFrom_bindv
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.leadFrom_refl :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.IntHook.Facts.leadFrom_refl
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.lead_bindv :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Svc.Facts.lead_bindv
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.lead_refl :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Svc.Facts.lead_refl
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.lr :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Walk.Facts.lr
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.lr_ex :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Walk.Facts.lr_ex
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.lr_keep :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Walk.Facts.lr_keep
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.nextInstrAddr_keeps :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Svc.Facts.nextInstrAddr_keeps
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.ordinaryInterruptCaller_fiq :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryInterruptRoutes.Facts.ordinaryInterruptCaller_fiq
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.ordinaryInterruptCaller_irq :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryInterruptRoutes.Facts.ordinaryInterruptCaller_irq
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.ordinaryInterruptCaller_serror :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryInterruptRoutes.Facts.ordinaryInterruptCaller_serror
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.ordinaryInterrupt_elevated :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryInterruptLevel.Facts.ordinaryInterrupt_elevated
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.ordinaryInterrupt_taken :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryInterruptRoutes.Facts.ordinaryInterrupt_taken
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.pollRoute_aarch32 :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryInterruptLevel.Facts.pollRoute_aarch32
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.pollRoute_addr :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryInterruptLevel.Facts.pollRoute_addr
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.pollRoute_assert :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryInterruptLevel.Facts.pollRoute_assert
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.pollRoute_el2Enabled :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryInterruptLevel.Facts.pollRoute_el2Enabled
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.pollRoute_occ :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryInterruptLevel.Facts.pollRoute_occ
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.pollRoute_syndrome :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryInterruptLevel.Facts.pollRoute_syndrome
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.post5_split :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Post5Split.Facts.post5_split
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.prefix_bind :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryInterruptLevel.Facts.prefix_bind
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.prefix_ite :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryInterruptLevel.Facts.prefix_ite
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.prefix_ok :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryInterruptLevel.Facts.prefix_ok
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.prefix_pure :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryInterruptLevel.Facts.prefix_pure
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.prefix_read :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryInterruptLevel.Facts.prefix_read
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.query_feat :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Only.Facts.query_feat
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.ready_same :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryInterruptLevel.Facts.ready_same
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.restore_cons :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts.restore_cons
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.restore_copy_mem :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryRestore.Facts.restore_copy_mem
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.restore_restore :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts.restore_restore
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.restore_self :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts.restore_self
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.rq_dfault :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortHandoff.Facts.Part0.rq_dfault
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.rq_el2Enabled :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortHandoff.Facts.Part0.rq_el2Enabled
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.rq_feature :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortHandoff.Facts.Part0.rq_feature
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.rq_isDebugException :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortHandoff.Facts.Part0.rq_isDebugException
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.rq_isExternalAbort :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortHandoff.Facts.Part0.rq_isExternalAbort
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.rq_isSecondStage :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortHandoff.Facts.Part0.rq_isSecondStage
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.rq_read_hcr :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Walk.Facts.rq_read_hcr
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.rq_read_pstate :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Walk.Facts.rq_read_pstate
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.rq_rme :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortHandoff.Facts.Part0.rq_rme
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.securityAtEL_noRme_ok :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryCatchRuns.Facts.securityAtEL_noRme_ok
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.securityLowerNS :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.LowerSecurity.Facts.securityLowerNS
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.seg2_vo :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Vo.Facts.seg2_vo
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.seg3_spsr :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Spsr.Facts.seg3_spsr
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.seg4_split :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Seg4Split.Facts.seg4_split
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.seg5_split :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Seg5Eq.Facts.seg5_split
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.takeException_cuts :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryCuts.Facts.takeException_cuts
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.takeException_el0_taken :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryLiveness.Facts.takeException_el0_taken
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.takeTail_unfold :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Seg.Facts.takeTail_unfold
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.thisInstrLength_keeps :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Svc.Facts.thisInstrLength_keeps
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.translateAddress_with_fault_shape :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.TranslateFault.Facts.translateAddress_with_fault_shape
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.undefEntry :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.UndefEntry.Facts.undefEntry
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.undefTarget_el2 :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.UndefEntry.Facts.undefTarget_el2
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.undefTarget_eq :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.UndefEntry.Facts.undefTarget_eq
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.upd_full32 :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Catch.Facts.upd_full32
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.userCtx_congr :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortHandoff.Facts.Part0.userCtx_congr
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.usingAArch32_false :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Feat.Facts.usingAArch32_false
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.usingAArch32_nrw0 :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Only.Facts.usingAArch32_nrw0
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.zb32 :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Catch.Facts.zb32
shim_fact IsaWitness.Shim.IsaWitness.Std.Forms.AddSubShift.rd64_agree :=
  IsaWitness.ModelIface.ModelFacts.Kit.AddSubShift.Core.Lemmas.Facts.rd64_agree
shim_fact IsaWitness.Shim.IsaWitness.Std.Forms.AddSubShift.readsList_bti :=
  IsaWitness.ModelIface.ModelFacts.Kit.AddSubShift.Core.Lemmas.Facts.readsList_bti
shim_fact IsaWitness.Shim.IsaWitness.Std.Forms.Branch.hcrxPlan :=
  IsaWitness.ModelIface.ModelFacts.Kit.Branch.GcsPlan.Hcrx.Facts.hcrxPlan
shim_fact IsaWitness.Shim.IsaWitness.Std.Forms.ScalarFP.ProgramEffects.bump :=
  IsaWitness.ModelIface.ModelFacts.Kit.ScalarFP.EffectBounds.Facts.bump
shim_fact IsaWitness.Shim.IsaWitness.Std.Forms.ScalarFP.ProgramEffects.call :=
  IsaWitness.ModelIface.ModelFacts.Kit.ScalarFP.EffectBounds.Facts.call
shim_fact IsaWitness.Shim.IsaWitness.Std.Forms.ScalarFP.ProgramEffects.choose :=
  IsaWitness.ModelIface.ModelFacts.Kit.ScalarFP.EffectBounds.Facts.choose
shim_fact IsaWitness.Shim.IsaWitness.Std.Forms.ScalarFP.ProgramEffects.done :=
  IsaWitness.ModelIface.ModelFacts.Kit.ScalarFP.EffectBounds.Facts.done
shim_fact IsaWitness.Shim.IsaWitness.Std.Forms.ScalarFP.ProgramEffects.peek :=
  IsaWitness.ModelIface.ModelFacts.Kit.ScalarFP.EffectBounds.Facts.peek
shim_fact IsaWitness.Shim.IsaWitness.Std.Forms.ScalarFP.ProgramEffects.raise :=
  IsaWitness.ModelIface.ModelFacts.Kit.ScalarFP.EffectBounds.Facts.raise
shim_fact IsaWitness.Shim.IsaWitness.Std.Forms.ScalarFP.ProgramEffects.setRegs :=
  IsaWitness.ModelIface.ModelFacts.Kit.ScalarFP.EffectBounds.Facts.setRegs
shim_fact IsaWitness.Shim.IsaWitness.Std.Forms.ScalarFP.ProgramEffects.test :=
  IsaWitness.ModelIface.ModelFacts.Kit.ScalarFP.EffectBounds.Facts.test
shim_fact IsaWitness.Shim.IsaWitness.Std.GprResult.frames :=
  IsaWitness.ModelIface.ModelFacts.Kit.GprResult.Facts.frames
shim_fact IsaWitness.Shim.IsaWitness.Std.GprResult.run :=
  IsaWitness.ModelIface.ModelFacts.Kit.GprResult.Facts.run
shim_fact IsaWitness.Shim.IsaWitness.Std.GprResult.write_agree :=
  IsaWitness.ModelIface.ModelFacts.Kit.GprResult.Facts.write_agree
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.CS.armTryCatchG :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.CS.Facts.armTryCatchG
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.CS.assertG :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.CS.Facts.assertG
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.CS.bindE :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.CS.Facts.bindE
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.CS.csClosed :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.CSKeep.Facts.csClosed
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.CS.csKeep_iff :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.CSKeep.Facts.csKeep_iff
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.CS.diteE :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.CS.Facts.diteE
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.CS.diteG :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.CS.Facts.diteG
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.CS.forInIntE :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.CS.Facts.forInIntE
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.CS.forInIntG :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.CS.Facts.forInIntG
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.CS.forInListE :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.CS.Facts.forInListE
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.CS.forInListG :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.CS.Facts.forInListG
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.CS.iteE :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.CS.Facts.iteE
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.CS.iteG :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.CS.Facts.iteG
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.CS.liftE :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.CS.Facts.liftE
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.CS.mapE :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.CS.Facts.mapE
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.CS.mapG :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.CS.Facts.mapG
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.CS.memWriteG :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.CS.Facts.memWriteG
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.CS.monadLiftE :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.CS.Facts.monadLiftE
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.CS.natFixG :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.CS.Facts.natFixG
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.CS.ndrecG :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.CS.Facts.ndrecG
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.CS.pickG :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.CS.Facts.pickG
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.CS.pureE :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.CS.Facts.pureE
