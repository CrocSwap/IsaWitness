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

/-! D818 shim set, part 2: each `IsaWitness.Shim.<v10 name>` is the ModelFacts/ArchFacts field it
aliases. The one owner of these aliases (Arch and Step import it); `open IsaWitness.Shim` makes the
v10 full names resolve, `open IsaWitness.Shim.<ns>` the short ones. Generated by genshim.py. -/

shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.Store.readAlignGate :=
  IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.MemReadPair.Facts.readAlignGate
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.Store.readAlignment :=
  IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.MemReadPair.Facts.readAlignment
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.Store.readHalf_eq :=
  IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.MemReadPair.Facts.readHalf_eq
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.Store.readPlan_entry :=
  IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.ReadPlanCore.Facts.readPlan_entry
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.Store.readPlan_entry_mem :=
  IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.ReadPlanCore.Facts.readPlan_entry_mem
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.Store.readPlan_length :=
  IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.ReadPlanCore.Facts.readPlan_length
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.Store.readSecond_quantity :=
  IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.MemReadPair.Facts.readSecond_quantity
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.Store.readSingleChunk_run :=
  IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.LoadSingle.Facts.readSingleChunk_run
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.Store.reads_acc_irrel :=
  IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts.reads_acc_irrel
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.Store.runVal_regs :=
  IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts.runVal_regs
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.Store.runs_map :=
  IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts.runs_map
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.Store.runs_of_runVal :=
  IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts.runs_of_runVal
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.Store.sailMemWrite_run :=
  IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts.sailMemWrite_run
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.Store.slice_ne :=
  IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts.slice_ne
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.Store.storeBytes_eq_range :=
  IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts.storeBytes_eq_range
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.Store.storeBytes_getElem?_out :=
  IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts.storeBytes_getElem?_out
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.Store.storePair_run :=
  IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts.storePair_run
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.Store.storeSingle_run :=
  IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts.storeSingle_run
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.Store.transferRead_eq :=
  IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.LoadSingle.Facts.transferRead_eq
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.Store.transferRead_run :=
  IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.LoadSingle.Facts.transferRead_run
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.Store.translate_after_updates :=
  IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts.translate_after_updates
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.Store.unalignedDataLoadFaults_run :=
  IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.MemReadPair.Facts.unalignedDataLoadFaults_run
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.Store.unalignedFaultsL_run :=
  IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.MemReadCross.Facts.unalignedFaultsL_run
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.Store.unalignedFaults_run :=
  IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts.unalignedFaults_run
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.Store.valid_of_okResult :=
  IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreCross.Facts.valid_of_okResult
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.accASIMDProg_run :=
  IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescASIMD.Facts.accASIMDProg_run
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.accDescProg_run :=
  IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescAtomicEL0.Facts.accDescProg_run
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.accGPRProg_run :=
  IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescEL0.Facts.accGPRProg_run
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.adDraw_eq :=
  IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescEL0.Facts.adDraw_eq
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.altSpace0_run :=
  IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.MpamEL0.Facts.altSpace0_run
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.bindME_ok :=
  IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.MpamEL0.Facts.bindME_ok
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.createAccDescExLDST_run :=
  IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescAtomicEL0.Facts.createAccDescExLDST_run
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.createAccDescGPR_run :=
  IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescEL0.Facts.createAccDescGPR_run
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.default_run :=
  IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.MpamEL0.Facts.default_run
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.effEL_cases :=
  IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.MpamEL0.Facts.effEL_cases
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.el2_run :=
  IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.MpamEL0.Facts.el2_run
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.elUsing3_false :=
  IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts.elUsing3_false
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.genMpamCur_run :=
  IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescEL0.Facts.genMpamCur_run
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.genMpamIFetch_run :=
  IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.MpamIFetch.Facts.genMpamIFetch_run
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.isVirtual_run :=
  IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.MpamEL0.Facts.isVirtual_run
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.ite_apply_neg :=
  IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.MpamEL0.Facts.ite_apply_neg
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.ite_apply_pos :=
  IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.MpamEL0.Facts.ite_apply_pos
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.mapV_run :=
  IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.MpamEL0.Facts.mapV_run
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.mpam1_run :=
  IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.MpamEL0.Facts.mpam1_run
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.mpam3_run :=
  IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.MpamEL0.Facts.mpam3_run
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.mpamEnabled_run :=
  IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.MpamEL0.Facts.mpamEnabled_run
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.runME_bind_inr :=
  IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.MpamEL0.Facts.runME_bind_inr
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.runME_bind_ok :=
  IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.MpamEL0.Facts.runME_bind_ok
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.runME_lift_ok :=
  IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.MpamEL0.Facts.runME_lift_ok
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.security0State_eq :=
  IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.MpamEL0.Facts.security0State_eq
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.security0_ne_root :=
  IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.MpamEL0.Facts.security0_ne_root
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.securityStateAtEL0_run :=
  IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts.securityStateAtEL0_run
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.securityStateAtEL_run' :=
  IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescEL0.Facts.securityStateAtEL_run'
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.skipState_append :=
  IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.MpamEL0.Facts.skipState_append
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.skipState_cons :=
  IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.MpamEL0.Facts.skipState_cons
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.skipState_nil' :=
  IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.MpamEL0.Facts.skipState_nil'
shim_fact IsaWitness.Shim.IsaWitness.Std.MemStep.memReady_decode :=
  IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.MemStep.Facts.memReady_decode
shim_fact IsaWitness.Shim.IsaWitness.Std.MemStep.memReady_of :=
  IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.MemStep.Facts.memReady_of
shim_fact IsaWitness.Shim.IsaWitness.Std.Memory.config_occ :=
  IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.GcsPush.Facts.config_occ
shim_fact IsaWitness.Shim.IsaWitness.Std.ModelGen.run_AccessDescriptor :=
  IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part1.Facts.ModelGen_run_AccessDescriptor
shim_fact IsaWitness.Shim.IsaWitness.Std.ModelGen.run_ExceptionRecord :=
  IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part1.Facts.ModelGen_run_ExceptionRecord
shim_fact IsaWitness.Shim.IsaWitness.Std.ModelGen.run_PASpace :=
  IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part0.Facts.ModelGen_run_PASpace
shim_fact IsaWitness.Shim.IsaWitness.Std.ProfOp.run_speOnIsb :=
  IsaWitness.ModelIface.ModelFacts.Kit.Debug.Internal.IsbProfileRun.Facts.ProfOp_run_speOnIsb
shim_fact IsaWitness.Shim.IsaWitness.Std.Prog.run_bump :=
  IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1.run_bump
shim_fact IsaWitness.Shim.IsaWitness.Std.Prog.run_call :=
  IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1.run_call
shim_fact IsaWitness.Shim.IsaWitness.Std.Prog.run_choose :=
  IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1.run_choose
shim_fact IsaWitness.Shim.IsaWitness.Std.Prog.run_done :=
  IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1.run_done
shim_fact IsaWitness.Shim.IsaWitness.Std.Prog.run_peek :=
  IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1.run_peek
shim_fact IsaWitness.Shim.IsaWitness.Std.Prog.run_raise :=
  IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1.run_raise
shim_fact IsaWitness.Shim.IsaWitness.Std.Prog.run_setRegs :=
  IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1.run_setRegs
shim_fact IsaWitness.Shim.IsaWitness.Std.Prog.run_skip :=
  IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1.run_skip
shim_fact IsaWitness.Shim.IsaWitness.Std.Prog.run_test :=
  IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1.run_test
shim_fact IsaWitness.Shim.IsaWitness.Std.Prog.thenProg_run :=
  IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Sequence.Facts.thenProg_run
shim_fact IsaWitness.Shim.IsaWitness.Std.RangeFold.mem_bounds :=
  IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts.mem_bounds
shim_fact IsaWitness.Shim.IsaWitness.Std.RangeFold.mem_boundsFrom :=
  IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts.mem_boundsFrom
shim_fact IsaWitness.Shim.IsaWitness.Std.RangeFold.runIndexed :=
  IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts.runIndexed
shim_fact IsaWitness.Shim.IsaWitness.Std.RangeTransfer.model_run :=
  IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.RangeTransfer.Facts.model_run
shim_fact IsaWitness.Shim.IsaWitness.Std.RangeTransfer.program_property :=
  IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.RangeTransfer.Facts.program_property
shim_fact IsaWitness.Shim.IsaWitness.Std.ReadyBtiStep.preparedConfig :=
  IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts.preparedConfig
shim_fact IsaWitness.Shim.IsaWitness.Std.Regime.bind_okS :=
  IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts.bind_okS
shim_fact IsaWitness.Shim.IsaWitness.Std.Regime.bit1_cases :=
  IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts.bit1_cases
shim_fact IsaWitness.Shim.IsaWitness.Std.Regime.bit2_cases :=
  IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts.bit2_cases
shim_fact IsaWitness.Shim.IsaWitness.Std.Regime.branchAddr0_regs :=
  IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts.branchAddr0_regs
shim_fact IsaWitness.Shim.IsaWitness.Std.Regime.bump_regs :=
  IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts.bump_regs
shim_fact IsaWitness.Shim.IsaWitness.Std.Regime.effTbi0_regs :=
  IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts.effTbi0_regs
shim_fact IsaWitness.Shim.IsaWitness.Std.Regime.effTbi0_run :=
  IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts.effTbi0_run
shim_fact IsaWitness.Shim.IsaWitness.Std.Regime.effTbiOk_of :=
  IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts.effTbiOk_of
shim_fact IsaWitness.Shim.IsaWitness.Std.Regime.el2Enabled_regs :=
  IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts.el2Enabled_regs
shim_fact IsaWitness.Shim.IsaWitness.Std.Regime.el2Enabled_run :=
  IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts.el2Enabled_run
shim_fact IsaWitness.Shim.IsaWitness.Std.Regime.el2_ne :=
  IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts.el2_ne
shim_fact IsaWitness.Shim.IsaWitness.Std.Regime.el3_ne :=
  IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts.el3_ne
shim_fact IsaWitness.Shim.IsaWitness.Std.Regime.elIsInHost0_regs :=
  IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts.elIsInHost0_regs
shim_fact IsaWitness.Shim.IsaWitness.Std.Regime.elIsInHost0_run :=
  IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts.elIsInHost0_run
shim_fact IsaWitness.Shim.IsaWitness.Std.Regime.elK_regs :=
  IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts.elK_regs
shim_fact IsaWitness.Shim.IsaWitness.Std.Regime.elK_run :=
  IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts.elK_run
shim_fact IsaWitness.Shim.IsaWitness.Std.Regime.elUsing_false :=
  IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts.elUsing_false
shim_fact IsaWitness.Shim.IsaWitness.Std.Regime.elUsing_regs :=
  IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts.elUsing_regs
shim_fact IsaWitness.Shim.IsaWitness.Std.Regime.elUsing_run :=
  IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts.elUsing_run
shim_fact IsaWitness.Shim.IsaWitness.Std.Regime.haveAArch32EL_false :=
  IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts.haveAArch32EL_false
shim_fact IsaWitness.Shim.IsaWitness.Std.Regime.haveAArch32EL_run :=
  IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts.haveAArch32EL_run
shim_fact IsaWitness.Shim.IsaWitness.Std.Regime.haveAArch64_run :=
  IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts.haveAArch64_run
shim_fact IsaWitness.Shim.IsaWitness.Std.Regime.haveEL_run :=
  IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts.haveEL_run
shim_fact IsaWitness.Shim.IsaWitness.Std.Regime.isSecureBelowEL3_regs :=
  IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts.isSecureBelowEL3_regs
shim_fact IsaWitness.Shim.IsaWitness.Std.Regime.isSecureBelowEL3_run :=
  IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts.isSecureBelowEL3_run
shim_fact IsaWitness.Shim.IsaWitness.Std.Regime.isSecureEL2Enabled_regs :=
  IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts.isSecureEL2Enabled_regs
shim_fact IsaWitness.Shim.IsaWitness.Std.Regime.isSecureEL2Enabled_run :=
  IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts.isSecureEL2Enabled_run
shim_fact IsaWitness.Shim.IsaWitness.Std.Regime.pure_apply :=
  IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts.pure_apply
shim_fact IsaWitness.Shim.IsaWitness.Std.Regime.s1Regime0_cases :=
  IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts.s1Regime0_cases
shim_fact IsaWitness.Shim.IsaWitness.Std.Regime.s1Regime0_ne :=
  IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts.s1Regime0_ne
shim_fact IsaWitness.Shim.IsaWitness.Std.Regime.s1Regime0_regs :=
  IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts.s1Regime0_regs
shim_fact IsaWitness.Shim.IsaWitness.Std.Regime.s1Regime0_run :=
  IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts.s1Regime0_run
shim_fact IsaWitness.Shim.IsaWitness.Std.Regime.secureOnly_run :=
  IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts.secureOnly_run
shim_fact IsaWitness.Shim.IsaWitness.Std.Regime.unknownBool_run :=
  IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts.unknownBool_run
shim_fact IsaWitness.Shim.IsaWitness.Std.Regs.sp_read_el0 :=
  IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Facts.sp_read_el0
shim_fact IsaWitness.Shim.IsaWitness.Std.Regs.x_read16_total_spec :=
  IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts.x_read16_total_spec
shim_fact IsaWitness.Shim.IsaWitness.Std.Regs.x_read32_total_spec :=
  IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts.x_read32_total_spec
shim_fact IsaWitness.Shim.IsaWitness.Std.Regs.x_read64_total_spec :=
  IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts.x_read64_total_spec
shim_fact IsaWitness.Shim.IsaWitness.Std.Regs.x_read8_total_spec :=
  IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts.x_read8_total_spec
shim_fact IsaWitness.Shim.IsaWitness.Std.Regs.x_write32_total_spec :=
  IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts.x_write32_total_spec
shim_fact IsaWitness.Shim.IsaWitness.Std.Regs.x_write64_total_spec :=
  IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts.x_write64_total_spec
shim_fact IsaWitness.Shim.IsaWitness.Std.Shadow.c27cLimit_debugCountLimit :=
  IsaWitness.ModelIface.Arch.ArchFacts.Shadow.DebugLimit.Facts.c27cLimit_debugCountLimit
shim_fact IsaWitness.Shim.IsaWitness.Std.SimdAccess.agree_features :=
  IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts.agree_features
shim_fact IsaWitness.Shim.IsaWitness.Std.SimdAccess.agree_pstateField :=
  IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts.agree_pstateField
shim_fact IsaWitness.Shim.IsaWitness.Std.SimdAccess.askEL2_run :=
  IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts.askEL2_run
shim_fact IsaWitness.Shim.IsaWitness.Std.SimdAccess.askHost_run :=
  IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts.askHost_run
shim_fact IsaWitness.Shim.IsaWitness.Std.SimdAccess.checkAdvSimd_run :=
  IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts.checkAdvSimd_run
shim_fact IsaWitness.Shim.IsaWitness.Std.SimdAccess.checkFPEnabled_regs :=
  IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts.checkFPEnabled_regs
shim_fact IsaWitness.Shim.IsaWitness.Std.SimdAccess.checkFpen_run :=
  IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts.checkFpen_run
shim_fact IsaWitness.Shim.IsaWitness.Std.SimdAccess.el2EnabledSites :=
  IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts.el2EnabledSites
shim_fact IsaWitness.Shim.IsaWitness.Std.SimdAccess.el2Query_run :=
  IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts.el2Query_run
shim_fact IsaWitness.Shim.IsaWitness.Std.SimdAccess.el3Priority_run :=
  IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts.el3Priority_run
shim_fact IsaWitness.Shim.IsaWitness.Std.SimdAccess.el3TrapUndefined_run :=
  IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts.el3TrapUndefined_run
shim_fact IsaWitness.Shim.IsaWitness.Std.SimdAccess.elUsingSites :=
  IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts.elUsingSites
shim_fact IsaWitness.Shim.IsaWitness.Std.SimdAccess.exceptionSyndrome_run :=
  IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts.exceptionSyndrome_run
shim_fact IsaWitness.Shim.IsaWitness.Std.SimdAccess.fpTrap_result :=
  IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts.fpTrap_result
shim_fact IsaWitness.Shim.IsaWitness.Std.SimdAccess.haveEL2_eq :=
  IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts.haveEL2_eq
shim_fact IsaWitness.Shim.IsaWitness.Std.SimdAccess.haveEL3_eq :=
  IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts.haveEL3_eq
shim_fact IsaWitness.Shim.IsaWitness.Std.SimdAccess.isInHost_run :=
  IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts.isInHost_run
shim_fact IsaWitness.Shim.IsaWitness.Std.SimdAccess.lift_ok :=
  IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts.lift_ok
shim_fact IsaWitness.Shim.IsaWitness.Std.SimdAccess.lift_read :=
  IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts.lift_read
shim_fact IsaWitness.Shim.IsaWitness.Std.SimdAccess.syndrome_regs :=
  IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts.syndrome_regs
shim_fact IsaWitness.Shim.IsaWitness.Std.SimdLength.currentLength_run :=
  IsaWitness.ModelIface.ModelFacts.Kit.SimdLengthQuery.Facts.currentLength_run
shim_fact IsaWitness.Shim.IsaWitness.Std.SimdLength.currentNSVL_run :=
  IsaWitness.ModelIface.ModelFacts.Kit.SimdLengthQuery.Facts.currentNSVL_run
shim_fact IsaWitness.Shim.IsaWitness.Std.SimdLength.currentSVL_run :=
  IsaWitness.ModelIface.ModelFacts.Kit.SimdLengthQuery.Facts.currentSVL_run
shim_fact IsaWitness.Shim.IsaWitness.Std.SimdLength.implementedNonStreaming_run :=
  IsaWitness.ModelIface.ModelFacts.Kit.SimdLength.Facts.implementedNonStreaming_run
shim_fact IsaWitness.Shim.IsaWitness.Std.SimdLength.implementedStreaming_run :=
  IsaWitness.ModelIface.ModelFacts.Kit.SimdLength.Facts.implementedStreaming_run
shim_fact IsaWitness.Shim.IsaWitness.Std.SimdLength.intCastMin :=
  IsaWitness.ModelIface.ModelFacts.Kit.SimdLengthQuery.Facts.intCastMin
shim_fact IsaWitness.Shim.IsaWitness.Std.SimdLength.lengthSetup_run :=
  IsaWitness.ModelIface.ModelFacts.Kit.SimdLengthQuery.Facts.lengthSetup_run
shim_fact IsaWitness.Shim.IsaWitness.Std.SimdLength.require_run :=
  IsaWitness.ModelIface.ModelFacts.Kit.SimdLengthQuery.Facts.require_run
shim_fact IsaWitness.Shim.IsaWitness.Std.SimdLength.roundedLength_valid :=
  IsaWitness.ModelIface.ModelFacts.Kit.SimdLengthQuery.Facts.roundedLength_valid
shim_fact IsaWitness.Shim.IsaWitness.Std.SimdReg.agree_Z :=
  IsaWitness.ModelIface.ModelFacts.Kit.SimdReg.Facts.agree_Z
shim_fact IsaWitness.Shim.IsaWitness.Std.SimdReg.agree_bInt :=
  IsaWitness.ModelIface.ModelFacts.Kit.SimdVectorStore.Facts.agree_bInt
shim_fact IsaWitness.Shim.IsaWitness.Std.SimdReg.updateZ_frames :=
  IsaWitness.ModelIface.ModelFacts.Kit.SimdReg.Facts.updateZ_frames
shim_fact IsaWitness.Shim.IsaWitness.Std.SimdReg.vectorUpdate_eq :=
  IsaWitness.ModelIface.ModelFacts.Kit.SimdReg.Facts.vectorUpdate_eq
shim_fact IsaWitness.Shim.IsaWitness.Std.SummaryPhase0.Gen.armTryCatchG :=
  IsaWitness.ModelIface.ModelFacts.Model.Summary.Gen.Facts.armTryCatchG
shim_fact IsaWitness.Shim.IsaWitness.Std.SummaryPhase0.Gen.forInListE :=
  IsaWitness.ModelIface.ModelFacts.Model.Summary.Gen.Facts.forInListE
shim_fact IsaWitness.Shim.IsaWitness.Std.SummaryPhase0.Gen.forInListG :=
  IsaWitness.ModelIface.ModelFacts.Model.Summary.Gen.Facts.forInListG
shim_fact IsaWitness.Shim.IsaWitness.Std.SummaryPhase0.Gen.liftE :=
  IsaWitness.ModelIface.ModelFacts.Model.Summary.Gen.Facts.liftE
shim_fact IsaWitness.Shim.IsaWitness.Std.SummaryPhase0.Gen.natFixG :=
  IsaWitness.ModelIface.ModelFacts.Model.Summary.Gen.Facts.natFixG
shim_fact IsaWitness.Shim.IsaWitness.Std.SummaryPhase0.Gen.runME :=
  IsaWitness.ModelIface.ModelFacts.Model.Summary.Gen.Facts.runME
shim_fact IsaWitness.Shim.IsaWitness.Std.SummaryPhase0.Gen.sailTryCatchG :=
  IsaWitness.ModelIface.ModelFacts.Model.Summary.Gen.Facts.sailTryCatchG
shim_fact IsaWitness.Shim.IsaWitness.Std.SummaryPhase0.Gen.sqrtG :=
  IsaWitness.ModelIface.ModelFacts.Model.Summary.Gen.Facts.sqrtG
shim_fact IsaWitness.Shim.IsaWitness.Std.SummaryPhase0.Gen.throwE :=
  IsaWitness.ModelIface.ModelFacts.Model.Summary.Gen.Facts.throwE
shim_fact IsaWitness.Shim.IsaWitness.Std.SummaryPhase0.Gen.untilG :=
  IsaWitness.ModelIface.ModelFacts.Model.Summary.Gen.Facts.untilG
shim_fact IsaWitness.Shim.IsaWitness.Std.SummaryPhase0.Gen.writeBytesG :=
  IsaWitness.ModelIface.ModelFacts.Model.Summary.Gen.Facts.writeBytesG
shim_fact IsaWitness.Shim.IsaWitness.Std.SveAccess.enterTrap_run :=
  IsaWitness.ModelIface.ModelFacts.Kit.SveAccess.Trap.Facts.enterTrap_run
shim_fact IsaWitness.Shim.IsaWitness.Std.SysTable.Wrappers.dczid_el0_read :=
  IsaWitness.ModelIface.ModelFacts.Kit.SysTableWrappers.Facts.dczid_el0_read
shim_fact IsaWitness.Shim.IsaWitness.Std.SysTable.Wrappers.fpcr_read :=
  IsaWitness.ModelIface.ModelFacts.Kit.SysTableWrappers.Facts.fpcr_read
