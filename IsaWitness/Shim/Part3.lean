/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Tools.ShimFact
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.NoUserFrames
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
public import IsaWitness.ModelIface.Arch.Interface.Open.FetchCongr
@[expose] public section

/-! D818 shim set, part 3: each `IsaWitness.Shim.<v10 name>` is the ModelFacts/ArchFacts field it
aliases. The one owner of these aliases (Arch and Step import it); `open IsaWitness.Shim` makes the
v10 full names resolve, `open IsaWitness.Shim.<ns>` the short ones. Generated by genshim.py. -/

shim_fact IsaWitness.Shim.IsaWitness.Std.SysTable.Wrappers.fpcr_write :=
  IsaWitness.ModelIface.ModelFacts.Kit.SysTableWrappers.Facts.fpcr_write
shim_fact IsaWitness.Shim.IsaWitness.Std.SysTable.Wrappers.fpsr_read :=
  IsaWitness.ModelIface.ModelFacts.Kit.SysTableWrappers.Facts.fpsr_read
shim_fact IsaWitness.Shim.IsaWitness.Std.SysTable.Wrappers.fpsr_write :=
  IsaWitness.ModelIface.ModelFacts.Kit.SysTableWrappers.Facts.fpsr_write
shim_fact IsaWitness.Shim.IsaWitness.Std.SysTable.Wrappers.nzcv_read :=
  IsaWitness.ModelIface.ModelFacts.Kit.SysTableWrappers.Facts.nzcv_read
shim_fact IsaWitness.Shim.IsaWitness.Std.SysTable.Wrappers.nzcv_write :=
  IsaWitness.ModelIface.ModelFacts.Kit.SysTableWrappers.Facts.nzcv_write
shim_fact IsaWitness.Shim.IsaWitness.Std.SysTable.Wrappers.tpidr_el0_read :=
  IsaWitness.ModelIface.ModelFacts.Kit.SysTableWrappers.Facts.tpidr_el0_read
shim_fact IsaWitness.Shim.IsaWitness.Std.SysTable.Wrappers.tpidr_el0_write :=
  IsaWitness.ModelIface.ModelFacts.Kit.SysTableWrappers.Facts.tpidr_el0_write
shim_fact IsaWitness.Shim.IsaWitness.Std.SysTable.Wrappers.tpidrro_el0_read :=
  IsaWitness.ModelIface.ModelFacts.Kit.SysTableWrappers.Facts.tpidrro_el0_read
shim_fact IsaWitness.Shim.IsaWitness.Std.SysTable.checkSystemAccess_off :=
  IsaWitness.ModelIface.ModelFacts.Kit.SysTableCore.Facts.checkSystemAccess_off
shim_fact IsaWitness.Shim.IsaWitness.Std.SysTable.currentELTail_el0 :=
  IsaWitness.ModelIface.ModelFacts.Kit.SysTableCore.Facts.currentELTail_el0
shim_fact IsaWitness.Shim.IsaWitness.Std.SysTable.enterLift :=
  IsaWitness.ModelIface.ModelFacts.Kit.SysTableCore.Facts.enterLift
shim_fact IsaWitness.Shim.IsaWitness.Std.SysTable.exceptPureBind :=
  IsaWitness.ModelIface.ModelFacts.Kit.SysTableCore.Facts.exceptPureBind
shim_fact IsaWitness.Shim.IsaWitness.Std.SysTable.fpcrRead_gate :=
  IsaWitness.ModelIface.ModelFacts.Kit.SysTableFpGate.Facts.fpcrRead_gate
shim_fact IsaWitness.Shim.IsaWitness.Std.SysTable.fpcrWrite_gate :=
  IsaWitness.ModelIface.ModelFacts.Kit.SysTableFpGate.Facts.fpcrWrite_gate
shim_fact IsaWitness.Shim.IsaWitness.Std.SysTable.fpsrRead_gate :=
  IsaWitness.ModelIface.ModelFacts.Kit.SysTableFpGate.Facts.fpsrRead_gate
shim_fact IsaWitness.Shim.IsaWitness.Std.SysTable.fpsrWrite_gate :=
  IsaWitness.ModelIface.ModelFacts.Kit.SysTableFpGate.Facts.fpsrWrite_gate
shim_fact IsaWitness.Shim.IsaWitness.Std.SysTable.pmuAccessible :=
  IsaWitness.ModelIface.ModelFacts.Kit.Debug.Internal.SysTablePmu.Facts.pmuAccessible
shim_fact IsaWitness.Shim.IsaWitness.Std.SysTable.pmuMask_run :=
  IsaWitness.ModelIface.ModelFacts.Kit.Debug.Internal.SysTablePmu.Facts.pmuMask_run
shim_fact IsaWitness.Shim.IsaWitness.Std.SysTable.rawRead_run :=
  IsaWitness.ModelIface.ModelFacts.Kit.SysTableCore.Facts.rawRead_run
shim_fact IsaWitness.Shim.IsaWitness.Std.SysTable.rawWriteT_restoringXt :=
  IsaWitness.ModelIface.ModelFacts.Kit.SysTableCore.Restoring.Facts.rawWriteT_restoringXt
shim_fact IsaWitness.Shim.IsaWitness.Std.SysTable.rawWrite_restoringXt :=
  IsaWitness.ModelIface.ModelFacts.Kit.SysTableCore.Restoring.Facts.rawWrite_restoringXt
shim_fact IsaWitness.Shim.IsaWitness.Std.SysTable.rawWrite_run :=
  IsaWitness.ModelIface.ModelFacts.Kit.SysTableCore.Facts.rawWrite_run
shim_fact IsaWitness.Shim.IsaWitness.Std.SysTable.runLift :=
  IsaWitness.ModelIface.ModelFacts.Kit.SysTableCore.Facts.runLift
shim_fact IsaWitness.Shim.IsaWitness.Std.SysTable.xSetSpec :=
  IsaWitness.ModelIface.Arch.ArchFacts.SysTableRows.Facts.xSetSpec
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.Proof.EvalTo.bind :=
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Det.Facts.EvalTo_bind
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.Proof.EvalTo.ofDetH :=
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts.EvalTo_ofDetH
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.Proof.EvalTo.pure :=
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Det.Facts.EvalTo_pure
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.Proof.Frame.ev :=
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Run.Facts.Frame_ev
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.Proof.Frame.refl :=
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Run.Facts.Frame_refl
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.Proof.Frame.trans :=
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Run.Facts.Frame_trans
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.Proof.FrameEv.then_upd :=
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts.FrameEv_then_upd
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.Proof.FrameOk.bind :=
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Run.Facts.FrameOk_bind
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.Proof.FrameOk.map :=
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Run.Facts.FrameOk_map
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.Proof.FrameOk.occ :=
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Run.Facts.FrameOk_occ
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.Proof.FrameOk.ofQuiet :=
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Run.Facts.FrameOk_ofQuiet
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.Proof.FrameOk.undefAD :=
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Run.Facts.FrameOk_undefAD
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.Proof.FrameOk.undefAccD :=
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts.FrameOk_undefAccD
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.Proof.FrameOk.undefBool :=
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Run.Facts.FrameOk_undefBool
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.Proof.FrameOk.undefBvAt :=
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Run.Facts.FrameOk_undefBvAt
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.Proof.FrameOk.undefFR :=
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Run.Facts.FrameOk_undefFR
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.Proof.FrameOk.undefSS :=
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts.FrameOk_undefSS
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.Proof.FrameOk.undefTLBL :=
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts.FrameOk_undefTLBL
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.Proof.FrameOk.undefTTWS :=
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts.FrameOk_undefTTWS
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.Proof.FrameOk.unkAD :=
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Run.Facts.FrameOk_unkAD
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.Proof.FrameOk.unkBits :=
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Run.Facts.FrameOk_unkBits
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.Proof.FrameOk.unkTTW :=
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Run.Facts.FrameOk_unkTTW
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.Proof.FrameUpd.then_frame :=
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts.FrameUpd_then_frame
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.Proof.OkAll.bind :=
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Wf.Facts.OkAll_bind
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.Proof.OkAll.ite :=
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Wf.Facts.OkAll_ite
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.Proof.OkAll.pure :=
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Wf.Facts.OkAll_pure
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.Proof.Quiet.bind :=
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Draws.Facts.Quiet_bind
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.Proof.Quiet.boolAt :=
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Draws.Facts.Quiet_boolAt
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.Proof.Quiet.bv :=
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Draws.Facts.Quiet_bv
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.Proof.Quiet.eq :=
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Draws.Facts.Quiet_eq
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.Proof.Quiet.fullAddress :=
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Draws.Facts.Quiet_fullAddress
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.Proof.Quiet.intAt :=
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Draws.Facts.Quiet_intAt
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.Proof.Quiet.physMemRetStatus :=
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Draws.Facts.Quiet_physMemRetStatus
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.Proof.Quiet.pick :=
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Draws.Facts.Quiet_pick
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.Proof.Quiet.pure :=
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Draws.Facts.Quiet_pure
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.Proof.Runs.assert :=
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Run.Facts.Runs_assert
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.Proof.Runs.bind :=
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Run.Facts.Runs_bind
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.Proof.Runs.frameOk :=
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Run.Facts.Runs_frameOk
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.Proof.Runs.ite :=
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Run.Facts.Runs_ite
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.Proof.Runs.mono :=
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Run.Facts.Runs_mono
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.Proof.Runs.occLabel :=
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Run.Facts.Runs_occLabel
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.Proof.Runs.ofEvalTo :=
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts.Runs_ofEvalTo
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.Proof.Runs.pure :=
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Run.Facts.Runs_pure
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.Proof.Runs.quiet :=
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Run.Facts.Runs_quiet
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.Proof.Runs.regsQ :=
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts.Runs_regsQ
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.Proof.Runs.regsRuns :=
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Run.Facts.Runs_regsRuns
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.Proof.RunsE.bind :=
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Run.Facts.RunsE_bind
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.Proof.RunsE.lift :=
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Run.Facts.RunsE_lift
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.Proof.RunsE.liftFrame :=
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Run.Facts.RunsE_liftFrame
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.Proof.RunsE.map :=
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Run.Facts.RunsE_map
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.Proof.RunsE.pure :=
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Run.Facts.RunsE_pure
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.Proof.afAllowed_ok :=
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts.afAllowed_ok
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.Proof.castWidth_toNat :=
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Endian.Facts.castWidth_toNat
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.Proof.cfgAt_facts :=
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts.cfgAt_facts
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.Proof.cfgAt_ns_eq_of_regs :=
  IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.cfgAt_ns_eq_of_regs
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.Proof.cfgAt_regs_only :=
  IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.cfgAt_regs_only
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.Proof.cfgAt_some_of_regs :=
  IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.cfgAt_some_of_regs
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.Proof.createAddress_run :=
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts.createAddress_run
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.Proof.createFaulty_q :=
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts.createFaulty_q
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.Proof.dbAllowed_ok :=
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts.dbAllowed_ok
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.Proof.el2Enabled_det :=
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts.el2Enabled_det
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.Proof.el2Enabled_frame :=
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts.el2Enabled_frame
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.Proof.elUsing_frame :=
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts.elUsing_frame
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.Proof.inScope_same_regs_mem :=
  IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.inScope_same_regs_mem
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.Proof.memAccesses_append :=
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts.memAccesses_append
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.Proof.noFault1_fields_q :=
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts.noFault1_fields_q
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.Proof.noFault1_q :=
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts.noFault1_q
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.Proof.normalNC_run :=
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts.normalNC_run
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.Proof.physMemRead4_ok :=
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Proof.FetchPhysical.Facts.physMemRead4_ok
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.Proof.regsAt_data :=
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts.regsAt_data
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.Proof.s1_body_clamp :=
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts.s1_body_clamp
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.Proof.scope_nonsecure_eval :=
  IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.scope_nonsecure_eval
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.Proof.scope_security :=
  IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.scope_security
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.Proof.sextract_toNat :=
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Endian.Facts.sextract_toNat
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.Proof.translateAddress :=
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts.translateAddress
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.Proof.translateEquiv :=
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts.translateEquiv
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.Proof.txsz_clamp :=
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts.txsz_clamp
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.fAlts_outcome :=
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts.fAlts_outcome
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.readSetLocal :=
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts.readSetLocal
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.translate_cases :=
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts.translate_cases
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.translate_noleaf :=
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts.translate_noleaf
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.translate_ok_shape :=
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts.translate_ok_shape
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.translate_reads :=
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts.translate_reads
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.translate_walkErr :=
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts.translate_walkErr
shim_fact IsaWitness.Shim.IsaWitness.Std.Translate.walkFrom_leaf_read :=
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts.walkFrom_leaf_read
shim_fact IsaWitness.Shim.IsaWitness.Std.UserView.Decode.CacheWalk.OkAt.bind :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Frames.CacheWalkFaultFlow.Facts.OkAt_bind
shim_fact IsaWitness.Shim.IsaWitness.Std.UserView.Decode.CacheWalk.OkAt.ofRuns :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Frames.CacheWalkFaultFlow.Facts.OkAt_ofRuns
shim_fact IsaWitness.Shim.IsaWitness.Std.UserView.Decode.CacheWalk.OkAt.pure :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Frames.CacheWalkFaultFlow.Facts.OkAt_pure
shim_fact IsaWitness.Shim.IsaWitness.Std.UserView.Decode.CacheWalk.OkAt.skip :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Frames.CacheWalkFaultFlow.Facts.OkAt_skip
shim_fact IsaWitness.Shim.IsaWitness.Std.UserView.Decode.CacheWalk.OkE.bind :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Frames.CacheWalkFaultFlow.Facts.OkE_bind
shim_fact IsaWitness.Shim.IsaWitness.Std.UserView.Decode.CacheWalk.OkE.ite :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Frames.CacheWalkFaultFlow.Facts.OkE_ite
shim_fact IsaWitness.Shim.IsaWitness.Std.UserView.Decode.CacheWalk.OkE.lift :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Frames.CacheWalkFaultFlow.Facts.OkE_lift
shim_fact IsaWitness.Shim.IsaWitness.Std.UserView.Decode.CacheWalk.OkE.map :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Frames.CacheWalkFaultFlow.Facts.OkE_map
shim_fact IsaWitness.Shim.IsaWitness.Std.UserView.Decode.CacheWalk.OkE.ofRunsE :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Frames.CacheWalkFaultFlow.Facts.OkE_ofRunsE
shim_fact IsaWitness.Shim.IsaWitness.Std.UserView.Decode.CacheWalk.OkE.pure :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Frames.CacheWalkFaultFlow.Facts.OkE_pure
shim_fact IsaWitness.Shim.IsaWitness.Std.UserView.Decode.CacheWalk.OkE.returned :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Frames.CacheWalkFaultFlow.Facts.OkE_returned
shim_fact IsaWitness.Shim.IsaWitness.Std.UserView.Decode.CacheWalk.OkE.run :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Frames.CacheWalkFaultFlow.Facts.OkE_run
shim_fact IsaWitness.Shim.IsaWitness.Std.UserView.Decode.CacheWalk.OkE.skip :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Frames.CacheWalkFaultFlow.Facts.OkE_skip
shim_fact IsaWitness.Shim.IsaWitness.Std.UserView.Decode.CacheWalk.OkE.until :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Frames.CacheWalkFaultFlow.Facts.OkE_until
shim_fact IsaWitness.Shim.IsaWitness.Std.UserView.Decode.CacheWalk.OkE.untilPost :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Frames.CacheWalkFaultFlow.Facts.OkE_untilPost
shim_fact IsaWitness.Shim.IsaWitness.Std.UserView.Decode.CacheWalk.decodeTable_level :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Frames.CacheWalkFaultLeaves.Facts.Part0.decodeTable_level
shim_fact IsaWitness.Shim.IsaWitness.Std.UserView.Decode.CacheWalk.initialWalk_level :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Frames.CacheWalkFaultLeaves.Facts.Part0.initialWalk_level
shim_fact IsaWitness.Shim.IsaWitness.Std.UserView.Decode.CacheWalk.nextLeaf64_level :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Frames.CacheWalkFaultLeaves.Facts.Part0.nextLeaf64_level
shim_fact IsaWitness.Shim.IsaWitness.Std.UserView.Decode.CacheWalk.nextTable64_level :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Frames.CacheWalkFaultLeaves.Facts.Part0.nextTable64_level
shim_fact IsaWitness.Shim.IsaWitness.Std.UserView.Decode.CacheWalk.permission_fault_fields :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Frames.CacheWalkFaultLeaves.Facts.Part1.permission_fault_fields
shim_fact IsaWitness.Shim.IsaWitness.Std.UserView.Decode.CacheWalk.physRead_noFault :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Frames.CacheWalkFaultLeaves.Facts.Part0.physRead_noFault
shim_fact IsaWitness.Shim.IsaWitness.Std.UserView.Decode.CacheWalk.physWrite_noFault :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Frames.CacheWalkFaultLeaves.Facts.Part0.physWrite_noFault
shim_fact IsaWitness.Shim.IsaWitness.Std.UserView.Decode.CacheWalk.startLevel_bound :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Frames.CacheWalkFaultLeaves.Facts.Part0.startLevel_bound
shim_fact IsaWitness.Shim.IsaWitness.Std.UserView.checkSoftwareStep_off :=
  IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts.checkSoftwareStep_off
shim_fact IsaWitness.Shim.IsaWitness.Std.UserView.execConfig_of_readCfg :=
  IsaWitness.ModelIface.ModelFacts.Kit.UserView.ReadOk.Facts.Part1.execConfig_of_readCfg
shim_fact IsaWitness.Shim.IsaWitness.Std.UserView.fetchWord_physBytes :=
  IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts.fetchWord_physBytes
shim_fact IsaWitness.Shim.IsaWitness.Std.UserView.fetchWord_translateLane :=
  IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts.fetchWord_translateLane
shim_fact IsaWitness.Shim.IsaWitness.Std.UserView.generateNS :=
  IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts.generateNS
shim_fact IsaWitness.Shim.IsaWitness.Std.UserView.ifetchAcc_run :=
  IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts.ifetchAcc_run
shim_fact IsaWitness.Shim.IsaWitness.Std.UserView.memReadP_readCfg :=
  IsaWitness.ModelIface.ModelFacts.Kit.UserView.ReadOk.Facts.Part0.memReadP_readCfg
shim_fact IsaWitness.Shim.IsaWitness.Std.UserView.okResult_singleton :=
  IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts.okResult_singleton
shim_fact IsaWitness.Shim.IsaWitness.Std.UserView.projMem_fetch_update :=
  IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchLocal.Facts.projMem_fetch_update
shim_fact IsaWitness.Shim.IsaWitness.Std.UserView.readCfg_occ :=
  IsaWitness.ModelIface.ModelFacts.Kit.UserView.ReadOk.Facts.Part0.readCfg_occ
shim_fact IsaWitness.Shim.IsaWitness.Std.UserView.translate_ok_gp :=
  IsaWitness.ModelIface.Arch.ArchFacts.Fetch.V22.Facts.translate_ok_gp
shim_fact IsaWitness.Shim.IsaWitness.Std.VectorEnable.askEnabled_run :=
  IsaWitness.ModelIface.ModelFacts.Kit.VectorEnableModel.Facts.askEnabled_run
shim_fact IsaWitness.Shim.IsaWitness.Std.VectorEnable.el0Mode_run :=
  IsaWitness.ModelIface.ModelFacts.Kit.VectorEnable.Facts.el0Mode_run
shim_fact IsaWitness.Shim.IsaWitness.Std.VectorEnable.isOriginalSVEEnabled_run :=
  IsaWitness.ModelIface.ModelFacts.Kit.VectorEnableModel.Facts.isOriginalSVEEnabled_run
shim_fact IsaWitness.Shim.IsaWitness.Std.VectorHalves.getWrite :=
  IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts.getWrite
shim_fact IsaWitness.Shim.IsaWitness.Std.VectorResult.result_run :=
  IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts.result_run
shim_fact IsaWitness.Shim.IsaWitness.Std.ae_bte :=
  IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts.ae_bte
shim_fact IsaWitness.Shim.IsaWitness.Std.ae_take :=
  IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts.ae_take
shim_fact IsaWitness.Shim.IsaWitness.Std.agree_PC :=
  IsaWitness.ModelIface.ModelFacts.Model.Agree.Facts.agree_PC
shim_fact IsaWitness.Shim.IsaWitness.Std.agree_b32 :=
  IsaWitness.ModelIface.ModelFacts.Model.Agree.Facts.agree_b32
shim_fact IsaWitness.Shim.IsaWitness.Std.agree_b64 :=
  IsaWitness.ModelIface.ModelFacts.Model.Agree.Facts.agree_b64
shim_fact IsaWitness.Shim.IsaWitness.Std.agree_bBool :=
  IsaWitness.ModelIface.ModelFacts.Model.Agree.Facts.agree_bBool
shim_fact IsaWitness.Shim.IsaWitness.Std.agree_gpr :=
  IsaWitness.ModelIface.ModelFacts.Model.Agree.Facts.agree_gpr
shim_fact IsaWitness.Shim.IsaWitness.Std.bind_ok :=
  IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts.bind_ok
shim_fact IsaWitness.Shim.IsaWitness.Std.btc_run :=
  IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts.btc_run
shim_fact IsaWitness.Shim.IsaWitness.Std.bteAt_run :=
  IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts.bteAt_run
shim_fact IsaWitness.Shim.IsaWitness.Std.eod_off :=
  IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts.eod_off
shim_fact IsaWitness.Shim.IsaWitness.Std.eod_on_btc :=
  IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts.eod_on_btc
shim_fact IsaWitness.Shim.IsaWitness.Std.feature_run :=
  IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts.feature_run
shim_fact IsaWitness.Shim.IsaWitness.Std.halted_run :=
  IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts.halted_run
shim_fact IsaWitness.Shim.IsaWitness.Std.occLabel_run :=
  IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part0.occLabel_run
shim_fact IsaWitness.Shim.IsaWitness.Std.pstate_get :=
  IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts.pstate_get
shim_fact IsaWitness.Shim.IsaWitness.Std.rset_self :=
  IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Shared.Facts.rset_self
shim_fact IsaWitness.Shim.IsaWitness.Std.sail_ite_apply :=
  IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts.sail_ite_apply
shim_fact IsaWitness.Shim.IsaWitness.Std.skipState_regs :=
  IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part0.skipState_regs
shim_fact IsaWitness.Shim.IsaWitness.Std.thisInstrAddr_run :=
  IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts.thisInstrAddr_run
shim_fact IsaWitness.Shim.IsaWitness.Std.undef_pure :=
  IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts.undef_pure
shim_fact IsaWitness.Shim.IsaWitness.Std.usingAArch32_run :=
  IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts.usingAArch32_run
shim_fact IsaWitness.Shim.IsaWitness.Std.UserView.FetchCongr.cfgAt_Btype :=
  IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open.cfgAt_Btype
shim_fact IsaWitness.Shim.IsaWitness.Std.UserView.FetchCongr.cfgAt_Step :=
  IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open.cfgAt_Step
shim_fact IsaWitness.Shim.IsaWitness.Std.UserView.FetchCongr.cfgAt_Igp :=
  IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open.cfgAt_Igp
shim_fact IsaWitness.Shim.IsaWitness.Std.UserView.FetchCongr.keep_AArch64_S1Enabled :=
  IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open.keep_AArch64_S1Enabled
shim_fact IsaWitness.Shim.IsaWitness.Std.UserView.FetchCongr.keep_CurrentSecurityState :=
  IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open.keep_CurrentSecurityState
shim_fact IsaWitness.Shim.IsaWitness.Std.UserView.FetchCongr.keep_AArch64_GenerateDebugExceptions :=
  IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open.keep_AArch64_GenerateDebugExceptions
shim_fact IsaWitness.Shim.IsaWitness.Std.UserView.FetchCongr.keep_HaltOnBreakpointOrWatchpoint :=
  IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open.keep_HaltOnBreakpointOrWatchpoint
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.catchPre_noUser :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.NoUserFrames.Facts.catchPre_noUser
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.Iesb.entrySyncPlan_noUser :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.NoUserFrames.Facts.entrySyncPlan_noUser
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.Iesb.entrySyncPlan_rmte :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.NoUserFrames.Facts.entrySyncPlan_rmte
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.mz_noUser :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.NoUserFrames.Facts.mz_noUser
shim_fact IsaWitness.Shim.IsaWitness.Std.Exception.mz_osec :=
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.NoUserFrames.Facts.mz_osec
