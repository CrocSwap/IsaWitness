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

/-! D818 shim set, part 1: each `IsaWitness.Shim.<v10 name>` is the ModelFacts/ArchFacts field it
aliases. The one owner of these aliases (Arch and Step import it); `open IsaWitness.Shim` makes the
v10 full names resolve, `open IsaWitness.Shim.<ns>` the short ones. Generated by genshim.py. -/

shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.CS.rangeG :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.CS.Facts.rangeG
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.CS.realG :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.CS.Facts.realG
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.CS.runME :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.CS.Facts.runME
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.CS.runSME :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.CS.Facts.runSME
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.CS.sailTryCatchG :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.CS.Facts.sailTryCatchG
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.CS.sqrtG :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.CS.Facts.sqrtG
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.CS.throwE :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.CS.Facts.throwE
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.CS.throwSME :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.CS.Facts.throwSME
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.CS.untilE :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.CS.Facts.untilE
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.CS.untilG :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.CS.Facts.untilG
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.CS.whileE :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.CS.Facts.whileE
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.CS.whileG :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.CS.Facts.whileG
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.CS.writeBytesG :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.CS.Facts.writeBytesG
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.CS.writeRegK :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.CSKeep.Facts.writeRegK
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.RL.armTryCatchG :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.RL.Facts.armTryCatchG
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.RL.assertG :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.RL.Facts.assertG
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.RL.bindE :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.RL.Facts.bindE
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.RL.diteE :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.RL.Facts.diteE
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.RL.diteG :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.RL.Facts.diteG
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.RL.forInIntE :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.RL.Facts.forInIntE
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.RL.forInIntG :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.RL.Facts.forInIntG
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.RL.forInListE :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.RL.Facts.forInListE
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.RL.forInListG :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.RL.Facts.forInListG
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.RL.iteE :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.RL.Facts.iteE
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.RL.iteG :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.RL.Facts.iteG
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.RL.liftE :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.RL.Facts.liftE
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.RL.mapE :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.RL.Facts.mapE
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.RL.mapG :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.RL.Facts.mapG
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.RL.memWriteG :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.RL.Facts.memWriteG
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.RL.monadLiftE :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.RL.Facts.monadLiftE
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.RL.natFixG :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.RL.Facts.natFixG
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.RL.ndrecG :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.RL.Facts.ndrecG
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.RL.pickG :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.RL.Facts.pickG
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.RL.pureE :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.RL.Facts.pureE
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.RL.rangeG :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.RL.Facts.rangeG
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.RL.realG :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.RL.Facts.realG
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.RL.runME :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.RL.Facts.runME
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.RL.runSME :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.RL.Facts.runSME
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.RL.sailTryCatchG :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.RL.Facts.sailTryCatchG
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.RL.sqrtG :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.RL.Facts.sqrtG
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.RL.throwE :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.RL.Facts.throwE
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.RL.throwSME :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.RL.Facts.throwSME
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.RL.untilE :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.RL.Facts.untilE
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.RL.untilG :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.RL.Facts.untilG
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.RL.whileE :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.RL.Facts.whileE
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.RL.whileG :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.RL.Facts.whileG
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.RL.writeBytesG :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.RL.Facts.writeBytesG
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.UserOnly.bindEarly :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.UserOnly.Generator.Facts.bindEarly
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.UserOnly.bindUser :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.UserOnly.Primitives.Facts.bindUser
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.UserOnly.iteUser :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.UserOnly.Primitives.Facts.iteUser
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.UserOnly.liftEarly :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.UserOnly.Generator.Facts.liftEarly
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.UserOnly.ofAlwaysOk :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.UserOnly.Contracts.Facts.ofAlwaysOk
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.UserOnly.ok_of_userOnly_of_noUser :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.UserOnly.Success.Facts.ok_of_userOnly_of_noUser
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.UserOnly.pureEarly :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.UserOnly.Generator.Facts.pureEarly
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.UserOnly.pureUser :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.UserOnly.Primitives.Facts.pureUser
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.UserOnly.readBytesBacked :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.UserOnly.Primitives.Facts.readBytesBacked
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.UserOnly.readUser :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.UserOnly.Primitives.Facts.readUser
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.UserOnly.runUserSME :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.UserOnly.Generator.Facts.runUserSME
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.UserOnly.runs_iff :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.UserOnly.Contracts.Facts.runs_iff
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.UserOnly.throwEarly :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.UserOnly.Generator.Facts.throwEarly
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.UserOnly.userOnly_iff :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.UserOnly.Contracts.Facts.userOnly_iff
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.UserOnly.writeUser :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.UserOnly.Primitives.Facts.writeUser
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.WKeep.of_eq :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.WKeep.Facts.of_eq
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.WKeep.run_eq :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.WKeep.Facts.run_eq
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.WKeep.wClosed :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.WKeep.Facts.wClosed
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.WKeep.wKeep_iff :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.WKeep.Facts.wKeep_iff
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Closure.WKeep.writeRegW :=
  IsaWitness.ModelIface.ModelFacts.Model.Closure.WKeep.Facts.writeRegW
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Core.FuelLoops.until_eq :=
  IsaWitness.ModelIface.ModelFacts.Kit.Core.FuelLoops.Facts.until_eq
shim_fact IsaWitness.Shim.IsaWitness.Std.Kit.Core.ObservationFrame.preserves_of_eq :=
  IsaWitness.ModelIface.ModelFacts.Kit.Core.PreservesOn.Facts.preserves_of_eq
shim_fact IsaWitness.Shim.IsaWitness.Std.LdstKit.BigEnd.bigEndProg_reads :=
  IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.BigEndian.Facts.bigEndProg_reads
shim_fact IsaWitness.Shim.IsaWitness.Std.LdstKit.BigEnd.bigEndProg_run :=
  IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.BigEndian.Facts.bigEndProg_run
shim_fact IsaWitness.Shim.IsaWitness.Std.LdstKit.BigEnd.bigEndState_regs :=
  IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.BigEndian.Facts.bigEndState_regs
shim_fact IsaWitness.Shim.IsaWitness.Std.LdstKit.BigEnd.bigEndian_run :=
  IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.BigEndian.Facts.bigEndian_run
shim_fact IsaWitness.Shim.IsaWitness.Std.LdstKit.BigEnd.bigEndian_run' :=
  IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.BigEndian.Facts.bigEndian_run'
shim_fact IsaWitness.Shim.IsaWitness.Std.LdstKit.StructureSize.valid :=
  IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.SIMDStructureLane.Facts.StructureSize_valid
shim_fact IsaWitness.Shim.IsaWitness.Std.LdstKit.VectorTransferSize.width :=
  IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.SIMDFP.Facts.Part1.width
shim_fact IsaWitness.Shim.IsaWitness.Std.LdstKit.accGPR0_agree :=
  IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Reads.Facts.accGPR0_agree
shim_fact IsaWitness.Shim.IsaWitness.Std.LdstKit.accGPRProg_reads :=
  IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Reads.Facts.accGPRProg_reads
shim_fact IsaWitness.Shim.IsaWitness.Std.LdstKit.accSites_agree :=
  IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Reads.Facts.accSites_agree
shim_fact IsaWitness.Shim.IsaWitness.Std.LdstKit.atomicLd_run :=
  IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Atomic.Facts.atomicLd_run
shim_fact IsaWitness.Shim.IsaWitness.Std.LdstKit.baseProg_run :=
  IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Ordered.Facts.baseProg_run
shim_fact IsaWitness.Shim.IsaWitness.Std.LdstKit.bigEndian_run :=
  IsaWitness.ModelIface.Arch.ArchFacts.LoadStore.Pair.Facts.bigEndian_run
shim_fact IsaWitness.Shim.IsaWitness.Std.LdstKit.bind_dead :=
  IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Single.Facts.bind_dead
shim_fact IsaWitness.Shim.IsaWitness.Std.LdstKit.bump_fx :=
  IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Effects.Facts.bump_fx
shim_fact IsaWitness.Shim.IsaWitness.Std.LdstKit.exclStoreSingle_run :=
  IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Exclusive.Facts.exclStoreSingle_run
shim_fact IsaWitness.Shim.IsaWitness.Std.LdstKit.frozenStructure_eq :=
  IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.SIMDStructure.Facts.frozenStructure_eq
shim_fact IsaWitness.Shim.IsaWitness.Std.LdstKit.gpr_mem :=
  IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Reads.Facts.gpr_mem
shim_fact IsaWitness.Shim.IsaWitness.Std.LdstKit.ldstReads_bti :=
  IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Reads.Facts.ldstReads_bti
shim_fact IsaWitness.Shim.IsaWitness.Std.LdstKit.loadProg_fx :=
  IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Effects.Facts.loadProg_fx
shim_fact IsaWitness.Shim.IsaWitness.Std.LdstKit.loadProg_reads :=
  IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Writeback.Facts.loadProg_reads
shim_fact IsaWitness.Shim.IsaWitness.Std.LdstKit.memReady_regs :=
  IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.WbDecode.Facts.memReady_regs
shim_fact IsaWitness.Shim.IsaWitness.Std.LdstKit.memSet1_ok_el0 :=
  IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.PairFrames.Facts.memSet1_ok_el0
shim_fact IsaWitness.Shim.IsaWitness.Std.LdstKit.memSet_ok_el0 :=
  IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.PairFrames.Facts.memSet_ok_el0
shim_fact IsaWitness.Shim.IsaWitness.Std.LdstKit.nop_run :=
  IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.WbDecode.Facts.nop_run
shim_fact IsaWitness.Shim.IsaWitness.Std.LdstKit.rank_cases :=
  IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.WbDecode.Facts.rank_cases
shim_fact IsaWitness.Shim.IsaWitness.Std.LdstKit.read_ok_el0 :=
  IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Writeback.Facts.read_ok_el0
shim_fact IsaWitness.Shim.IsaWitness.Std.LdstKit.regime0Sites_agree :=
  IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Reads.Facts.regime0Sites_agree
shim_fact IsaWitness.Shim.IsaWitness.Std.LdstKit.s1Regime0_run' :=
  IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts.s1Regime0_run'
shim_fact IsaWitness.Shim.IsaWitness.Std.LdstKit.sctlr0_agree :=
  IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Reads.Facts.sctlr0_agree
shim_fact IsaWitness.Shim.IsaWitness.Std.LdstKit.sctlr1_run :=
  IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts.sctlr1_run
shim_fact IsaWitness.Shim.IsaWitness.Std.LdstKit.sctlrRead_run :=
  IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts.sctlrRead_run
shim_fact IsaWitness.Shim.IsaWitness.Std.LdstKit.setX_fx :=
  IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Effects.Facts.setX_fx
shim_fact IsaWitness.Shim.IsaWitness.Std.LdstKit.skipState_append :=
  IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts.skipState_append
shim_fact IsaWitness.Shim.IsaWitness.Std.LdstKit.spCheckProg_run :=
  IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts.spCheckProg_run
shim_fact IsaWitness.Shim.IsaWitness.Std.LdstKit.speSIMDFP_frames :=
  IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.SIMDFP.Facts.Part0.speSIMDFP_frames
shim_fact IsaWitness.Shim.IsaWitness.Std.LdstKit.speTail_fx :=
  IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Effects.Facts.speTail_fx
shim_fact IsaWitness.Shim.IsaWitness.Std.LdstKit.speTail_reads :=
  IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Reads.Facts.speTail_reads
shim_fact IsaWitness.Shim.IsaWitness.Std.LdstKit.speTail_run :=
  IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Single.Facts.speTail_run
shim_fact IsaWitness.Shim.IsaWitness.Std.LdstKit.spe_frames :=
  IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Single.Facts.spe_frames
shim_fact IsaWitness.Shim.IsaWitness.Std.LdstKit.storeDataProg_reads :=
  IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Writeback.Facts.storeDataProg_reads
shim_fact IsaWitness.Shim.IsaWitness.Std.LdstKit.storeProg_fx :=
  IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Effects.Facts.storeProg_fx
shim_fact IsaWitness.Shim.IsaWitness.Std.LdstKit.storeProg_reads :=
  IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Writeback.Facts.storeProg_reads
shim_fact IsaWitness.Shim.IsaWitness.Std.LdstKit.store_ok_el0 :=
  IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.SIMDFPPairFrames.Facts.store_ok_el0
shim_fact IsaWitness.Shim.IsaWitness.Std.LdstKit.sysEq_of_agree :=
  IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Reads.Facts.sysEq_of_agree
shim_fact IsaWitness.Shim.IsaWitness.Std.LdstKit.toReadsList :=
  IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Reads.Facts.toReadsList
shim_fact IsaWitness.Shim.IsaWitness.Std.LdstKit.unknown_run :=
  IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Writeback.Facts.unknown_run
shim_fact IsaWitness.Shim.IsaWitness.Std.LdstKit.wbTailSP_run :=
  IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Writeback.Facts.wbTailSP_run
shim_fact IsaWitness.Shim.IsaWitness.Std.LdstKit.wbTailX_run :=
  IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Writeback.Facts.wbTailX_run
shim_fact IsaWitness.Shim.IsaWitness.Std.LdstKit.wbTail_fx :=
  IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Effects.Facts.wbTail_fx
shim_fact IsaWitness.Shim.IsaWitness.Std.LdstKit.wbTail_reads :=
  IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Writeback.Facts.wbTail_reads
shim_fact IsaWitness.Shim.IsaWitness.Std.LdstKit.wbld_pair :=
  IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.WbDecode.Facts.wbld_pair
shim_fact IsaWitness.Shim.IsaWitness.Std.LdstKit.x_frames :=
  IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Single.Facts.x_frames
shim_fact IsaWitness.Shim.IsaWitness.Std.Loc.copy_frame :=
  IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Copy.Facts.Loc_copy_frame
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.ExclusiveMonitor.exclusiveMonitorsPass_run :=
  IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.ExclusiveMonitor.Facts.exclusiveMonitorsPass_run
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.ExclusiveMonitor.passAt_run :=
  IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.ExclusiveMonitor.Facts.passAt_run
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.ExclusiveMonitor.setExclusiveMonitors_run :=
  IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.ExclusiveMonitor.Facts.setExclusiveMonitors_run
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.Store.Atomic.bigEndFalse :=
  IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.Atomic.Facts.bigEndFalse
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.Store.Atomic.castWord :=
  IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.Atomic.Facts.castWord
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.Store.Atomic.dataAfterRead :=
  IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.Atomic.Facts.dataAfterRead
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.Store.Atomic.dataRead :=
  IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.Atomic.Facts.dataRead
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.Store.Atomic.deadWord :=
  IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.Atomic.Facts.deadWord
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.Store.Atomic.modelResultMatcher :=
  IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.Atomic.Facts.modelResultMatcher
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.Store.Atomic.narrowWord :=
  IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.Atomic.Facts.narrowWord
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.Store.DataLoadAcc.be :=
  IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.MemReadCross.Facts.DataLoadAcc_be
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.Store.FrameOk.undefBV :=
  IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts.FrameOk_undefBV
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.Store.FrameOk.undefConstraint :=
  IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts.FrameOk_undefConstraint
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.Store.FrameOk.undefPMRS :=
  IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts.FrameOk_undefPMRS
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.Store.ReadPost.before :=
  IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts.ReadPost_before
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.Store.ReadPost.cast :=
  IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts.ReadPost_cast
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.Store.Runs.ofOk :=
  IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts.Runs_ofOk
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.Store.StoreAcc.be :=
  IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts.StoreAcc_be
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.Store.StorePost.before :=
  IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts.StorePost_before
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.Store.addInt_natCast :=
  IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts.addInt_natCast
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.Store.alignedGprReadCall :=
  IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.ExclusivePayload.Facts.alignedGprReadCall
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.Store.alignmentEnforced_det :=
  IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts.alignmentEnforced_det
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.Store.applyUpdate_isSome :=
  IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts.applyUpdate_isSome
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.Store.byte_eq :=
  IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts.byte_eq
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.Store.byte_extract :=
  IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts.byte_extract
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.Store.castWidth_eq_cast :=
  IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts.castWidth_eq_cast
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.Store.devpage2_run :=
  IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreCross.Facts.devpage2_run
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.Store.extractLsb'_castWidth :=
  IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts.extractLsb'_castWidth
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.Store.frame_bigEndState :=
  IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts.frame_bigEndState
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.Store.frame_bump :=
  IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts.frame_bump
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.Store.frame_skip :=
  IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts.frame_skip
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.Store.inQuantity16_of :=
  IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts.inQuantity16_of
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.Store.inQuantity16_of_aligned :=
  IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts.inQuantity16_of_aligned
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.Store.inScope_transport :=
  IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts.inScope_transport
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.Store.isAligned1_false :=
  IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts.isAligned1_false
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.Store.isAligned1_of :=
  IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts.isAligned1_of
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.Store.memOf_applyUpdate :=
  IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts.memOf_applyUpdate
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.Store.memRead2_quantitySingle_run :=
  IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.LoadRead2.Facts.memRead2_quantitySingle_run
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.Store.memRead2_quantity_run :=
  IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.MemReadPair.Facts.memRead2_quantity_run
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.Store.memSet2_alignedTransfer_run :=
  IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreOrd.Facts.memSet2_alignedTransfer_run
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.Store.memSet2_pairQ_run :=
  IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts.memSet2_pairQ_run
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.Store.memSet2_unalignedPairQ_run :=
  IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePairU.Facts.memSet2_unalignedPairQ_run
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.Store.memSet2_unalignedQ_run :=
  IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts.memSet2_unalignedQ_run
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.Store.okResult_update_leaf :=
  IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts.okResult_update_leaf
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.Store.physMemWrite_run :=
  IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts.physMemWrite_run
shim_fact IsaWitness.Shim.IsaWitness.Std.Mem.Store.planUpd_outside_leaves :=
  IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.PlanLocality.Facts.planUpd_outside_leaves
