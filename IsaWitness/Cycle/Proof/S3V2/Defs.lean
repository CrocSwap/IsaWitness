/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import IsaWitness.Arch.Interface.Debug
public import IsaWitness.Arch.Interface.Exception.Drive
public import IsaWitness.Arch.Interface.Exception.Entry
public import IsaWitness.Arch.Interface.Exception.EntryFps
public import IsaWitness.Arch.Interface.Exception.EntryLiveness
public import IsaWitness.Arch.Interface.Exception.Iesb
public import IsaWitness.Arch.Interface.Exception.SveRestore
public import IsaWitness.Arch.Interface.Facts
public import IsaWitness.Arch.Interface.Fetch
public import IsaWitness.Arch.Interface.Memory.Store
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.Arch.Interface.Translate.Props
public import IsaWitness.Arch.Interface.Translate.PropsUpd
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.Arch.Interface.Translate.View
public import IsaWitness.Arch.Interface.UserView
public import IsaWitness.Base.Interface.Classify
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.Features
public import IsaWitness.Base.Interface.Form
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.ReadinessCycle
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Cycle.Interface.CycleStmt
public import IsaWitness.Cycle.Interface.EntryCtx
public import IsaWitness.Cycle.Interface.Outcome
public import IsaWitness.Cycle.Interface.S3.Calls
public import IsaWitness.Cycle.Interface.S3.CensusDefs
public import IsaWitness.Cycle.Interface.S3.Hyp
public import IsaWitness.Cycle.Interface.S3.Scope
public import IsaWitness.Cycle.Interface.S3.V2
public import IsaWitness.Cycle.Interface.S4
public import IsaWitness.Cycle.Interface.S5
public import IsaWitness.Cycle.Interface.S6
public import IsaWitness.Cycle.Interface.S7
public import IsaWitness.Cycle.Interface.Vocab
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
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntrySecurityState
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntrySError
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Head5
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.IntHook
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.IntHookEl0
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Irq
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.NoUserFrames
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Obs
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Only
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Post5Split
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.PreEq
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.RestoreAlg
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.RestoreCompose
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
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.ForStep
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
public import IsaWitness.ModelIface.Arch.Interface.Defs.Census.C27bSelect
public import IsaWitness.ModelIface.Arch.Interface.Defs.Debug.Defs.OffStmt
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.AbortSyndromeRuns
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.CatchSplit
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.EntryInterruptRoutes
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.EntryLiveness
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.EntryReportRuns
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.IntHook
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Only
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Post5Split
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.RdFrames
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.RestoreCompose
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Run
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Seg
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Seg4Split
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Spsr
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Svc
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Tail
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.UndefEntry
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Vo
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Walk
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Ec.Defs
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.EntryAbortRoute.Defs
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Abt
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Entry
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.EntryIesb
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.EntryIesbControl
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.EntryInterruptLevel
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Frames.CacheWalkFaultFlow
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.IntHook
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Pre
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Seg5
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Stmts
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Walk
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.FetchLocal
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.FetchStmt
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.V22
public import IsaWitness.ModelIface.Arch.Interface.Defs.LoadStore.Pair.Defs
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.Atomic
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.CallFootprintCore
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.ExclusiveMonitor
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.LoadChunk
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.LoadSingleRaw
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.MemPlanStmt
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.MemReadPair
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.MpamIFetch
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreCross
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreLocal
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StorePair
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreProof
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreStmt
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Internal.Atomic
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Internal.LoadSingle
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Internal.StoreLocal
public import IsaWitness.ModelIface.Arch.Interface.Defs.Shadow.DebugLimit.Defs
public import IsaWitness.ModelIface.Arch.Interface.Defs.StepExports
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Det
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Draws
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Facts
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.AFDB
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.Igp
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.Loop
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.S1Top
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.TopFull
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.PropsUpd
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.PropsWalk
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Run
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Wf
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Internal.Loop.StageLoopBodies
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Internal.Props
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Internal.Wf
public import IsaWitness.ModelIface.Core.Interface.Laws
public import IsaWitness.ModelIface.Core.Interface.MemCallAcc
public import IsaWitness.ModelIface.Core.Interface.Model
public import IsaWitness.ModelIface.Core.Interface.Model.Add2
public import IsaWitness.ModelIface.Core.Interface.Model.Add3
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Arch.Exception.Defs.EntryLiveness
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Arch.Exception.Defs.EntryReportRuns
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Arch.Memory.Defs.MemPlanStmt
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Arch.SysTableFpModel.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Arch.SysTableRows.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Forms.Conditional.Common.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubImm.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubShift.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Branch.GcsPlan.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.BtiEffects.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.ObservationFrame.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.SourceLoopFrames.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.SuccessFrame.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Debug.Defs.SysTablePmu
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.EodCases
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.EodCases.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureGate.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureProgram
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureProgram.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.GprResult
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.GprResult.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Align.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.BigEndian.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Effects.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.LS64V0.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Ordered.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.RangeTransfer.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Reads.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Sequence
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDFP
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDFP.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDFPPair.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDFPPairLoad.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDFPPairStore.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDStructure.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDStructureLane
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDStructureLoop.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDStructureModel
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.WbDecode.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Writeback.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDesc
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescASIMD
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescAtomicEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Atomic
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AtomicReads
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Exclusive
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.GcsPush
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MemStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MpamASIMD
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Security
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.RangeFold.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.ReadyBtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.ScalarFP.EffectBounds.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdLength
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdLengthQuery.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdReg
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdReg.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdVectorStore.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SveAccess.Trap.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SysTable
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SysTableCore.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SysTableCore.Restoring
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SysTableFpGate.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.UserView.ReadOk
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorEnable.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorEnableModel.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorHalves.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorLanes.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorResult.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.Choice.Defs.DeadDraw
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.Tools.ReadCongr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.UserView.LocAlg.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Draw
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.GPR
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.SP
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForStep
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Frames
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.AddSubShift.Core.Lemmas
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Branch.GcsPlan.Hcrx
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.BtiEffects
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Core.FuelLoops
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Core.PreservesOn
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Debug.Internal.IsbProfileRun
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Debug.Internal.SysTablePmu
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.EodCases
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.GprResult
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Align
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.BigEndian
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Effects
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Ordered
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.PairFrames
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.RangeTransfer
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Reads
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Sequence
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.SIMDFP
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.SIMDFPPairFrames
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.SIMDStructure
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.SIMDStructureLane
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.WbDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Writeback
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescASIMD
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescAtomicEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Atomic
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Exclusive
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.GcsPush
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.MemStep
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Security
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.RangeFold
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.ReadyBtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.ScalarFP.EffectBounds
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdLength
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdLengthQuery
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdReg
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdVectorStore
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SveAccess.Trap
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SysTableCore
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SysTableCore.Restoring
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SysTableFpGate
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SysTableWrappers
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.UserView.ReadOk
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorEnable
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorEnableModel
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorHalves
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorResult
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.MemCallAcc
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Closure.CS
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Closure.CSKeep
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Closure.RL
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Closure.UserOnly.Contracts
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Closure.UserOnly.Generator
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Closure.UserOnly.Primitives
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Closure.UserOnly.Success
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Closure.WKeep
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.LocFrame.Copy
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.LocFrame.Shared
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.ModelGenRun.Part0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.ModelGenRun.Part1
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Summary.Gen
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.SailRealPow
public import IsaWitness.ModelIface.Core.Interface.ModelGen
public import IsaWitness.ModelIface.Core.Interface.RegGet
public import IsaWitness.ModelIface.Core.Interface.RegGet2
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.S1
public import IsaWitness.ModelIface.Core.Interface.SailEq
public import IsaWitness.ModelIface.Core.Interface.Summary
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Core.Interface.Vocab.Kit.LoadStore.Ordered.Defs
public import IsaWitness.ModelIface.Core.Interface.Vocab.Kit.Memory.Defs.AccDescAtomicEL0
public import IsaWitness.ModelIface.Core.Interface.Vocab.Kit.Memory.Defs.Atomic
public import IsaWitness.ModelIface.Core.Interface.Vocab.Kit.Memory.Defs.Exclusive
public import IsaWitness.ModelIface.Core.Interface.Vocab.Kit.Memory.Defs.MemStep
public import IsaWitness.ModelIface.Core.Interface.Vocab.Kit.RangedBtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.Vocab.Kit.ReadyBtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.Vocab.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Decode.Interface.Binding.Defs
public import IsaWitness.ModelIface.Decode.Interface.BitMasks
public import IsaWitness.ModelIface.Decode.Interface.Facts
public import IsaWitness.ModelIface.Decode.Interface.LdstRouting.Defs
public import IsaWitness.ModelIface.Decode.Interface.LdstSegments
public import IsaWitness.ModelIface.Decode.Interface.LdstSegments.S00
public import IsaWitness.ModelIface.Decode.Interface.LdstSegments.S01
public import IsaWitness.ModelIface.Decode.Interface.LdstSegments.S02
public import IsaWitness.ModelIface.Decode.Interface.LdstSegments.S03
public import IsaWitness.ModelIface.Decode.Interface.LdstSegments.S04
public import IsaWitness.ModelIface.Decode.Interface.LdstSegments.S05
public import IsaWitness.ModelIface.Decode.Interface.LdstSegments.S06
public import IsaWitness.ModelIface.Decode.Interface.LdstSegments.S07
public import IsaWitness.ModelIface.Decode.Interface.LdstSegments.S08
public import IsaWitness.ModelIface.Decode.Interface.NonInventory
public import IsaWitness.ModelIface.Decode.Interface.SimdRouting
public import IsaWitness.ModelIface.Decode.Interface.SimdSegments
public import IsaWitness.ModelIface.Decode.Interface.SimdSegments.S00
public import IsaWitness.ModelIface.Decode.Interface.SimdSegments.S01
public import IsaWitness.ModelIface.Decode.Interface.SimdSegments.S02
public import IsaWitness.ModelIface.Decode.Interface.SimdSegments.S03
public import IsaWitness.ModelIface.Decode.Interface.SimdSegments.S04
public import IsaWitness.ModelIface.Decode.Interface.SimdSegments.S05
public import IsaWitness.ModelIface.Decode.Interface.SimdSegments.S06
public import IsaWitness.ModelIface.Decode.Interface.SimdSegments.S07
public import IsaWitness.ModelIface.Decode.Interface.SimdSegments.S08
public import IsaWitness.ModelIface.Decode.Interface.SimdSegments.S09
public import IsaWitness.ModelIface.Decode.Interface.SimdSegments.S10
public import IsaWitness.ModelIface.Decode.Interface.SimdSegments.S11
public import IsaWitness.ModelIface.Decode.Interface.SimdSegments.S12
public import IsaWitness.ModelIface.Decode.Interface.SimdSegments.S13
public import IsaWitness.ModelIface.Decode.Interface.SimdSegments.S14
public import IsaWitness.ModelIface.Decode.Interface.SimdSegments.S15
public import IsaWitness.ModelIface.Step.Interface.Ready
public import IsaWitness.ModelIface.Summary.Interface.FrameFacts
public import IsaWitness.Forms.Api
public import IsaWitness.Forms.Family
public import IsaWitness.Cycle.Interface.Kit
public import IsaWitness.Cycle.Proof.S7Sound
public import IsaWitness.Cycle.Proof.S7DecodeAgrees

/-! S3 V2 top (D849): verbatim port of the v10 assembly; generated by factgen.py. -/

@[expose] public noncomputable section
set_option autoImplicit false

-- v10 IsaWitness.Std.Arch.Exception.Internal.EntryLiveness:48
namespace IsaWitness.Std.Exception
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Regime
open IsaWitness.Std.Kit.Core.ObservationFrame IsaWitness.Std.UserView.LocAlg
open IsaWitness.Std.Exception.Iesb IsaWitness.Std.SimdAccess IsaWitness.Std.Mem
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
def controls (r : Regs) :=
  (r.FeatureImpl, Register.SCR_EL3.get r, r.«__ThisInstrEnc»)

-- Adapted from the control-register projection in CycleEntryEpilogue.
end IsaWitness.Std.Exception

-- v10 IsaWitness.Std.Arch.Exception.Internal.EntryVectorRuns:181
namespace IsaWitness.Std.Exception
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Regime
open IsaWitness.Std.Kit.Core.ObservationFrame
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 30000
set_option linter.unusedSimpArgs false
def controlKey (s : State) :=
  (s.regs.PSTATE.EL, s.regs.PSTATE.nRW, s.regs.FeatureImpl, Register.SCR_EL3.get s.regs)
end IsaWitness.Std.Exception

-- v10 IsaWitness.Std.Arch.Exception.Internal.EntryVectorRuns:184
namespace IsaWitness.Std.Exception
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Regime
open IsaWitness.Std.Kit.Core.ObservationFrame
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 30000
set_option linter.unusedSimpArgs false
def finishes {α : Type} (x : SailM α) (s : State) : Prop :=
  ∃ v t, x s = .ok v t ∧ controlKey t = controlKey s
end IsaWitness.Std.Exception

-- v10 IsaWitness.Std.Cycle.Kit.RunOutcome.Internal.ProgRun:186
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
variable {P : (State → Regs → Regs) → Footprint → Prop}
theorem ProgSetsSat.and {P Q : (State → Regs → Regs) → Footprint → Prop} {p : Prog}
    (hP : ProgSetsSat P p) (hQ : ProgSetsSat Q p) : ProgSetsSat (fun g fp => P g fp ∧ Q g fp) p :=
        by
  induction hP with
  | done => exact .done
  | setRegs hp _ ih => cases hQ with | setRegs hq hk => exact .setRegs ⟨hp, hq⟩ (ih hk)
  | bump _ ih => cases hQ with | bump hk => exact .bump (ih hk)
  | skip _ ih => cases hQ with | skip hk => exact .skip (ih hk)
  | peek _ ih => cases hQ with | peek hk => exact .peek fun v => ih v (hk v)
  | choose _ ih => cases hQ with | choose hk => exact .choose fun v => ih v (hk v)
  | test _ _ iht ihe => cases hQ with | test ht he => exact .test (iht ht) (ihe he)
  | call _ ih => cases hQ with | call hk => exact .call fun v => ih v (hk v)
  | raise => exact .raise
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Kit.Receipt.Defs.ReadAbort:74
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem.Store IsaWitness.Std.Regime IsaWitness.Std.Translate
open IsaWitness.Std.Mem IsaWitness.Std.Regime
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Exception IsaWitness.Std.Exception.Drive
open IsaWitness.Std.UserView.Decode
set_option autoImplicit false
/-- What a taken data abort at a call state establishes: the relaxed outcome measured from the
instruction start
`sX`, and the cycle end. -/
def ReadAbortDone (W : Footprint) (sX tE : State) : Prop :=
  Cycle.ExceptionOutcomeTaken W .dataAbort sX tE ∧ ∃ t, SyncEnd tE t ∧ EdscrOk t
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Kit.RunOutcome.Defs.ProgRun:21
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
/-- The allowed `User` exception kinds of a case program. -/
def AllowedExc (e : exception) : Prop :=
  (IsSEE e || IsUNDEFINED e || IsUNPREDICTABLE e || IsExceptionTaken e) = true
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Kit.RunOutcome.Defs.ProgRun:26
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
/-- An allowed result: `I` after a normal end; after an allowed `User` exception, `E` if it is
`ExceptionTaken`,
else `I`; never a model error. -/
def RunOK {α : Type} (I E : State → Prop) : EStateM.Result (Sail.Error exception) State α → Prop
  | .ok _ t => I t
  | .error (.User e) t => AllowedExc e ∧ (if IsExceptionTaken e then E t else I t)
  | .error _ _ => False
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2:43
namespace IsaWitness.Std
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
/-- Every register update of the program avoids `R`, unless only a `Prog.Late` suffix follows it. -/
@[expose] def Prog.ViewQuiet (R : List Loc) : Prog → Prop
  | .done => True
  | .setRegs _ fp k =>
      ((∀ r ∈ R, ∀ l ∈ fp, UserView.LocAlg.overlap r l = false) ∧ Prog.ViewQuiet R k) ∨ k.Late
  | .bump _ k => Prog.ViewQuiet R k
  | .skip _ k => Prog.ViewQuiet R k
  | .peek _ k => ∀ v, Prog.ViewQuiet R (k v)
  | .choose _ _ k => ∀ v, Prog.ViewQuiet R (k v)
  | .test _ t e => Prog.ViewQuiet R t ∧ Prog.ViewQuiet R e
  | .call _ k => ∀ v, Prog.ViewQuiet R (k v)
  | .raise _ => True
end IsaWitness.Std

-- v10 IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2:85
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
set_option autoImplicit false
/-- `RunOK` with the strong invariant `Is` on normal results and the weak `Iw` on untaken error
  results. -/
@[expose] def RunOK2 {α : Type} (Is Iw E : State → Prop) : EStateM.Result (Sail.Error exception)
    State α → Prop
  | .ok _ t => Is t
  | .error (.User e) t => AllowedExc e ∧ (if IsExceptionTaken e then E t else Iw t)
  | .error _ _ => False
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3PartStmts:157
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
variable (canon : InventoryWitnesses)
/-- **(d-taken) In-instruction exception entry.** (AMENDMENT (signed by Doug 2026-12-10): guarded by
`tE.regs.PSTATE.EL ≠ 0#2` and EL3 synchronous targets allowed; AMENDMENT (signed by Doug
2026-12-10):
pre-entry writes include `callWrites d.witness.effects.calls`, and executing form reached via
`ExecForm`.) -/
def PartTaken : Prop :=
  ∀ (real : Type) [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses) (s : State) (c :
      Translate.Cfg)
    (acc : AccessDescriptor), S3HypFullG canon inv s c acc →
    ∀ sF sX sExec drawn w (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ReachExec s sF sX drawn w → ExecForm real inv w sX sExec d cs →
    ∀ tE, (cs.prog real d.fields).run sExec = .error (.User (.Error_ExceptionTaken ())) tE →
      tE.regs.PSTATE.EL ≠ 0#2 →
      ∃ t cls, ExceptionOutcomeTaken (takenWrites d.witness.effects.writes ++ callWrites
          d.witness.effects.calls ++ [.bInt .SEE]) cls sX tE ∧
        SyncEnd tE t ∧ EdscrOk t
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3ExcCallsRunOK.Defs:30
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Regime
set_option autoImplicit false
/-- What a taken synchronous exception at a call state establishes for `PartTaken`:
the relaxed outcome measured from instruction start `sX`, and the cycle end. -/
def ExcTakenDone (W : Footprint) (sX tE : State) : Prop :=
  ∃ cls, Cycle.ExceptionOutcomeTaken W cls sX tE ∧ ∃ t, SyncEnd tE t ∧ EdscrOk t
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Kit.Step.Defs.Weaken:21
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
set_option autoImplicit false
/-- Strong to weak (a terminal entry-read write). -/
def Pt (W : Footprint) (sX : State) {α : Type} (m : SailM α) : Prop :=
  ∀ s, ExecInvW W sX s → RunOK2 (ExecW sX) (ExecW sX) (ExcTakenDone W sX) (m s)
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2:226
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
set_option autoImplicit false
theorem runOK2_of_runOK {α : Type} {Is Iw E : State → Prop} (hSW : ∀ s, Is s → Iw s)
    {r : EStateM.Result (Sail.Error exception) State α} (h : RunOK Is E r) : RunOK2 Is Iw E r := by
  rcases r with ⟨_, _⟩ | ⟨e, t⟩
  · exact h
  · cases e with
    | User e =>
      refine ⟨h.1, ?_⟩
      have h2 := h.2
      split at h2
      · rw [if_pos ‹_›]; exact h2
      · rw [if_neg ‹_›]; exact hSW t h2
    | _ => exact h
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2:249
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
set_option autoImplicit false
/-- The untaken raises a late suffix may use keep any invariant. -/
theorem runOK_lateRaise {I E : State → Prop} (e : exception) (s : State)
    (hk : RaiseKind.of e ∈ [RaiseKind.undefined, .see, .unpredictable]) (hs : I s) :
    RunOK I E (.error (.User e) s : EStateM.Result _ State Unit) := by
  cases e <;> simp [RaiseKind.of] at hk <;>
    exact ⟨by simp [AllowedExc, IsSEE, IsUNDEFINED, IsUNPREDICTABLE, IsExceptionTaken],
      by simp only [IsExceptionTaken, ite_false, Bool.false_eq_true]; exact hs⟩
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2:676
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
set_option autoImplicit false
/-- OPEN field statement (v10 `prog_runOK_execInv`, IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2).
  -/
@[reducible] def S3V2F.prog_runOK_execInv : Prop :=
  ∀ {E : State → Prop} {ws : List Loc} {cs : List CallKind} {rks : List RaiseKind}
      {Q : ∀ {α : Type}, State → Call α → Prop} (sX : State) (W : Footprint)
      (hWd : W.Pairwise Exception.Disj) (hwW : ∀ l ∈ ws, l ∈ W) (hws : ∀ l ∈ ws, l ∈ s3DataLocs)
      (hCall : ∀ {α : Type} (c : Call α) s, c.kind ∈ cs → ExecInvW W sX s → Q s c →
        RunOK2 (ExecInvW W sX) (ExecW sX) E ((c.run : SailM α) s))
      (hRaise : ∀ (e : exception) s, RaiseKind.of e ∈ rks → ExecInvW W sX s →
        RunOK2 (ExecInvW W sX) (ExecW sX) E (.error (.User e) s : EStateM.Result _ State Unit))
      (p : Prog) (hQ : p.ViewQuiet Exception.Iesb.entryReadLocs) (hW : p.Writes ws) (hC : p.Calls
          cs)
      (hR : p.Raises rks) (hCh : p.DrawsSafe) (hA : p.CallArgs Q (fun _ => True)), ∀ s, ExecInvW W
          sX s → RunOK (ExecW sX) E (p.run s)
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2:695
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
set_option autoImplicit false
/-- An untaken allowed raise from a strong state is a `RunOK2` result. -/
theorem raiseOK2_untaken {Is Iw E : State → Prop} (hSW : ∀ s, Is s → Iw s) (e : exception) (s :
    State)
    (hk : RaiseKind.of e ∈ [RaiseKind.undefined, .see, .unpredictable]) (hs : Is s) :
    RunOK2 Is Iw E (.error (.User e) s : EStateM.Result _ State Unit) :=
  runOK2_of_runOK hSW (runOK_lateRaise e s hk hs)
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Outcome:96
namespace IsaWitness.Std.Cycle
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
set_option autoImplicit false
theorem classifyAbove_sound (inv : InventoryWitnesses) (see : Int) (w : BitVec 32)
    (d : DecodedForm inv) (h : classifyAbove inv see w = some d) :
    d.witness.spec.encode d.fields = w := by
  unfold classifyAbove at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · rename_i hm
        cases h
        exact Classical.choose_spec (‹FormWitness _›.spec.encode_onto w hm.1 hm.2)
      · cases h
end IsaWitness.Std.Cycle

-- v10 IsaWitness.Std.Cycle.Proof.DcVa.Defs:26
namespace IsaWitness.Std.Cycle.Proof.DcVa
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false
/-- Outcome clause for a run `r` of `CreateAccDesc{DC,IC} cr >>= TranslateAddress va _ true size`
from a strong call
state `u`. A normal outcome with a non-faulting descriptor keeps `ExecInvW W sX`. A faulting one has
the
translation-fault shape, is not an instruction fetch, and keeps the registers, the tags and the
taken-memory
invariant. Every throw is an allowed `RunOK2` exception outcome. -/
@[expose] def DcTranslateOutcome (W : Footprint) (sX u : State)
    (r : EStateM.Result (Sail.Error exception) State AddressDescriptor) : Prop :=
  (∀ ad u', r = .ok ad u' →
    (IsFault ad = false → ExecInvW W sX u') ∧
    (IsFault ad = true → Exception.TranslationFaultShape ad.fault ∧
      (ad.fault.access.acctype == .AccessType_IFETCH) = false ∧
      u'.regs = u.regs ∧ u'.tags = u.tags ∧ TakenInv sX u')) ∧
  (∀ e u', r = .error e u' →
    RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX)
      (.error e u' : EStateM.Result (Sail.Error exception) State Unit))
end IsaWitness.Std.Cycle.Proof.DcVa

-- v10 IsaWitness.Std.Cycle.Proof.DcVa.Defs:40
namespace IsaWitness.Std.Cycle.Proof.DcVa
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false
/-- **The DC / IC translation contract** (decisions 170, 194): from every strong call state, every
outcome of building
the data-cache (DC by VA) or instruction-cache (IC IVAU) access descriptor and translating its VA
satisfies
`DcTranslateOutcome`. Named premise until plan item 2.6a extends `Translate.InScope.kind` to these
access types. -/
@[expose] def DcTranslateContract (W : Footprint) (sX : State) : Prop :=
  (∀ (cr : CacheRecord) (va : BitVec 64) (size : Int) (u : State), ExecInvW W sX u →
    DcTranslateOutcome W sX u ((CreateAccDescDC cr >>= fun acc =>
        AArch64_TranslateAddress va acc true size) u)) ∧
  (∀ (cr : CacheRecord) (va : BitVec 64) (size : Int) (u : State), ExecInvW W sX u →
    DcTranslateOutcome W sX u ((CreateAccDescIC cr >>= fun acc =>
        AArch64_TranslateAddress va acc true size) u))
end IsaWitness.Std.Cycle.Proof.DcVa

-- v10 IsaWitness.Std.Cycle.Proof.S3SysCalls:82
namespace IsaWitness.Std.Cycle.Proof
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
set_option autoImplicit false
/-- The type of a generated SYS leaf `<OP>_SysOpsWrite_<hash> el op0 op1 CRn op2 CRm t`. -/
abbrev SysLeaf := BitVec 2 → BitVec 2 → BitVec 3 → BitVec 4 → BitVec 3 → BitVec 4 → Int → SailM Unit
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3SysCalls:86
namespace IsaWitness.Std.Cycle.Proof
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
set_option autoImplicit false
/-- The 14 EL0 by-VA cache-maintenance leaves (`X_read t`, then `AArch64_DC` / `AArch64_IC__1`
translating a user VA
with acctype DC / IC). Proved under the DC/IC translation contract (decisions 170, 194;
`DcVa.dcByVa_sysLeafOK`). -/
def dcByVaLeaves : List SysLeaf :=
  [DC_CVAC_SysOpsWrite_a3e7839db596aa73, DC_CVADP_SysOpsWrite_2fe8e7b346963113,
   DC_CIVAC_SysOpsWrite_aa1291714e4724c8, DC_CVAP_SysOpsWrite_6979d303ac43aa55,
   IC_IVAU_SysOpsWrite_f40d5c6453a840a5, DC_CVAU_SysOpsWrite_994be56e554e4f7c,
   DC_CGVAC_SysOpsWrite_c31db9a0c232aa17, DC_CIGDVAC_SysOpsWrite_2ef9f271e7e2809f,
   DC_CGDVADP_SysOpsWrite_8e52ffae1d90dad3, DC_CGDVAC_SysOpsWrite_ec22b0e1f02114c3,
   DC_CGDVAP_SysOpsWrite_341059a5c0ebf49f, DC_CIGVAC_SysOpsWrite_8404661bd642a412,
   DC_CGVADP_SysOpsWrite_6e93030bf0a27352, DC_CGVAP_SysOpsWrite_884677eb0934135e]
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3TakenOutcome:59
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
set_option autoImplicit false
/-- Call-level taken-exception end (boss 525c): a completed exception entry, or an EL0 end still in
the invariant
(the early-end branch; `PartTaken` is guarded by `tE.EL ≠ 0`, so this disjunct is discharged there).
-/
def CallTaken (W : Footprint) (sX t : IsaWitness.Std.State) : Prop :=
  ExcTakenDone W sX t ∨ (ExecInvW W sX t ∧ t.regs.PSTATE.EL = 0#2)
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3SysCalls:121
namespace IsaWitness.Std.Cycle.Proof
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
set_option autoImplicit false
/-- A leaf runs in the gap's `RunOK2` shape from every strong state, for every in-range `t`. -/
def SysLeafOK (W : Footprint) (sX : IsaWitness.Std.State) (leaf : SysLeaf) : Prop :=
  ∀ (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t :
      Int),
    (0 ≤ t ∧ t ≤ 31) → ∀ s, ExecInvW W sX s → RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX)
      (leaf el op0 op1 crn op2 crm t s)
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.DcVa.Leaves:37
namespace IsaWitness.Std.Cycle.Proof.DcVa
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false
/-- OPEN field statement (v10 `dcByVa_sysLeafOK`, IsaWitness.Std.Cycle.Proof.DcVa.Leaves). -/
@[reducible] def S3V2F.dcByVa_sysLeafOK : Prop :=
  ∀ {W : Footprint} {sX : State} (hFp : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1)
      (hDc : DcTranslateContract W sX), ∀ leaf ∈ dcByVaLeaves, SysLeafOK W sX leaf
end IsaWitness.Std.Cycle.Proof.DcVa

-- v10 IsaWitness.Std.Cycle.Proof.DcVa.Zva:275
namespace IsaWitness.Std.Cycle.Proof.DcVa
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
set_option linter.unusedSimpArgs false
/-- The DC ZVA block size in bytes, `4 * 2 ^ DCZID_EL0.BS`, as `AArch64_MemZero` computes it. -/
@[expose] def zvaSize (r : Regs) : Nat :=
  Sail.Int.toNatChecked ((4 *i (2 ^i (BitVec.toNat (_get_DCZID_EL0_Type_BS (Register.DCZID_EL0.get
      r))))))
end IsaWitness.Std.Cycle.Proof.DcVa

-- v10 IsaWitness.Std.Cycle.Proof.DcVa.Zva:281
namespace IsaWitness.Std.Cycle.Proof.DcVa
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
set_option linter.unusedSimpArgs false
/-- `acc` is the DC ZVA data access descriptor built from the registers `r`: a result of the model's
`CreateAccDescDCZero false true` (tag access off, tag checked: the `Data` cache type) at a state
with those
registers. -/
@[expose] def DcZeroDesc (r : Regs) (acc : AccessDescriptor) : Prop :=
  ∃ s0 t0 : State, s0.regs = r ∧ CreateAccDescDCZero false true s0 = .ok acc t0
end IsaWitness.Std.Cycle.Proof.DcVa

-- v10 IsaWitness.Std.Cycle.Proof.DcVa.Zva:288
namespace IsaWitness.Std.Cycle.Proof.DcVa
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
set_option linter.unusedSimpArgs false
/-- **The DCZero translation contract** (decision 264, the DCZero clause beside
`DcTranslateContract`'s DC and IC
clauses): from every strong call state `u`, every outcome of translating a VA with the DC ZVA
descriptor built from
`u`'s registers satisfies `DcTranslateOutcome`. Named premise until plan item 2.6a extends
`Translate.InScope.kind`
to the DC / IC / DCZero access types. -/
@[expose] def DcZeroTranslateContract (W : Footprint) (sX : State) : Prop :=
  ∀ (acc : AccessDescriptor) (va : BitVec 64) (size : Int) (u : State), ExecInvW W sX u → DcZeroDesc
      u.regs acc →
    DcTranslateOutcome W sX u (AArch64_TranslateAddress va acc true size u)
end IsaWitness.Std.Cycle.Proof.DcVa

-- v10 IsaWitness.Std.Cycle.Proof.DcVa.Zva:295
namespace IsaWitness.Std.Cycle.Proof.DcVa
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
set_option linter.unusedSimpArgs false
/-- A byte of a zeroed block that may be stored keeping the invariant: off the model's UART page,
and in the page of
an ok non-fetch write translation from the instruction start `sX` (so outside every walk's
descriptors,
`DataMemoryBacked.tablesProtected`). -/
@[expose] def ZvaByteOK (sX : State) (a : BitVec 56) : Prop :=
  (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb a 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) UART_BASE)) = false ∧
  ∃ (va : BitVec 64) (c : Translate.Cfg) (acc : Translate.Access), Translate.cfgAt sX va = some c ∧
    acc.fetch = false ∧ acc.write = true ∧ ∃ alt ∈ (Translate.translate c (Translate.memOf sX) acc
        va).alts,
      ∃ pa attrs nG gp, alt.outcome = .ok pa attrs nG gp ∧ a.toNat / 4096 = pa / 4096
end IsaWitness.Std.Cycle.Proof.DcVa

-- v10 IsaWitness.Std.Cycle.Proof.DcVa.Zva:306
namespace IsaWitness.Std.Cycle.Proof.DcVa
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
set_option linter.unusedSimpArgs false
/-- **The DC ZVA store frame** (decision 264): from every strong call state `u`, a non-faulting
translation of the
`DCZID_EL0`-aligned block (`Align_bits regval (zvaSize u.regs)`, `zvaSize u.regs` bytes) with the DC
ZVA descriptor
built from `u`'s registers puts every byte of the block off the UART page and in the page of an ok
non-fetch write
translation from `sX`. Named premise until plan item 2.6a. -/
@[expose] def ZvaStoreFrame (W : Footprint) (sX : State) : Prop :=
  ∀ (acc : AccessDescriptor) (regval : BitVec 64) (u : State) (md : AddressDescriptor) (u' : State),
    ExecInvW W sX u → DcZeroDesc u.regs acc →
    AArch64_TranslateAddress (Align_bits regval (zvaSize u.regs)) acc true (zvaSize u.regs : Int) u
        = .ok md u' →
    IsFault md = false → ∀ i < zvaSize u.regs, ZvaByteOK sX (md.paddress.address + BitVec.ofNat 56
        i)
end IsaWitness.Std.Cycle.Proof.DcVa

-- v10 IsaWitness.Std.Cycle.Proof.S3TakenFp:44
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
set_option autoImplicit false
/-- The deduplicated execution-invariant footprint used by `ct-1`'s `S3Census` and
  `prog_runOK_execInv`. -/
def execWritesFp (ws : List Loc) : Footprint :=
  ws.insert (.bInt .SEE)
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3GapCtx:28
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
variable (canon : InventoryWitnesses)
/-- The run context of an S3 gap at footprint `W` and fetch state `sX`. -/
structure GapCtx (W : Footprint) (sX : IsaWitness.Std.State) : Prop where
  reach : ∃ (inv : InventoryWitnesses) (s : IsaWitness.Std.State) (c : Translate.Cfg) (acc0 :
      AccessDescriptor)
      (sF : IsaWitness.Std.State) (drawn : __InstrEnc × BitVec 32) (w : BitVec 32),
      S3HypFullG canon inv s c acc0 ∧ ReachExec s sF sX drawn w
  foot : ∃ (ws : List Loc) (cs : List CallKind),
      W = execWritesFp (ws ++ callWrites cs) ∧ ∀ l ∈ ws, l ∈ takenLocs
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.DcVa.ZvaLeaf:72
namespace IsaWitness.Std.Cycle.Proof.DcVa
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
variable (canon : InventoryWitnesses)
/-- OPEN field statement (v10 `zva_sysLeafOK`, IsaWitness.Std.Cycle.Proof.DcVa.ZvaLeaf). -/
@[reducible] def S3V2F.zva_sysLeafOK : Prop :=
  ∀ {W : Footprint} {sX : State} (hC : (GapCtx canon) W sX) (hFp : WriteFpOK W) (ha64 :
      sX.regs.PSTATE.nRW = 0#1)
      (hT : DcZeroTranslateContract W sX) (hS : ZvaStoreFrame W sX), SysLeafOK W sX
          DC_ZVA_SysOpsWrite_4df78ae16ed9b1bc
end IsaWitness.Std.Cycle.Proof.DcVa

-- v10 IsaWitness.Std.Cycle.Proof.S3ReadTagFreeStmt:30
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem.Store IsaWitness.Std.Translate
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)
set_option autoImplicit false
/-- The hypothesis set of the exclusive read obligation (everything left of `RunOK2`), without a
  tags premise. -/
def ExclReadHypsNT (W : Footprint) (sX u : State) (va : BitVec 64) (n : Nat) (acc :
    AccessDescriptor)
    (c : Translate.Cfg) : Prop :=
  WriteFpOK W ∧ sX.regs.PSTATE.nRW = 0#1 ∧ ExecInvW W sX u ∧
  InScope u va acc c ∧ acc.acctype = .AccessType_GPR ∧ acc.exclusive = true ∧ acc.rcw = false ∧
  MemPremises u ∧ runVal (BigEndian acc.acctype) u = some false ∧
  (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧
  (inQuantity16 va n → ∀ alt ∈ (translate c (memOf u) (accessOf acc (IsAligned__1 va n)) va).alts,
    ∀ pa a g p, alt.outcome = .ok pa a g p →
      (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
        ReadBacked n pa {u with mem := applyUpdate c.ee u.mem alt.update})
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3ReadTagFreeStmt:42
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem.Store IsaWitness.Std.Translate
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)
set_option autoImplicit false
/-- **E. The exclusive read call obligation.** -/
def ExclReadObligationNT : Prop :=
  ∀ (W : Footprint) (sX u : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (c :
      Translate.Cfg),
    ExclReadHypsNT W sX u va n acc c →
    RunOK2 (ExecInvW W sX) (ExecW sX) (ReadAbortDone W sX) (Mem_read va n acc u)
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3ReadTagFree:633
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem.Store IsaWitness.Std.Regime IsaWitness.Std.Translate
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)
open IsaWitness.Std.Mem IsaWitness.Std.Regime
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Exception IsaWitness.Std.Exception.Drive
open IsaWitness.Std.UserView.Decode
set_option autoImplicit false
/-- OPEN field statement (v10 `exclReadObligationNT`, IsaWitness.Std.Cycle.Proof.S3ReadTagFree). -/
@[reducible] def S3V2F.exclReadObligationNT : Prop :=
  ExclReadObligationNT
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3MemPremises:76
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem.Store.Atomic IsaWitness.Std.Mem.ExclusiveMonitor IsaWitness.Std.Forms.Branch
set_option autoImplicit false
open IsaWitness.Std.Mem.Store IsaWitness.Std.Translate Kit.Closure.UserOnly in
/-- Call-site arguments of Agent G's exclusive read obligation
(`S3ReadTagFree.exclReadObligationNT`): its hypothesis
set `ExclReadHypsNT` without the `WriteFpOK` / `nRW` / `ExecInvW` prefix. -/
def ExclReadArgs (u : IsaWitness.Std.State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor)
    (c : Translate.Cfg) : Prop :=
  InScope u va acc c ∧ acc.acctype = .AccessType_GPR ∧ acc.exclusive = true ∧ acc.rcw = false ∧
  MemPremises u ∧ runVal (BigEndian acc.acctype) u = some false ∧
  (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧
  (inQuantity16 va n → ∀ alt ∈ (translate c (memOf u) (accessOf acc (IsAligned__1 va n)) va).alts,
    ∀ pa a g p, alt.outcome = .ok pa a g p →
      (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
        ReadBacked n pa {u with mem := applyUpdate c.ee u.mem alt.update})
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3ReadTagFreeStmt:56
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem.Store IsaWitness.Std.Translate
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)
set_option autoImplicit false
/-- The hypothesis set of the two-half AdvSIMD read obligation, for `Mem_read__1 va 16 acc pair`
(`Mem_read va 16 acc` is the `pair = false` case). -/
def SimdHalvesReadHypsNT (W : Footprint) (sX u : State) (va : BitVec 64) (acc : AccessDescriptor) (c
    : Translate.Cfg)
    (pair : Bool) : Prop :=
  WriteFpOK W ∧ sX.regs.PSTATE.nRW = 0#1 ∧ ExecInvW W sX u ∧
  InScope u va acc c ∧ DataLoadAcc acc ∧ acc.acctype = .AccessType_ASIMD ∧ MemPremises u ∧
  va.toNat % 8 = 0 ∧ runVal (BigEndian acc.acctype) u = some false ∧
  ((acc.acqsc || acc.acqpc || acc.relsc) = true → IsAligned__1 va (if pair then 8 else 16) = true) ∧
  (∀ alt ∈ (translate c (memOf u) (accessOf acc (IsAligned__1 va (if pair then 8 else 16)))
      va).alts,
    ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
      (∀ i < 8, isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56 ∧
        ReadBacked 8 pa {u with mem := applyUpdate c.ee u.mem alt.update}) ∧
  (∀ low t, ReadPost u (translate c (memOf u) (accessOf acc (IsAligned__1 va (if pair then 8 else
      16))) va)
      c.ee 8 low t →
    InScope t (BitVec.addInt va 8) acc c ∧
      ∀ alt ∈ (translate c (memOf t) (accessOf acc (IsAligned__1 va (if pair then 8 else 16)))
        (BitVec.addInt va 8)).alts, ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
          (∀ i < 8, isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56 ∧
            ReadBacked 8 pa {t with mem := applyUpdate c.ee t.mem alt.update})
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3ReadTagFreeStmt:75
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem.Store IsaWitness.Std.Translate
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)
set_option autoImplicit false
/-- **S. The 16-byte AdvSIMD two-half read call obligation**, pair-capable form (LDP/LDNP Q). -/
def SimdHalvesReadPObligationNT : Prop :=
  ∀ (W : Footprint) (sX u : State) (va : BitVec 64) (acc : AccessDescriptor) (c : Translate.Cfg)
      (pair : Bool),
    SimdHalvesReadHypsNT W sX u va acc c pair →
    RunOK2 (ExecInvW W sX) (ExecW sX) (ReadAbortDone W sX) (Mem_read__1 va 16 acc pair u)
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3ReadTagFree:638
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem.Store IsaWitness.Std.Regime IsaWitness.Std.Translate
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)
open IsaWitness.Std.Mem IsaWitness.Std.Regime
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Exception IsaWitness.Std.Exception.Drive
open IsaWitness.Std.UserView.Decode
set_option autoImplicit false
/-- OPEN field statement (v10 `simdHalvesReadPObligationNT`,
  IsaWitness.Std.Cycle.Proof.S3ReadTagFree). -/
@[reducible] def S3V2F.simdHalvesReadPObligationNT : Prop :=
  SimdHalvesReadPObligationNT
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3MemPremises:89
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem.Store.Atomic IsaWitness.Std.Mem.ExclusiveMonitor IsaWitness.Std.Forms.Branch
set_option autoImplicit false
open IsaWitness.Std.Mem.Store IsaWitness.Std.Translate Kit.Closure.UserOnly in
/-- Call-site arguments of Agent G's 16-byte AdvSIMD two-half read obligation
(`S3ReadTagFree.simdHalvesReadPObligationNT`):
its hypothesis set `SimdHalvesReadHypsNT` without the `WriteFpOK` / `nRW` / `ExecInvW` prefix. -/
def SimdReadArgs (u : IsaWitness.Std.State) (va : BitVec 64) (acc : AccessDescriptor) (c :
    Translate.Cfg)
    (pair : Bool) : Prop :=
  InScope u va acc c ∧ DataLoadAcc acc ∧ acc.acctype = .AccessType_ASIMD ∧ MemPremises u ∧
  va.toNat % 8 = 0 ∧ runVal (BigEndian acc.acctype) u = some false ∧
  ((acc.acqsc || acc.acqpc || acc.relsc) = true → IsAligned__1 va (if pair then 8 else 16) = true) ∧
  (∀ alt ∈ (translate c (memOf u) (accessOf acc (IsAligned__1 va (if pair then 8 else 16)))
      va).alts,
    ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
      (∀ i < 8, isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56 ∧
        ReadBacked 8 pa {u with mem := applyUpdate c.ee u.mem alt.update}) ∧
  (∀ low t, ReadPost u (translate c (memOf u) (accessOf acc (IsAligned__1 va (if pair then 8 else
      16))) va)
      c.ee 8 low t →
    InScope t (BitVec.addInt va 8) acc c ∧
      ∀ alt ∈ (translate c (memOf t) (accessOf acc (IsAligned__1 va (if pair then 8 else 16)))
        (BitVec.addInt va 8)).alts, ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
          (∀ i < 8, isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56 ∧
            ReadBacked 8 pa {t with mem := applyUpdate c.ee t.mem alt.update})
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3MemPremises:110
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem.Store.Atomic IsaWitness.Std.Mem.ExclusiveMonitor IsaWitness.Std.Forms.Branch
set_option autoImplicit false
open IsaWitness.Std.Mem.Store IsaWitness.Std.Translate Kit.Closure.UserOnly in
/-- Call-site arguments of the ordered 16-byte AdvSIMD read at 8 mod 16 (`Mem_read va 16 acc`;
decision 106 b1),
wiring `S3GapReadSimdMid.memReadSimdMid_runOK2_of_args`: the model's alignment gate faults
(`SCTLR.nAA = 0`) or
the read runs as two ordered 8-byte halves, each in its quantity. -/
def SimdMidReadArgs (u : IsaWitness.Std.State) (va : BitVec 64) (acc : AccessDescriptor) (c :
    Translate.Cfg) :
    Prop :=
  va.toNat % 16 = 8 ∧ (acc.acqsc || acc.acqpc || acc.relsc) = true ∧
  InScope u va acc c ∧ DataLoadAcc acc ∧ acc.acctype = .AccessType_ASIMD ∧ MemPremises u ∧
  runVal (BigEndian acc.acctype) u = some false ∧
  (∀ alt ∈ (translate c (memOf u) (accessOf acc (IsAligned__1 va 16)) va).alts,
    ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
      (∀ i < 8, isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56 ∧
        ReadBacked 8 pa {u with mem := applyUpdate c.ee u.mem alt.update}) ∧
  (∀ low t, ReadPost u (translate c (memOf u) (accessOf acc (IsAligned__1 va 16)) va) c.ee 8 low t →
    InScope t (BitVec.addInt va 8) acc c ∧
      ∀ alt ∈ (translate c (memOf t) (accessOf acc (IsAligned__1 va 16)) (BitVec.addInt va 8)).alts,
        ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
          (∀ i < 8, isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56 ∧
            ReadBacked 8 pa {t with mem := applyUpdate c.ee t.mem alt.update})
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3ReadCrossValue:53
namespace IsaWitness.Std.Translate.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem.Store IsaWitness.Std.Regime IsaWitness.Std.Translate
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)
set_option autoImplicit false
/-- One lane step of the crossing read: an alternative of some lane's walk (`va + j`, `j < n`) at
`m`, and its
descriptor update applied to `m`. -/
def WalkStep (c : Cfg) (acc : AccessDescriptor) (va : BitVec 64) (n : Nat)
    (m m' : Std.ExtHashMap Nat (BitVec 8)) : Prop :=
  ∃ (aligned : Bool) (j : Nat), j < n ∧
    ∃ alt ∈ (translate c (fun a => m.getD a 0) (accessOf acc aligned) (va + BitVec.ofNat 64
        j)).alts,
      m' = applyUpdate c.ee m alt.update
end IsaWitness.Std.Translate.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3ReadCrossValue:61
namespace IsaWitness.Std.Translate.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem.Store IsaWitness.Std.Regime IsaWitness.Std.Translate
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)
set_option autoImplicit false
/-- `m` is `base` after a sequence of the lanes' own walk updates (`WalkStep`): the
reflexive-transitive closure,
stated as the least set containing `base` and closed under `WalkStep`. -/
def WalkUpdated (c : Cfg) (acc : AccessDescriptor) (va : BitVec 64) (n : Nat)
    (base m : Std.ExtHashMap Nat (BitVec 8)) : Prop :=
  ∀ P : Std.ExtHashMap Nat (BitVec 8) → Prop, P base → (∀ x y, P x → WalkStep c acc va n x y → P y)
      → P m
end IsaWitness.Std.Translate.Proof

-- v10 IsaWitness.Std.UserView.Decode.Memory.Internal.LoadCross:260
namespace IsaWitness.Std.Translate.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem.Store IsaWitness.Std.Regime IsaWitness.Std.Translate
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)
set_option autoImplicit false
/-- The earlier bytes preserve the current walk's read addresses and every initially present byte.
  -/
def CrossingReadMemory (s : State) (c : Cfg) (acc : AccessDescriptor) (va : BitVec 64)
    (n : Nat) (mem : Std.ExtHashMap Nat (BitVec 8)) : Prop :=
  (∀ i < n, (translate c (fun a => mem.getD a 0#8) (accessOf acc true) (va + BitVec.ofNat 64
      i)).reads =
      (translate c (memOf s) (accessOf acc true) (va + BitVec.ofNat 64 i)).reads) ∧
    ∀ address : Nat, (s.mem[address]?).isSome → (mem[address]?).isSome
end IsaWitness.Std.Translate.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3MemPremises:128
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem.Store.Atomic IsaWitness.Std.Mem.ExclusiveMonitor IsaWitness.Std.Forms.Branch
set_option autoImplicit false
/-- Call-site arguments for `Mem.Call.read` (`Mem_read`), wiring `S3ReadAbort.memRead_runOK2` and
`S3ReadCross.memRead_byteCross_runOK2`. -/
def MemReadPremise (u : IsaWitness.Std.State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) :
    Prop :=
  (∃ c : Translate.Cfg,
    Translate.InScope u va acc c ∧
    (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false ∧
    (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧
    Mem.Store.DataLoadAcc acc ∧
    (acc.acqsc || acc.acqpc || acc.relsc) = false ∧
    Mem.Store.inQuantity16 va n ∧
    Mem.Store.MemPremises u ∧
    Translate.runVal (BigEndian acc.acctype) u = some false ∧
    (∀ alt ∈ (Translate.translate c (Translate.memOf u) (Translate.accessOf acc (IsAligned__1 va n))
        va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, Translate.isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
          ∀ i < n, ((Translate.applyUpdate c.ee u.mem alt.update).get? (pa + i)).isSome)) ∨
  (∃ c : Translate.Cfg,
    Translate.InScope u va acc c ∧
    (∀ i < n, Translate.InScope u (va + BitVec.ofNat 64 i) acc c) ∧
    (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false ∧
    Mem.Store.DataLoadAcc acc ∧
    Mem.Store.MemPremises u ∧
    (acc.acqsc || acc.acqpc || acc.relsc) = false ∧
    (n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧
    IsAligned__1 va (n : Int) = false ∧
    ¬ Mem.Store.inQuantity16 va n ∧
    (∀ i < n, ∀ aligned (t : IsaWitness.Std.State), t.regs = u.regs →
      Translate.Proof.CrossingReadMemory u c acc va n t.mem →
      Translate.Proof.WalkUpdated c acc va n u.mem t.mem →
      ∀ alt ∈ (Translate.translate c (Translate.memOf t) (Translate.accessOf acc aligned) (va +
          BitVec.ofNat 64 i)).alts,
        ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
          (∀ k < 1, Translate.isMMIO (pa + k) = false) ∧ pa + 1 ≤ 2 ^ 56 ∧
            Kit.Closure.UserOnly.ReadBacked 1 pa
                { t with mem := Translate.applyUpdate c.ee t.mem alt.update })) ∨
  (∃ c : Translate.Cfg,
    Translate.InScope u va acc c ∧ (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va
        8) = false ∧
    Mem.Store.DataLoadAcc acc ∧ (acc.acqsc || acc.acqpc || acc.relsc) = true ∧
    (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧ Mem.Store.MemPremises u ∧
    Translate.runVal (BigEndian acc.acctype) u = some false ∧
    (Mem.Store.inQuantity16 va n →
      ∀ alt ∈ (Translate.translate c (Translate.memOf u) (Translate.accessOf acc (IsAligned__1 va
          n)) va).alts,
        ∀ pa a g p, alt.outcome = .ok pa a g p →
          (∀ i < n, Translate.isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
            Kit.Closure.UserOnly.ReadBacked n pa
              {u with mem := Translate.applyUpdate c.ee u.mem alt.update}) ∧
    (¬ Mem.Store.inQuantity16 va n → ∀ i < n, Translate.InScope u (va + BitVec.ofNat 64 i) acc c) ∧
    (¬ Mem.Store.inQuantity16 va n → ∀ i < n, ∀ aligned (t : IsaWitness.Std.State), t.regs = u.regs
        →
      Translate.Proof.CrossingReadMemory u c acc va n t.mem →
      Translate.Proof.WalkUpdated c acc va n u.mem t.mem →
      ∀ alt ∈ (Translate.translate c (Translate.memOf t) (Translate.accessOf acc aligned)
        (va + BitVec.ofNat 64 i)).alts,
        ∀ pa a g p, alt.outcome = .ok pa a g p →
          (∀ k < 1, Translate.isMMIO (pa + k) = false) ∧ pa + 1 ≤ 2 ^ 56 ∧
            Kit.Closure.UserOnly.ReadBacked 1 pa
              {t with mem := Translate.applyUpdate c.ee t.mem alt.update})) ∨
  (∃ c : Translate.Cfg, ExclReadArgs u va n acc c) ∨
  (n = 16 ∧ ∃ c : Translate.Cfg, SimdReadArgs u va acc c false) ∨
  (n = 16 ∧ ∃ c : Translate.Cfg, SimdMidReadArgs u va acc c) ∨
  (∃ c : Translate.Cfg,
    Translate.InScope u va acc c ∧
    (∀ (m : Translate.PhysMem) aligned, ∀ alt ∈ (Translate.translate c m (Translate.accessOf acc
        aligned) va).alts,
      ∃ kind level, alt.outcome = .fault kind level) ∧
    (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false ∧
    Mem.Store.DataLoadAcc acc ∧ Mem.Store.MemPremises u ∧
    (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧ ¬ Mem.Store.inQuantity16 va n)
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3MemPremises:194
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem.Store.Atomic IsaWitness.Std.Mem.ExclusiveMonitor IsaWitness.Std.Forms.Branch
set_option autoImplicit false
open IsaWitness.Std.Mem.Store IsaWitness.Std.Translate Kit.Closure.UserOnly in
/-- Call-site arguments of the pair aligned-half crossing read: `Mem_read__2`'s `ispair && aligned`
branch outside
one 16-byte quantity (LDP at a half-aligned address crossing a quantity; decision 113 P4a), wiring
`S3ReadPairCross.memReadPPairCross_runOK2_of_args`. Any data access type outside the AdvSIMD 16-byte
split
(decision 113 P4b). -/
def PairCrossReadArgs (u : IsaWitness.Std.State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor)
    (c : Translate.Cfg) : Prop :=
  InScope u va acc c ∧ DataLoadAcc acc ∧ MemPremises u ∧ (n = 8 ∨ n = 16) ∧ isAligned va (n / 2) =
      true ∧
  ¬ inQuantity16 va n ∧ (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false ∧
  runVal (BigEndian acc.acctype) u = some false ∧
  (∀ alt ∈ (translate c (memOf u) (accessOf acc true) va).alts, ∀ pa attrs ng gp, alt.outcome = .ok
      pa attrs ng gp →
    (∀ i < readHalf n, isMMIO (pa + i) = false) ∧ pa + readHalf n ≤ 2 ^ 56 ∧
      ReadBacked (readHalf n) pa {u with mem := applyUpdate c.ee u.mem alt.update}) ∧
  (∀ low t, ReadPost u (translate c (memOf u) (accessOf acc true) va) c.ee (readHalf n) low t →
    InScope t (BitVec.addInt va (readHalf n)) acc c ∧
      ∀ alt ∈ (translate c (memOf t) (accessOf acc true) (BitVec.addInt va (readHalf n))).alts,
        ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
          (∀ i < readHalf n, isMMIO (pa + i) = false) ∧ pa + readHalf n ≤ 2 ^ 56 ∧
            ReadBacked (readHalf n) pa {t with mem := applyUpdate c.ee t.mem alt.update})
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3MemPremises:211
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem.Store.Atomic IsaWitness.Std.Mem.ExclusiveMonitor IsaWitness.Std.Forms.Branch
set_option autoImplicit false
/-- Call-site arguments for `Mem.Call.readP` (`Mem_read__1`), wiring `S3ReadAbort.memReadP_runOK2`
and `S3ReadCross.memReadP_byteCross_runOK2`. -/
def MemReadPPremise (u : IsaWitness.Std.State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor)
    (pair : Bool) : Prop :=
  (∃ c : Translate.Cfg,
    Translate.InScope u va acc c ∧
    (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false ∧
    (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧
    (pair = true → n = 8 ∨ n = 16) ∧
    Mem.Store.DataLoadAcc acc ∧
    (acc.acqsc || acc.acqpc || acc.relsc) = false ∧
    Mem.Store.inQuantity16 va n ∧
    Mem.Store.MemPremises u ∧
    Translate.runVal (BigEndian acc.acctype) u = some false ∧
    (∀ alt ∈ (Translate.translate c (Translate.memOf u)
      (Translate.accessOf acc (Mem.Store.isAligned va (if pair then n / 2 else n))) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, Translate.isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
          ∀ i < n, ((Translate.applyUpdate c.ee u.mem alt.update).get? (pa + i)).isSome)) ∨
  (∃ c : Translate.Cfg,
    Translate.InScope u va acc c ∧
    (∀ i < n, Translate.InScope u (va + BitVec.ofNat 64 i) acc c) ∧
    (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false ∧
    Mem.Store.DataLoadAcc acc ∧
    Mem.Store.MemPremises u ∧
    (acc.acqsc || acc.acqpc || acc.relsc) = false ∧
    (n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧
    IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int)) = false ∧
    ¬ Mem.Store.inQuantity16 va n ∧
    (∀ i < n, ∀ aligned (t : IsaWitness.Std.State), t.regs = u.regs →
      Translate.Proof.CrossingReadMemory u c acc va n t.mem →
      Translate.Proof.WalkUpdated c acc va n u.mem t.mem →
      ∀ alt ∈ (Translate.translate c (Translate.memOf t) (Translate.accessOf acc aligned) (va +
          BitVec.ofNat 64 i)).alts,
        ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
          (∀ k < 1, Translate.isMMIO (pa + k) = false) ∧ pa + 1 ≤ 2 ^ 56 ∧
            Kit.Closure.UserOnly.ReadBacked 1 pa
                { t with mem := Translate.applyUpdate c.ee t.mem alt.update })) ∨
  (n = 16 ∧ ∃ c : Translate.Cfg, SimdReadArgs u va acc c pair) ∨
  (pair = true ∧ ∃ c : Translate.Cfg, PairCrossReadArgs u va n acc c) ∨
  (∃ c : Translate.Cfg,
    Translate.InScope u va acc c ∧
    (∀ (m : Translate.PhysMem) aligned, ∀ alt ∈ (Translate.translate c m (Translate.accessOf acc
        aligned) va).alts,
      ∃ kind level, alt.outcome = .fault kind level) ∧
    (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false ∧
    Mem.Store.DataLoadAcc acc ∧ Mem.Store.MemPremises u ∧
    (acc.acqsc || acc.acqpc || acc.relsc) = false ∧
    (n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧
    IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int)) = false ∧
    ¬ Mem.Store.inQuantity16 va n) ∨
  (pair = false ∧ (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧ MemReadPremise u va n acc) ∨
  (pair = true ∧ ∃ c : Translate.Cfg,
    Translate.InScope u va acc c ∧
    (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false ∧
    Mem.Store.DataLoadAcc acc ∧
    (acc.acqsc || acc.acqpc || acc.relsc) = true ∧
    (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧
    Mem.Store.MemPremises u ∧
    Translate.runVal (BigEndian acc.acctype) u = some false ∧
    (¬ Mem.Store.inQuantity16 va n →
      IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int)) = false) ∧
    (Mem.Store.inQuantity16 va n →
      ∀ alt ∈ (Translate.translate c (Translate.memOf u) (Translate.accessOf acc
        (IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int))))
            va).alts,
        ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
          (∀ i < n, Translate.isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
            Kit.Closure.UserOnly.ReadBacked n pa
                { u with mem := Translate.applyUpdate c.ee u.mem alt.update }) ∧
    (¬ Mem.Store.inQuantity16 va n → ∀ i < n, Translate.InScope u (va + BitVec.ofNat 64 i) acc c) ∧
    (¬ Mem.Store.inQuantity16 va n → ∀ i < n, ∀ aligned (t : IsaWitness.Std.State), t.regs = u.regs
        →
      Translate.Proof.CrossingReadMemory u c acc va n t.mem →
      Translate.Proof.WalkUpdated c acc va n u.mem t.mem →
      ∀ alt ∈ (Translate.translate c (Translate.memOf t) (Translate.accessOf acc aligned) (va +
          BitVec.ofNat 64 i)).alts,
        ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
          (∀ k < 1, Translate.isMMIO (pa + k) = false) ∧ pa + 1 ≤ 2 ^ 56 ∧
            Kit.Closure.UserOnly.ReadBacked 1 pa
                { t with mem := Translate.applyUpdate c.ee t.mem alt.update })) ∨
  (pair = true ∧ ∃ c : Translate.Cfg,
    Translate.InScope u va acc c ∧
    (∀ (m : Translate.PhysMem) aligned, ∀ alt ∈ (Translate.translate c m (Translate.accessOf acc
        aligned) va).alts,
      ∃ kind level, alt.outcome = .fault kind level) ∧
    (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false ∧
    Mem.Store.DataLoadAcc acc ∧ Mem.Store.MemPremises u ∧
    (acc.acqsc || acc.acqpc || acc.relsc) = true ∧
    (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧
    IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int)) = false ∧
    ¬ Mem.Store.inQuantity16 va n)
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3StoreByteCrossValue:41
namespace IsaWitness.Std.Translate.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem.Store IsaWitness.Std.Regime IsaWitness.Std.Translate
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)
set_option autoImplicit false
/-- One lane step of the crossing store: an ok alternative of some lane's walk (`va + j`, `j < n`)
at `m`, its
descriptor update applied to `m`, and one byte stored at its output address. -/
def StoreStep (c : Cfg) (acc : AccessDescriptor) (va : BitVec 64) (n : Nat)
    (m m' : Std.ExtHashMap Nat (BitVec 8)) : Prop :=
  ∃ (aligned : Bool) (j : Nat), j < n ∧
    ∃ alt ∈ (translate c (fun a => m.getD a 0) (accessOf acc aligned) (va + BitVec.ofNat 64
        j)).alts,
      ∃ (pa : Nat) (attrs : Attrs) (ng gp : Bool), alt.outcome = .ok pa attrs ng gp ∧
        ∃ byte : BitVec (8 * 1), m' = storeBytes (applyUpdate c.ee m alt.update) pa byte
end IsaWitness.Std.Translate.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3StoreByteCrossValue:50
namespace IsaWitness.Std.Translate.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem.Store IsaWitness.Std.Regime IsaWitness.Std.Translate
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)
set_option autoImplicit false
/-- `m` is `base` after a sequence of the crossing store's own lane steps (`StoreStep`): the
reflexive-transitive
closure, stated as the least set containing `base` and closed under `StoreStep`. -/
def StoreWalked (c : Cfg) (acc : AccessDescriptor) (va : BitVec 64) (n : Nat)
    (base m : Std.ExtHashMap Nat (BitVec 8)) : Prop :=
  ∀ P : Std.ExtHashMap Nat (BitVec 8) → Prop, P base → (∀ x y, P x → StoreStep c acc va n x y → P y)
      → P m
end IsaWitness.Std.Translate.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3StoreByteCrossValue:146
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem.Store IsaWitness.Std.Regime IsaWitness.Std.Translate
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)
set_option autoImplicit false
/-- OPEN field statement (v10 `memSet2DataByteCross_runOK2V`,
  IsaWitness.Std.Cycle.Proof.S3StoreByteCrossValue). -/
@[reducible] def S3V2F.memSet2DataByteCross_runOK2V : Prop :=
  ∀ {W : Footprint} (hW : WriteFpOK W) {sX u : State}
      (ha64 : sX.regs.PSTATE.nRW = 0#1) (hB : DataMemoryBacked sX) (h : ExecInvW W sX u) {va :
          BitVec 64} {n : Nat}
      {acc : AccessDescriptor} {c : Translate.Cfg} (scope : Translate.InScope u va acc c)
      (scopes : ∀ i < n, Translate.InScope u (va + BitVec.ofNat 64 i) acc c)
      (store : Mem.Store.StoreAcc acc) (memory : Mem.Store.MemPremises u)
      (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
      (value : BitVec (n * 8)) (width : n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (pair : Bool)
      (misaligned : IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else
          (n : Int)) = false)
      (crosses : ¬ Mem.Store.inQuantity16 va n) (little : Translate.runVal (BigEndian acc.acctype) u
          = some false)
      (ram : ∀ i < n, ∀ aligned (t : State), t.regs = u.regs → Translate.Proof.CrossingReadMemory u
          c acc va n t.mem →
        Translate.Proof.StoreWalked c acc va n u.mem t.mem →
        ∀ alt ∈ (Translate.translate c (Translate.memOf t) (Translate.accessOf acc aligned) (va +
            BitVec.ofNat 64 i)).alts,
          ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
            Translate.isMMIO pa = false ∧ pa + 1 ≤ 2 ^ 56 ∧
            ∀ j < n, ∀ a ∈ (Translate.translate c (Translate.memOf u) (Translate.accessOf acc true)
              (va + BitVec.ofNat 64 j)).reads, ∀ k < 8, pa ≠ a + k), RunOK2 (ExecInvW W sX) (ExecW
                  sX) (ReadAbortDone W sX) (Mem_set__2 va n acc pair false value u)
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3StoreCall:246
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Mem IsaWitness.Std.Regime
open IsaWitness.Std.UserView IsaWitness.Std.Exception
set_option autoImplicit false
/-- OPEN field statement (v10 `memSet1_runOK2`, IsaWitness.Std.Cycle.Proof.S3StoreCall). -/
@[reducible] def S3V2F.memSet1_runOK2 : Prop :=
  ∀ {W : Footprint} (hW : WriteFpOK W) {sX u : State} (ha64 : sX.regs.PSTATE.nRW = 0#1)
      (hB : DataMemoryBacked sX) (h : ExecInvW W sX u) {va : BitVec 64} {n : Nat} {acc :
          AccessDescriptor}
      {c : Translate.Cfg} (scope : Translate.InScope u va acc c) (store : Mem.Store.StoreAcc acc)
      (memory : Mem.Store.MemPremises u)
      (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
      (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (quantity : Mem.Store.inQuantity16 va n)
      (little : Translate.runVal (BigEndian acc.acctype) u = some false) (v : BitVec (n * 8))
      (ram : ∀ alt ∈ (Translate.translate c (Translate.memOf u) (Translate.accessOf acc
          (IsAligned__1 va n)) va).alts,
        ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
          (∀ i < n, Translate.isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56)
      (htags : ∀ t, Mem_set__1 va n acc false v u = .ok () t → t.tags = u.tags), RunOK2 (ExecInvW W
          sX) (ExecW sX) (ReadAbortDone W sX) (Mem_set__1 va n acc false v u)
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3StoreCall:262
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Mem IsaWitness.Std.Regime
open IsaWitness.Std.UserView IsaWitness.Std.Exception
set_option autoImplicit false
/-- OPEN field statement (v10 `memSet1Pair_runOK2`, IsaWitness.Std.Cycle.Proof.S3StoreCall). -/
@[reducible] def S3V2F.memSet1Pair_runOK2 : Prop :=
  ∀ {W : Footprint} (hW : WriteFpOK W) {sX u : State} (ha64 : sX.regs.PSTATE.nRW = 0#1)
      (hB : DataMemoryBacked sX) (h : ExecInvW W sX u) {va : BitVec 64} {n : Nat} {acc :
          AccessDescriptor}
      {c : Translate.Cfg} (scope : Translate.InScope u va acc c) (store : Mem.Store.StoreAcc acc)
      (gpr : acc.acctype = .AccessType_GPR) (memory : Mem.Store.MemPremises u) (width : n = 8 ∨ n =
          16)
      (quantity : Mem.Store.inQuantity16 va n) (little : Translate.runVal (BigEndian acc.acctype) u
          = some false)
      (v : BitVec (n * 8))
      (ram : ∀ alt ∈ (Translate.translate c (Translate.memOf u)
        (Translate.accessOf acc (Mem.Store.isAligned va (n / 2))) va).alts,
        ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
          (∀ i < n, Translate.isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56)
      (htags : ∀ t, Mem_set__1 va n acc true v u = .ok () t → t.tags = u.tags), RunOK2 (ExecInvW W
          sX) (ExecW sX) (ReadAbortDone W sX) (Mem_set__1 va n acc true v u)
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3MemPremises:367
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem.Store.Atomic IsaWitness.Std.Mem.ExclusiveMonitor IsaWitness.Std.Forms.Branch
set_option autoImplicit false
/-- Call-site arguments for `Mem.Call.writeP` (`Mem_set__1`), wiring `S3StoreCall.memSet1_runOK2`,
`S3StoreCall.memSet1Pair_runOK2`, `S3StxrCall.exclusiveMemStore_runOK2`, and at pair := true
(decision 138)
`S3StoreCross.memSet2PairCross_runOK2` and `S3StoreByteCrossValue.memSet2DataByteCross_runOK2V`. -/
def MemWritePPremise (u : IsaWitness.Std.State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor)
    (pair : Bool) (v : BitVec (n * 8)) : Prop :=
  (pair = false ∧ ∃ c : Translate.Cfg,
    Translate.InScope u va acc c ∧ Mem.Store.StoreAcc acc ∧ Mem.Store.MemPremises u ∧
    (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false ∧
    (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧ Mem.Store.inQuantity16 va n ∧
    Translate.runVal (BigEndian acc.acctype) u = some false ∧
    (∀ alt ∈ (Translate.translate c (Translate.memOf u) (Translate.accessOf acc (IsAligned__1 va n))
        va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, Translate.isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56) ∧
    (∀ t, Mem_set__1 va n acc false v u = .ok () t → t.tags = u.tags)) ∨
  (pair = true ∧ ∃ c : Translate.Cfg,
    Translate.InScope u va acc c ∧ Mem.Store.StoreAcc acc ∧ acc.acctype = .AccessType_GPR ∧
    Mem.Store.MemPremises u ∧ (n = 8 ∨ n = 16) ∧ Mem.Store.inQuantity16 va n ∧
    Translate.runVal (BigEndian acc.acctype) u = some false ∧
    (∀ alt ∈ (Translate.translate c (Translate.memOf u)
      (Translate.accessOf acc (Mem.Store.isAligned va (n / 2))) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, Translate.isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56) ∧
    (∀ t, Mem_set__1 va n acc true v u = .ok () t → t.tags = u.tags)) ∨
  (pair = false ∧ ∃ c : Translate.Cfg,
    Translate.InScope u va acc c ∧ acc.acctype = .AccessType_GPR ∧ acc.exclusive = true ∧
    acc.rcw = false ∧ acc.write = true ∧ Mem.Store.MemPremises u ∧
    Translate.runVal (BigEndian acc.acctype) u = some false ∧
    (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧
    (Mem.Store.inQuantity16 va n →
      ∀ alt ∈ (Translate.translate c (Translate.memOf u) (Translate.accessOf acc (IsAligned__1 va
          n)) va).alts,
        ∀ pa a g p, alt.outcome = .ok pa a g p → (∀ i < n, Translate.isMMIO (pa + i) = false) ∧ pa +
            n ≤ 2 ^ 56)) ∨
  (pair = true ∧ ∃ c : Translate.Cfg,
    Translate.InScope u va acc c ∧ Mem.Store.StoreAcc acc ∧ acc.acctype = .AccessType_GPR ∧
    Mem.Store.MemPremises u ∧ (n = 8 ∨ n = 16) ∧ Mem.Store.isAligned va (n / 2) = true ∧
    ¬ Mem.Store.inQuantity16 va n ∧ Translate.runVal (BigEndian acc.acctype) u = some false ∧
    (∀ alt ∈ (Translate.translate c (Translate.memOf u) (Translate.accessOf acc true) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < Mem.Store.readHalf n, Translate.isMMIO (pa + i) = false) ∧ pa + Mem.Store.readHalf n
            ≤ 2 ^ 56) ∧
    (∀ low t,
      Mem.Store.StorePost u (Translate.translate c (Translate.memOf u) (Translate.accessOf acc true)
          va) c.ee
        (Mem.Store.readHalf n) low t →
      Translate.InScope t (BitVec.addInt va (Mem.Store.readHalf n)) acc c ∧
        ∀ alt ∈ (Translate.translate c (Translate.memOf t) (Translate.accessOf acc true)
          (BitVec.addInt va (Mem.Store.readHalf n))).alts, ∀ pa attrs ng gp, alt.outcome = .ok pa
              attrs ng gp →
            (∀ i < Mem.Store.readHalf n, Translate.isMMIO (pa + i) = false) ∧ pa +
                Mem.Store.readHalf n ≤ 2 ^ 56)) ∨
  (pair = true ∧ ∃ c : Translate.Cfg,
    Translate.InScope u va acc c ∧
    (∀ i < n, Translate.InScope u (va + BitVec.ofNat 64 i) acc c) ∧
    Mem.Store.StoreAcc acc ∧ Mem.Store.MemPremises u ∧
    (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false ∧
    (n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧
    IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int)) = false ∧
    ¬ Mem.Store.inQuantity16 va n ∧ Translate.runVal (BigEndian acc.acctype) u = some false ∧
    (∀ i < n, ∀ aligned (t : IsaWitness.Std.State), t.regs = u.regs →
      Translate.Proof.CrossingReadMemory u c acc va n t.mem →
      Translate.Proof.StoreWalked c acc va n u.mem t.mem →
      ∀ alt ∈ (Translate.translate c (Translate.memOf t) (Translate.accessOf acc aligned) (va +
          BitVec.ofNat 64 i)).alts,
        ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
          Translate.isMMIO pa = false ∧ pa + 1 ≤ 2 ^ 56 ∧
          ∀ j < n, ∀ a ∈ (Translate.translate c (Translate.memOf u) (Translate.accessOf acc true)
            (va + BitVec.ofNat 64 j)).reads, ∀ k < 8, pa ≠ a + k)) ∨
  (pair = true ∧ ∃ c : Translate.Cfg,
    Translate.InScope u va acc c ∧
    (∀ (m : Translate.PhysMem) aligned, ∀ alt ∈ (Translate.translate c m (Translate.accessOf acc
        aligned) va).alts,
      ∃ kind level, alt.outcome = .fault kind level) ∧
    Mem.Store.StoreAcc acc ∧ Mem.Store.MemPremises u ∧
    (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false ∧
    (n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧
    IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int)) = false ∧
    ¬ Mem.Store.inQuantity16 va n ∧ Translate.runVal (BigEndian acc.acctype) u = some false)
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3StoreCall:108
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Mem IsaWitness.Std.Regime
open IsaWitness.Std.UserView IsaWitness.Std.Exception
set_option autoImplicit false
/-- OPEN field statement (v10 `memSet2_runOK2`, IsaWitness.Std.Cycle.Proof.S3StoreCall). -/
@[reducible] def S3V2F.memSet2_runOK2 : Prop :=
  ∀ {W : Footprint} (hW : WriteFpOK W) {sX u : State} (ha64 : sX.regs.PSTATE.nRW = 0#1)
      (hB : DataMemoryBacked sX) (h : ExecInvW W sX u) {va : BitVec 64} {n : Nat} {acc :
          AccessDescriptor}
      {c : Translate.Cfg} (scope : Translate.InScope u va acc c) (store : Mem.Store.StoreAcc acc)
      (memory : Mem.Store.MemPremises u)
      (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
      (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (quantity : Mem.Store.inQuantity16 va n)
      (little : Translate.runVal (BigEndian acc.acctype) u = some false) (v : BitVec (n * 8))
      (ram : ∀ alt ∈ (Translate.translate c (Translate.memOf u) (Translate.accessOf acc
          (IsAligned__1 va n)) va).alts,
        ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
          (∀ i < n, Translate.isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56)
      (htags : ∀ t, Mem_set__2 va n acc false false v u = .ok () t → t.tags = u.tags), RunOK2
          (ExecInvW W sX) (ExecW sX) (ReadAbortDone W sX) (Mem_set__2 va n acc false false v u)
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3StoreCall:180
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Mem IsaWitness.Std.Regime
open IsaWitness.Std.UserView IsaWitness.Std.Exception
set_option autoImplicit false
/-- OPEN field statement (v10 `memSet2Pair_runOK2`, IsaWitness.Std.Cycle.Proof.S3StoreCall). -/
@[reducible] def S3V2F.memSet2Pair_runOK2 : Prop :=
  ∀ {W : Footprint} (hW : WriteFpOK W) {sX u : State} (ha64 : sX.regs.PSTATE.nRW = 0#1)
      (hB : DataMemoryBacked sX) (h : ExecInvW W sX u) {va : BitVec 64} {n : Nat} {acc :
          AccessDescriptor}
      {c : Translate.Cfg} (scope : Translate.InScope u va acc c) (store : Mem.Store.StoreAcc acc)
      (gpr : acc.acctype = .AccessType_GPR) (memory : Mem.Store.MemPremises u) (width : n = 8 ∨ n =
          16)
      (quantity : Mem.Store.inQuantity16 va n) (little : Translate.runVal (BigEndian acc.acctype) u
          = some false)
      (v : BitVec (n * 8))
      (ram : ∀ alt ∈ (Translate.translate c (Translate.memOf u)
        (Translate.accessOf acc (Mem.Store.isAligned va (n / 2))) va).alts,
        ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
          (∀ i < n, Translate.isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56)
      (htags : ∀ t, Mem_set__2 va n acc true false v u = .ok () t → t.tags = u.tags), RunOK2
          (ExecInvW W sX) (ExecW sX) (ReadAbortDone W sX) (Mem_set__2 va n acc true false v u)
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3StoreSimd:219
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Mem.Store IsaWitness.Std.Regime
set_option autoImplicit false
/-- OPEN field statement (v10 `memSet2SimdHalves_runOK2`, IsaWitness.Std.Cycle.Proof.S3StoreSimd).
  -/
@[reducible] def S3V2F.memSet2SimdHalves_runOK2 : Prop :=
  ∀ {W : Footprint} (hW : WriteFpOK W) {sX u : State}
      (ha64 : sX.regs.PSTATE.nRW = 0#1) (hB : DataMemoryBacked sX) (h : ExecInvW W sX u) {va :
          BitVec 64}
      {acc : AccessDescriptor} {c : Translate.Cfg} (scope : Translate.InScope u va acc c)
      (store : Mem.Store.StoreAcc acc) (memory : Mem.Store.MemPremises u) (pair : Bool)
      (eightAligned : va.toNat % 8 = 0) (simd : acc.acctype = .AccessType_ASIMD)
      (little : Translate.runVal (BigEndian acc.acctype) u = some false) (value : BitVec 128)
      (firstRam : ∀ alt ∈ (Translate.translate c (Translate.memOf u)
        (Translate.accessOf acc (IsAligned__1 va (if pair then 8 else 16))) va).alts,
        ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
          (∀ i < 8, Translate.isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56)
      (secondRam : ∀ low t,
        Mem.Store.PairPost u (Translate.translate c (Translate.memOf u)
          (Translate.accessOf acc (IsAligned__1 va (if pair then 8 else 16))) va) c.ee 8 low t →
        Translate.InScope t (BitVec.addInt va 8) acc c ∧
          ∀ alt ∈ (Translate.translate c (Translate.memOf t)
            (Translate.accessOf acc (IsAligned__1 va (if pair then 8 else 16))) (BitVec.addInt va
                8)).alts,
            ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
              (∀ i < 8, Translate.isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56), RunOK2 (ExecInvW W
                  sX) (ExecW sX) (ReadAbortDone W sX) (Mem_set__2 va 16 acc pair false value u)
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3MemPremises:438
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem.Store.Atomic IsaWitness.Std.Mem.ExclusiveMonitor IsaWitness.Std.Forms.Branch
set_option autoImplicit false
/-- Call-site arguments for `Mem.Call.writePO` (`Mem_set__2`), wiring `S3StoreCall.memSet2_runOK2`,
`S3StoreCall.memSet2Pair_runOK2`, `S3StoreCross.memSet2PairCross_runOK2`,
`S3StoreSimd.memSet2SimdHalves_runOK2`, and `S3StoreByteCrossValue.memSet2DataByteCross_runOK2V`. -/
def MemWritePOPremise (u : IsaWitness.Std.State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor)
    (pair hi : Bool) (v : BitVec (n * 8)) : Prop :=
  (pair = false ∧ hi = false ∧ ∃ c : Translate.Cfg,
    Translate.InScope u va acc c ∧ Mem.Store.StoreAcc acc ∧ Mem.Store.MemPremises u ∧
    (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false ∧
    (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧ Mem.Store.inQuantity16 va n ∧
    Translate.runVal (BigEndian acc.acctype) u = some false ∧
    (∀ alt ∈ (Translate.translate c (Translate.memOf u) (Translate.accessOf acc (IsAligned__1 va n))
        va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, Translate.isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56) ∧
    (∀ t, Mem_set__2 va n acc false false v u = .ok () t → t.tags = u.tags)) ∨
  (pair = true ∧ hi = false ∧ ∃ c : Translate.Cfg,
    Translate.InScope u va acc c ∧ Mem.Store.StoreAcc acc ∧ acc.acctype = .AccessType_GPR ∧
    Mem.Store.MemPremises u ∧ (n = 8 ∨ n = 16) ∧ Mem.Store.inQuantity16 va n ∧
    Translate.runVal (BigEndian acc.acctype) u = some false ∧
    (∀ alt ∈ (Translate.translate c (Translate.memOf u)
      (Translate.accessOf acc (Mem.Store.isAligned va (n / 2))) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, Translate.isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56) ∧
    (∀ t, Mem_set__2 va n acc true false v u = .ok () t → t.tags = u.tags)) ∨
  (pair = true ∧ hi = false ∧ ∃ c : Translate.Cfg,
    Translate.InScope u va acc c ∧ Mem.Store.StoreAcc acc ∧ acc.acctype = .AccessType_GPR ∧
    Mem.Store.MemPremises u ∧ (n = 8 ∨ n = 16) ∧ Mem.Store.isAligned va (n / 2) = true ∧
    ¬ Mem.Store.inQuantity16 va n ∧ Translate.runVal (BigEndian acc.acctype) u = some false ∧
    (∀ alt ∈ (Translate.translate c (Translate.memOf u) (Translate.accessOf acc true) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < Mem.Store.readHalf n, Translate.isMMIO (pa + i) = false) ∧ pa + Mem.Store.readHalf n
            ≤ 2 ^ 56) ∧
    (∀ low t,
      Mem.Store.StorePost u (Translate.translate c (Translate.memOf u) (Translate.accessOf acc true)
          va) c.ee
        (Mem.Store.readHalf n) low t →
      Translate.InScope t (BitVec.addInt va (Mem.Store.readHalf n)) acc c ∧
        ∀ alt ∈ (Translate.translate c (Translate.memOf t) (Translate.accessOf acc true)
          (BitVec.addInt va (Mem.Store.readHalf n))).alts, ∀ pa attrs ng gp, alt.outcome = .ok pa
              attrs ng gp →
            (∀ i < Mem.Store.readHalf n, Translate.isMMIO (pa + i) = false) ∧ pa +
                Mem.Store.readHalf n ≤ 2 ^ 56)) ∨
  (hi = false ∧ ∃ c : Translate.Cfg,
    Translate.InScope u va acc c ∧
    (∀ i < n, Translate.InScope u (va + BitVec.ofNat 64 i) acc c) ∧
    Mem.Store.StoreAcc acc ∧ Mem.Store.MemPremises u ∧
    (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false ∧
    (n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧
    IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int)) = false ∧
    ¬ Mem.Store.inQuantity16 va n ∧ Translate.runVal (BigEndian acc.acctype) u = some false ∧
    (∀ i < n, ∀ aligned (t : IsaWitness.Std.State), t.regs = u.regs →
      Translate.Proof.CrossingReadMemory u c acc va n t.mem →
      Translate.Proof.StoreWalked c acc va n u.mem t.mem →
      ∀ alt ∈ (Translate.translate c (Translate.memOf t) (Translate.accessOf acc aligned) (va +
          BitVec.ofNat 64 i)).alts,
        ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
          Translate.isMMIO pa = false ∧ pa + 1 ≤ 2 ^ 56 ∧
          ∀ j < n, ∀ a ∈ (Translate.translate c (Translate.memOf u) (Translate.accessOf acc true)
            (va + BitVec.ofNat 64 j)).reads, ∀ k < 8, pa ≠ a + k)) ∨
  (n = 16 ∧ hi = false ∧ ∃ c : Translate.Cfg,
    Translate.InScope u va acc c ∧ Mem.Store.StoreAcc acc ∧ Mem.Store.MemPremises u ∧
    va.toNat % 8 = 0 ∧ acc.acctype = .AccessType_ASIMD ∧
    Translate.runVal (BigEndian acc.acctype) u = some false ∧
    (∀ alt ∈ (Translate.translate c (Translate.memOf u)
      (Translate.accessOf acc (IsAligned__1 va (if pair then 8 else 16))) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < 8, Translate.isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56) ∧
    (∀ low t,
      Mem.Store.PairPost u (Translate.translate c (Translate.memOf u)
        (Translate.accessOf acc (IsAligned__1 va (if pair then 8 else 16))) va) c.ee 8 low t →
      Translate.InScope t (BitVec.addInt va 8) acc c ∧
        ∀ alt ∈ (Translate.translate c (Translate.memOf t)
          (Translate.accessOf acc (IsAligned__1 va (if pair then 8 else 16))) (BitVec.addInt va
              8)).alts,
          ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
            (∀ i < 8, Translate.isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56))
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3MemPremises:506
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem.Store.Atomic IsaWitness.Std.Mem.ExclusiveMonitor IsaWitness.Std.Forms.Branch
set_option autoImplicit false
/-- Call-site arguments for `Mem.Call.atomic` (`MemAtomic`), wiring `S3AtomicCall.memAtomic_runOK2`.
  -/
def MemAtomicPremise (u : IsaWitness.Std.State) {k : Nat} (va : BitVec 64)
    (cmp op : BitVec k) (acc : AccessDescriptor) : Prop :=
  ∃ (n : Nat) (hk : k = 8 * n) (c : Translate.Cfg),
    Translate.InScope u va acc c ∧
    AtomicAcc acc ∧
    Mem.Store.MemPremises u ∧
    featureAt u.regs .FEAT_MTE_STORE_ONLY = false ∧
    LdstKit.bigEnd u.regs = false ∧
    (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧
    (Mem.Store.inQuantity16 va n →
      ∀ alt ∈ (Translate.translate c (Translate.memOf u) (Translate.accessOf acc (IsAligned__1 va
          n)) va).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        DataChunk (Translate.applyUpdate c.ee u.mem alt.update) pa n) ∧
    (∀ old final, MemAtomic va (hk ▸ cmp) (hk ▸ op) acc u = .ok old final → final.tags = u.tags)
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.UserView.Decode.Memory.Internal.ExclusiveMonitorNoME:22
namespace IsaWitness.Std.Mem.ExclusiveMonitor
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Regime
open IsaWitness.Std.Mem.Store IsaWitness.Std.Mem.Store.Atomic
open IsaWitness.Std.Exception
set_option autoImplicit false
/-- The flag is written before the model checks the load monitor address. -/
def monitorSetState (s : State) : State :=
  {s with regs := Register.__ExclusiveMonitorSet.set true s.regs}
end IsaWitness.Std.Mem.ExclusiveMonitor

-- v10 IsaWitness.Std.UserView.Decode.Memory.Internal.ExclusiveMonitorNoME:25
namespace IsaWitness.Std.Mem.ExclusiveMonitor
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Regime
open IsaWitness.Std.Mem.Store IsaWitness.Std.Mem.Store.Atomic
open IsaWitness.Std.Exception
set_option autoImplicit false
def monitorAccess (op : MemOp) (s : State) : AccessDescriptor :=
  accExLDST0 op false false (adDraw s) s.regs
end IsaWitness.Std.Mem.ExclusiveMonitor

-- v10 IsaWitness.Std.Cycle.Proof.S3MemPremises:523
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem.Store.Atomic IsaWitness.Std.Mem.ExclusiveMonitor IsaWitness.Std.Forms.Branch
set_option autoImplicit false
/-- Call-site arguments for `Mem.Call.setExclusive` and `Mem.Call.exclusivePass`, wiring
`S3ExclusiveCall.setExclusive_runOK2` and `S3ExclusiveCall.exclusivePass_runOK2`. -/
def MemSetExclusivePremise (W : Footprint) (u : IsaWitness.Std.State) (va : BitVec 64) (size : Int)
    : Prop :=
  Loc.bBool .__ExclusiveMonitorSet ∈ W ∧
  ∃ (n : Nat) (c : Translate.Cfg), size = (n : Int) ∧ n ≤ 16 ∧
    Translate.InScope (monitorSetState u) va (monitorAccess .MemOp_LOAD (monitorSetState u)) c ∧
    Mem.Store.MemPremises (monitorSetState u) ∧
    SecurityEncodingValid (monitorSetState u).regs
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3MemPremises:530
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem.Store.Atomic IsaWitness.Std.Mem.ExclusiveMonitor IsaWitness.Std.Forms.Branch
set_option autoImplicit false
def MemExclusivePassPremise (u : IsaWitness.Std.State) (va : BitVec 64) (size : Int) : Prop :=
  ∃ (n : Nat) (c : Translate.Cfg), size = (n : Int) ∧ n ≤ 16 ∧
    Translate.InScope u va (monitorAccess .MemOp_STORE u) c ∧
    Mem.Store.MemPremises u ∧
    SecurityEncodingValid u.regs
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3CallWriteV2:19
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem.Store.Atomic IsaWitness.Std.Mem.ExclusiveMonitor IsaWitness.Std.Forms.Branch
set_option autoImplicit false
/-- OPEN field statement (v10 `call_runOK2_of_gaps_writeV2`,
  IsaWitness.Std.Cycle.Proof.S3CallWriteV2). -/
@[reducible] def S3V2F.call_runOK2_of_gaps_writeV2 : Prop :=
  ∀ {Q : ∀ {α : Type}, IsaWitness.Std.State → Call α → Prop}
      {W : Footprint} (hW : WriteFpOK W) (hWd : W.Pairwise Exception.Disj)
      {sX u : IsaWitness.Std.State} (ha64 : sX.regs.PSTATE.nRW = 0#1) (hB : DataMemoryBacked sX)
      {calls : List CallKind} {α : Type} (c : Call α) (hk : c.kind ∈ calls) (hI : ExecInvW W sX u)
          (hQ : Q u c)
      (hNT : ¬ PartTakenTerm c)
      (excArgs : ∀ (e : Exc), Q u (.exc e) → ExcCallPremise u e ∨ EL3TrapCallR u e)
      (el3Traps : ∀ (e : Exc), EL3TrapCallR u e →
        RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) ((Call.exc e).run u))
      (memReadArgs :
        (∀ va n acc, Q u (.mem (.read va n acc)) → MemReadPremise u va n acc) ∧
        (∀ va n acc pair, Q u (.mem (.readP va n acc pair)) → MemReadPPremise u va n acc pair))
      (memStoreArgs :
        (∀ va n acc v, Q u (.mem (.write va n acc v)) →
          RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) (Mem_set va n acc v u)) ∧
        (∀ va n acc pair v, Q u (.mem (.writeP va n acc pair v)) → MemWritePPremise u va n acc pair
            v) ∧
        (∀ va n acc pair hi v, Q u (.mem (.writePO va n acc pair hi v)) → MemWritePOPremise u va n
            acc pair hi v))
      (memAtomicArgs : ∀ {k : Nat} (va : BitVec 64) (cmp op : BitVec k) (acc : AccessDescriptor),
        Q u (.mem (.atomic va cmp op acc)) → MemAtomicPremise u va cmp op acc)
      (memExclusiveArgs : ∀ (va : BitVec 64) (size : Int),
        (CallKind.setExclusive ∈ calls → Q u (.mem (.setExclusive va size)) → MemSetExclusivePremise
            W u va size) ∧
        (Q u (.mem (.exclusivePass va size)) → MemExclusivePassPremise u va size))
      (memGcsGuard :
        (∀ v, Q u (.mem (.gcsPush v)) → gcsPushAt u.regs = true) ∧
        (∀ v kind, Q u (.mem (.gcsPop v kind)) → gcsPushAt u.regs = true))
      (memOpenKinds :
        (∀ {k : Nat} (va : BitVec 64) (cmp op : BitVec k) (acc : AccessDescriptor),
          Q u (.mem (.atomicRCW va cmp op acc)) →
          RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.mem (.atomicRCW va cmp op
              acc)).run u)) ∧
        (∀ va acc, Q u (.mem (.tagRead va acc)) →
          RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.mem (.tagRead va acc)).run u)) ∧
        (∀ va acc tag, Q u (.mem (.tagWrite va acc tag)) →
          RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.mem (.tagWrite va acc tag)).run
              u)) ∧
        (∀ va acc, CallKind.load64B ∈ calls → Q u (.mem (.load64B va acc)) →
          RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.mem (.load64B va acc)).run u)) ∧
        (∀ va v acc, CallKind.store64B ∈ calls → Q u (.mem (.store64B va v acc)) →
          RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.mem (.store64B va v acc)).run
              u)) ∧
        (∀ va v acc, CallKind.store64BRet ∈ calls → Q u (.mem (.store64BRet va v acc)) →
          RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.mem (.store64BRet va v acc)).run
              u)))
      (timedWaitCalls : ∀ (tw : TimedWait), CallKind.timedWait ∈ calls → Q u (.userSys (.timedWait
          tw)) →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.userSys (.timedWait tw)).run u))
      (sysCalls : ∀ (op : SysOp), ¬ PartTakenTerm (Call.sys op) → Q u (.sys op) →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.sys op).run u))
      (userSysOtherCalls : ∀ (op : UserSysOp), (∀ tw, op ≠ .timedWait tw) → ¬ PartTakenTerm
          (Call.userSys op) →
        Q u (.userSys op) →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.userSys op).run u))
      (debugCalls : ∀ (op : DebugOp), Q u (.debug op) →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.debug op).run u))
      (failDsbTransaction : Q u .failDsbTransaction →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) (Call.failDsbTransaction.run u))
      (otherCalls :
        (∀ op, CallKind.profile ∈ calls → Q u (.profile op) →
          RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.profile op).run u)) ∧
        (∀ op, CallKind.pac ∈ calls → Q u (.pac op) →
          RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.pac op).run u)) ∧
        (∀ {β : Type} (q : RegQuery β), Q u (.query q) → LdstKit.BigEnd.bigEndPre u.regs → q.pre
            u.regs) ∧
        (∀ d, Q u (.defect d) →
          RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.defect d).run u))), RunOK2
              (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((c.run : SailM α) u)
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3CensusEncFinalV2:25
namespace IsaWitness.Std.Cycle.Proof.S3PartTakenCensusV2
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false
variable (canon : InventoryWitnesses)
/-- OPEN field statement (v10 `census_enc_v2`, IsaWitness.Std.Cycle.Proof.S3CensusEncFinalV2). -/
@[reducible] def S3V2F.census_enc_v2 : Prop :=
  ∀ (inv : InventoryWitnesses) (s : IsaWitness.Std.State) (c : Translate.Cfg) (acc :
      AccessDescriptor),
        S3HypFullG canon inv s c acc → PartTakenInventoryCensus2
          (fun {α : Type} (u : State) (c : Call α) =>
            (NoDefectQ u c → WithWriteV2 @PartTakenQ Mem.security0 Mem.tmeFlag u c) ∧ EncQ u c) inv
end IsaWitness.Std.Cycle.Proof.S3PartTakenCensusV2

-- v10 IsaWitness.Std.Cycle.Proof.S3CensusFp:278
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
set_option autoImplicit false
/-- OPEN field statement (v10 `prog_runOK_execInvTS_sets`, IsaWitness.Std.Cycle.Proof.S3CensusFp).
  -/
@[reducible] def S3V2F.prog_runOK_execInvTS_sets : Prop :=
  ∀ {E : State → Prop} {cs : List CallKind} {rks : List RaiseKind}
      {Q : ∀ {α : Type}, State → Call α → Prop} {Term : ∀ {α : Type}, Call α → Prop}
      (sX : State) (W : Footprint) (hWd : W.Pairwise Exception.Disj)
      (hCall : ∀ {α : Type} (c : Call α) s, c.kind ∈ cs → ExecInvW W sX s → Q s c → ¬ Term c →
        RunOK2 (ExecInvW W sX) (ExecW sX) E ((c.run : SailM α) s))
      (hCallT : ∀ {α : Type} (c : Call α) s, c.kind ∈ cs → ExecInvW W sX s → Q s c → Term c →
        RunOK2 (ExecW sX) (ExecW sX) E ((c.run : SailM α) s))
      (hRaise : ∀ (e : exception) s, RaiseKind.of e ∈ rks → ExecInvW W sX s →
        RunOK2 (ExecInvW W sX) (ExecW sX) E (.error (.User e) s : EStateM.Result _ State Unit))
      (p : Prog) (hQ : p.ViewQuietTS Exception.Iesb.entryReadLocs Term) (hW : ProgSetsSat (CensusSet
          W) p)
      (hC : p.Calls cs) (hR : p.Raises rks) (hCh : p.DrawsSafe) (hA : p.CallArgs Q (fun _ => True)),
          ∀ s, ExecInvW W sX s → RunOK (ExecW sX) E (p.run s)
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3Exact:248
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
set_option autoImplicit false
/-- OPEN field statement (v10 `censusDataLocs_eq`, IsaWitness.Std.Cycle.Proof.S3Exact). -/
@[reducible] def S3V2F.censusDataLocs_eq : Prop :=
  censusDataLocs =
      [.bInt .SEE, .bBitVec_8 .SPESampleSubclass, .bBitVec_2 .SPESampleClass, .bBool
          .SPESampleSubclassValid,
       .field .SP_EL0, .field .FPSR, .nzcv, .bBitVec_64 .SPESampleEvents, .field .SPESampleOpType,
       .bBitVec_64 .GCSPR_EL0, .field .BTypeCompatible,
       -- EL0-writable system state (sys forms, rows 5-8): PSTATE masks and controls (entry reads,
       -- so T-mode only)
       .pstate .D, .pstate .A, .pstate .I, .pstate .F, .pstate .DIT, .pstate .SSBS, .pstate .TCO,
       .field .FPCR, .bBitVec_64 .TPIDR_EL0, .bBitVec_64 .TPIDR2_EL0,
       .bBitVec_64 .PMCR_EL0, .bBitVec_64 .PMSELR_EL0, .bBitVec_64 .PMCCNTR_EL0, .bBitVec_64
           .PMCNTENSET_EL0,
       .bBitVec_64 .PMOVSCLR_EL0, .bBitVec_64 .PMCCFILTR_EL0, .bBitVec_64 .PMSWINC_EL0, .bBitVec_64
           .PMXEVCNTR_EL0,
       .bVector_BitVec_64_32 .PMEVCNTR_EL0, .bBitVec_64 .CNTV_CTL_EL0, .bBitVec_64 .CNTV_CVAL_EL0,
       .bBitVec_64 .CNTP_CTL_EL0, .bBitVec_64 .CNTP_CVAL_EL0, .bInt .__clock_divider, .bInt
           .__last_cycle_count,
       -- exclusive monitor and wait state (ct-1)
       .bBool .__ExclusiveMonitorSet, .bBitVec_1 .EventRegister, .bBool .IsWFEsleep, .bBool
           .IsWFIsleep,
       .bBitVec_32 ._DormantCtlReg, .field .RC, .bBitVec_64 .SCXTNUM_EL0, .bBitVec_64 .DBGDTRTX_EL0,
       .bBitVec_64 .CNTHP_CTL_EL2, .bBitVec_64 .CNTHP_CVAL_EL2, .bBitVec_64 .CNTHV_CTL_EL2,
           .bBitVec_64 .CNTHV_CVAL_EL2, .bBitVec_64 .CNTHPS_CTL_EL2, .bBitVec_64 .CNTHPS_CVAL_EL2,
           .bBitVec_64 .CNTHVS_CTL_EL2, .bBitVec_64 .CNTHVS_CVAL_EL2]
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3Exact:265
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
set_option autoImplicit false
theorem s3DataLocs_eq : s3DataLocs = (List.finRange 31).map Loc.gpr ++ (List.finRange 32).map Loc.z
    ++ censusDataLocs := by
  unfold s3DataLocs; rfl
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3CensusFp:427
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
set_option autoImplicit false
/-- The census locations are the signed `takenLocs` (decision (A)). -/
theorem censusLocs_eq_taken : censusLocs = Cycle.takenLocs := by
  first
  | rfl
  | decide +kernel
  | (unfold censusLocs Cycle.takenLocs branchLocs; rw [s3DataLocs_eq, censusDataLocs_eq])
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3CensusFp:433
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
set_option autoImplicit false
theorem censusWrites_eq_taken {f : Form} (w : FormWitness f) : censusWrites w = Cycle.takenWrites
    w.effects.writes := by
  unfold censusWrites Cycle.takenWrites; rw [censusLocs_eq_taken]
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3CensusFp:438
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
set_option autoImplicit false
/-- The `GapCtx.foot` bound: the census writes outside the call writes lie in `takenLocs` (data and
branch
locations). -/
theorem censusWritesNC_gap {f : Form} {w : FormWitness f} {l : Loc} (h : l ∈ censusWritesNC w) : l ∈
    Cycle.takenLocs := by
  rw [← censusLocs_eq_taken]
  exact of_decide_eq_true (List.mem_filter.1 (List.mem_filter.1 h).1).2
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3PartTakenScoped:105
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem.Store.Atomic IsaWitness.Std.Mem.ExclusiveMonitor IsaWitness.Std.Forms.Branch
set_option autoImplicit false
/-- Two call conditions, proved separately on the same program and guard, hold together. -/
theorem Prog.CallArgs.and {Q S : ∀ {α : Type}, IsaWitness.Std.State → Call α → Prop} :
    ∀ {p : Prog} {G : Regs → Prop}, p.CallArgs Q G → p.CallArgs S G →
      p.CallArgs (fun u c => Q u c ∧ S u c) G
  | .done, _, _, _ => by simp only [Prog.CallArgs]
  | .setRegs _ _ _, _, h, h' => by simp only [Prog.CallArgs] at h h' ⊢; exact Prog.CallArgs.and h h'
  | .bump _ _, _, h, h' => by simp only [Prog.CallArgs] at h h' ⊢; exact Prog.CallArgs.and h h'
  | .skip _ _, _, h, h' => by simp only [Prog.CallArgs] at h h' ⊢; exact Prog.CallArgs.and h h'
  | .peek _ _, _, h, h' =>
      by simp only [Prog.CallArgs] at h h' ⊢; exact fun v => Prog.CallArgs.and (h v) (h' v)
  | .choose _ _ _, _, h, h' =>
      by simp only [Prog.CallArgs] at h h' ⊢; exact fun v => Prog.CallArgs.and (h v) (h' v)
  | .test _ _ _, _, h, h' => by
    simp only [Prog.CallArgs]
        at h h' ⊢; exact ⟨Prog.CallArgs.and h.1 h'.1, Prog.CallArgs.and h.2 h'.2⟩
  | .call _ _, _, h, h' => by
    simp only [Prog.CallArgs] at h h' ⊢
    exact ⟨fun s hs => ⟨h.1 s hs, h'.1 s hs⟩, fun v => Prog.CallArgs.and (h.2 v) (h'.2 v)⟩
  | .raise _, _, _, _ => by simp only [Prog.CallArgs]
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3PartTakenFinalScopedV2:52
namespace IsaWitness.Std.Cycle.Proof
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
set_option autoImplicit false
variable (canon : InventoryWitnesses)
/-- Gap 11 residuals, V2 (decisions 123, 194, 195, 264): the DC / IC translation contract, the
DCZero translation
contract and the DC ZVA store frame. The 14 by-VA leaves and the DC ZVA leaf are proved under them.
-/
abbrev DcLeavesResV2 : Prop :=
  ∀ {W : Footprint} {sX : IsaWitness.Std.State}, (GapCtx canon) W sX →
    DcVa.DcTranslateContract W sX ∧ DcVa.DcZeroTranslateContract W sX ∧ DcVa.ZvaStoreFrame W sX
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3DcClosed:12
namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate.Proof
variable (canon : InventoryWitnesses)
/-- OPEN field statement (v10 `dcLeavesResV2_proved`, IsaWitness.Std.Cycle.Proof.S3DcClosed). -/
@[reducible] def S3V2F.dcLeavesResV2_proved : Prop :=
  (DcLeavesResV2 canon)
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3DrawsInventoryFree:832
namespace IsaWitness.Std.Cycle.Proof.S3PartTakenCensusV2
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
variable (canon : InventoryWitnesses)
/-- OPEN field statement (v10 `drawsSafe_s3_free`, IsaWitness.Std.Cycle.Proof.S3DrawsInventoryFree).
  -/
@[reducible] def S3V2F.drawsSafe_s3_free : Prop :=
  ∀ (inv : InventoryWitnesses) (s : IsaWitness.Std.State) (c : Translate.Cfg)
      (acc : AccessDescriptor), S3HypFullG canon inv s c acc → ∀ (f : Form) (w : FormWitness f), inv
          f = some w →
        ∀ (real : Type) [SailReal real] [SailReal.Laws real] (cs : Case w.spec.Fields), cs ∈
            w.spec.cases →
          ∀ fields, (cs.prog real fields).DrawsSafe
end IsaWitness.Std.Cycle.Proof.S3PartTakenCensusV2

-- v10 IsaWitness.Std.Cycle.Proof.S3El3TrapsGap:317
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Exception.Iesb
open IsaWitness.Std.UserView.Decode IsaWitness.Std.Regime IsaWitness.Std.Translate.Proof
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
/-- OPEN field statement (v10 `el3Traps_of_gapFp`, IsaWitness.Std.Cycle.Proof.S3El3TrapsGap). -/
@[reducible] def S3V2F.el3Traps_of_gapFp : Prop :=
  ∀ {W : Footprint} {sX u : State} (e : Exc)
      (hF : ∃ (ws : List Loc) (cs : List CallKind), W = execWritesFp (ws ++ callWrites cs) ∧ ∀ l ∈
          ws, l ∈ Cycle.takenLocs)
      (hW : WriteFpOK W) (_hD : W.Pairwise Exception.Disj) (ha64 : sX.regs.PSTATE.nRW = 0#1) (hI :
          ExecInvW W sX u)
      (h : EL3TrapCallR u e), RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) ((Call.exc
          e).run u)
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3EsbMain:236
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle
open IsaWitness.Std.Translate.Proof (Frame)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
/-- OPEN field statement (v10 `hintEsbCall_runOK2`, IsaWitness.Std.Cycle.Proof.S3EsbMain). -/
@[reducible] def S3V2F.hintEsbCall_runOK2 : Prop :=
  ∀ {W : Footprint} {sX : IsaWitness.Std.State} {u : IsaWitness.Std.State} (hI : ExecInvW W sX u)
      (hCfg : CycleInterruptEntryConfig u.regs) (hA : (Register.PSTATE.get u.regs).A = 0#1)
      (hV : (SimdAccess.el2At u.regs && _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get u.regs) == 0#1
          &&
        _get_HCR_EL2_Type_AMO (Register.HCR_EL2.get u.regs) == 1#1 &&
        _get_HCR_EL2_Type_VSE (Register.HCR_EL2.get u.regs) == 1#1) = false)
      (hInt : _get_EDSCR_Type_INTdis (Register._EDSCR.get u.regs) = 0#2), RunOK2 (ExecW sX) (ExecW
          sX) (CallTaken W sX) ((Call.userSys (.hint .SystemHintOp_ESB)).run u)
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3FailDsbGap:82
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Forms IsaWitness.Std.UserView
set_option autoImplicit false
variable (canon : InventoryWitnesses)
/-- OPEN field statement (v10 `failDsbTransaction_gap`, IsaWitness.Std.Cycle.Proof.S3FailDsbGap). -/
@[reducible] def S3V2F.failDsbTransaction_gap : Prop :=
  ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (hC : (GapCtx canon) W sX)
      (hI : ExecInvW W sX u) (hQ : PartTakenQ u Call.failDsbTransaction), RunOK2 (ExecInvW W sX)
          (ExecW sX) (CallTaken W sX) (Call.failDsbTransaction.run u)
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3SysRegClose:37
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
/-- pipeline's `GT W sX m`, unfolded. -/
def SysGT (W : Footprint) (sX : IsaWitness.Std.State) (m : SailM Unit) : Prop :=
  ∀ s, ExecInvW W sX s → RunOK2 (ExecW sX) (ExecW sX) (ExcTakenDone W sX) (m s)
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3SysRegClose:54
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
/-- The dispatch facts the closer consumes: pipeline's `sysRegRead_gt` / `sysRegWrite_gt`
conclusions. Every write
encoding is covered: decision 172 retired SVCR / POR_EL0 (EL3 gates RES0, `S3HypG
canon.el3SysTrapRes0`) and decision 184
retired SCXTNUM_EL0 / DBGDTRTX_EL0 (their registers are in `takenLocs`). -/
def SysRegDispatchOK (W : Footprint) (sX : IsaWitness.Std.State) : Prop :=
  (∀ op0 op1 crn crm op2 t : Int, 0 ≤ t ∧ t ≤ 31 → SysGT W sX (AArch64_SysRegRead op0 op1 crn crm
      op2 t)) ∧
  (∀ op0 op1 crn crm op2 t : Int, 0 ≤ t ∧ t ≤ 31 → SysGT W sX (AArch64_SysRegWrite op0 op1 crn crm
      op2 t))
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3SysRegDispatchV2:66
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
/-- **The V2 dispatch statement** (decision 332): `SysRegDispatchOK` on the in-scope encodings. -/
def SysRegDispatchOKV2 (W : Footprint) (sX : IsaWitness.Std.State) : Prop :=
  (∀ op0 op1 crn crm op2 t : Int, 0 ≤ t ∧ t ≤ 31 → EncRange op0 op1 crn crm op2 →
      SysGen.NotImpDefEnc op0 crn →
    SysGT W sX (AArch64_SysRegRead op0 op1 crn crm op2 t)) ∧
  (∀ op0 op1 crn crm op2 t : Int, 0 ≤ t ∧ t ≤ 31 → EncRange op0 op1 crn crm op2 →
      SysGen.NotImpDefEnc op0 crn →
    NotPmuTempxtEnc op0 op1 crn crm op2 →
    NotDbgTempxtEnc op0 op1 crn crm op2 → NotGicTempxtEnc op0 op1 crn crm op2 →
    SysGT W sX (AArch64_SysRegWrite op0 op1 crn crm op2 t))
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3SysRegDispatchV2:75
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
/-- The call-argument scope of the terminal `MRS` / `MSR` calls matching `SysRegDispatchOKV2`. -/
def SysRWScopeV2 : SysOp → Prop
  | .read op0 op1 crn crm op2 _ => EncRange op0 op1 crn crm op2 ∧ SysGen.NotImpDefEnc op0 crn
  | .write op0 op1 crn crm op2 _ => EncRange op0 op1 crn crm op2 ∧ SysGen.NotImpDefEnc op0 crn ∧
                                      NotPmuTempxtEnc op0 op1 crn crm op2 ∧
      NotDbgTempxtEnc op0 op1 crn crm op2 ∧ NotGicTempxtEnc op0 op1 crn crm op2
  | _ => True
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3PartTakenFinalScopedImp:55
namespace IsaWitness.Std.Cycle.Proof
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
set_option autoImplicit false
/-- The terminal `MRS` / `MSR` calls outside the IMPLEMENTATION DEFINED space. -/
@[expose] abbrev SysRWImpScope : SysOp → Prop := SysRWScopeV2
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3PartTakenFinalScopedImp:79
namespace IsaWitness.Std.Cycle.Proof
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
set_option autoImplicit false
/-- The extra conjunct of the widened scope, per call: `MRS` / `MSR` outside the IMPDEF space, and
the configuration at
every system-register call. -/
@[expose] def ExtraImpQ : ∀ {α : Type}, IsaWitness.Std.State → Call α → Prop
  | _, u, .sys op => SysRWImpScope op ∧ CfgScope u
  | _, _, _ => True
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3PartTakenFinalScopedEnc:72
namespace IsaWitness.Std.Cycle.Proof
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
set_option autoImplicit false
/-- `ExtraImpQ` without `EncRange`. -/
@[expose] def ExtraImpQS : ∀ {α : Type}, IsaWitness.Std.State → Call α → Prop
  | _, u, .sys op => SysRWScopeNoEnc op ∧ CfgScope u
  | _, _, _ => True
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3PartTakenFinalScopedImp:84
namespace IsaWitness.Std.Cycle.Proof
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
set_option autoImplicit false
/-- The land run scope, widened (proposal (a)): `LandScopeQ` and `MRS` / `MSR` outside the IMPDEF
  space. -/
@[expose] def LandScopeQImp {α : Type} (u : IsaWitness.Std.State) (c : Call α) : Prop := LandScopeQ
    u c ∧ ExtraImpQ u c
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3PartTakenFinalScopedEnc:77
namespace IsaWitness.Std.Cycle.Proof
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
set_option autoImplicit false
/-- **The land run scope** (decision 338): `LandScopeQImp` without the decoded field ranges. -/
@[expose] def LandScopeQS {α : Type} (u : IsaWitness.Std.State) (c : Call α) : Prop := LandScopeQ u
    c ∧ ExtraImpQS u c
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3PartTakenScoped357:91
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
set_option autoImplicit false
@[expose] def LandScopeQ357 {α : Type} (u : IsaWitness.Std.State) (c : Call α) : Prop :=
  LandScopeQS u c ∧ PmxevReadQ c
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3FormRunClosed:33
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
set_option autoImplicit false
/-- The structural scope with the configuration gives the old land scope. -/
theorem formRunScope357 {α : Type} {u : IsaWitness.Std.State} {c : Call α} (hcfg : CfgScope u)
    (h : LandScopeQ357S u c) : LandScopeQ357 u c := by
  refine ⟨⟨h.1.1, ?_⟩, h.2⟩
  have h0 := h.1.2
  cases c with
  | sys op => exact ⟨h0, hcfg⟩
  | _ => trivial
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3FormRunScopedCfg:104
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem.Store.Atomic IsaWitness.Std.Mem.ExclusiveMonitor IsaWitness.Std.Forms.Branch
set_option autoImplicit false
variable (canon : InventoryWitnesses)
@[expose] def FormRunScopedByCfg (S : ∀ {α : Type}, IsaWitness.Std.State → Call α → Prop) : Prop :=
  ∀ (real : Type) [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses) (s : State) (c :
      Translate.Cfg)
    (acc : AccessDescriptor), S3HypFullG canon inv s c acc → CfgScope s →
    ∀ sF sX sExec drawn w (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ReachExec s sF sX drawn w → ExecForm real inv w sX sExec d cs →
      (cs.prog real d.fields).CallArgs S (fun _ => True) →
    RunOK (ExecW sX) (fun t => t.regs.PSTATE.EL = 0#2 → ExecW sX t) ((cs.prog real d.fields).run
        sExec)
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3EsbInventoryBase:26
namespace IsaWitness.Std.Cycle.Proof
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
/-- The call is not the hint-`ESB` call. -/
@[expose] def NotEsbCall : ∀ {α : Type}, State → Call α → Prop
  | _, _, .userSys (.hint .SystemHintOp_ESB) => False
  | _, _, _ => True
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3EsbWiring:34
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
/-- The three register facts at an `ESB` call state. -/
def EsbCallFacts (r : Regs) : Prop :=
  (Register.PSTATE.get r).A = 0#1 ∧
  (SimdAccess.el2At r && _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get r) == 0#1 &&
    _get_HCR_EL2_Type_AMO (Register.HCR_EL2.get r) == 1#1 &&
    _get_HCR_EL2_Type_VSE (Register.HCR_EL2.get r) == 1#1) = false ∧
  _get_EDSCR_Type_INTdis (Register._EDSCR.get r) = 0#2
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3EsbScope:34
namespace IsaWitness.Std.Cycle.Proof
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
/-- The footprint avoids the five registers `EsbCallFacts` reads. -/
@[expose] def EsbAvoid (W : Footprint) : Prop :=
  (∀ l ∈ W, UserView.LocAlg.overlap (.pstate .A) l = false) ∧
  (∀ l ∈ W, UserView.LocAlg.overlap (.field .FeatureImpl) l = false) ∧
  (∀ l ∈ W, UserView.LocAlg.overlap (.bBitVec_64 .SCR_EL3) l = false) ∧
  (∀ l ∈ W, UserView.LocAlg.overlap (.bBitVec_64 .HCR_EL2) l = false) ∧
  (∀ l ∈ W, UserView.LocAlg.overlap (.bBitVec_32 ._EDSCR) l = false)
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3EsbScope:42
namespace IsaWitness.Std.Cycle.Proof
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
/-- The run condition: not the hint-`ESB` call, or the facts at the decode state with an avoiding
  footprint. -/
@[expose] def EsbRunR (W : Footprint) (sX : State) {α : Type} (u : State) (c : Call α) : Prop :=
  NotEsbCall u c ∨ (EsbCallFacts sX.regs ∧ EsbAvoid W)
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3EsbScope:92
namespace IsaWitness.Std.Cycle.Proof
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
variable (canon : InventoryWitnesses)
/-- OPEN field statement (v10 `esbRunR_callArgs`, IsaWitness.Std.Cycle.Proof.S3EsbScope). -/
@[reducible] def S3V2F.esbRunR_callArgs : Prop :=
  ∀ {real : Type} [SailReal real] {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg}
      {acc : AccessDescriptor} (H : S3HypFullG canon inv s c acc) {sF sX sExec : State} {drawn :
          __InstrEnc × BitVec 32}
      {w : BitVec 32} {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}
      (hReach : ReachExec s sF sX drawn w) (hE : ExecForm real inv w sX sExec d cs), (cs.prog real
          d.fields).CallArgs
        (EsbRunR (execWritesFp (censusWritesNC d.witness ++ callWrites d.witness.effects.calls)) sX)
            (fun _ => True)
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3EsbScope:106
namespace IsaWitness.Std.Cycle.Proof
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
/-- OPEN field statement (v10 `esbFacts_of_runR`, IsaWitness.Std.Cycle.Proof.S3EsbScope). -/
@[reducible] def S3V2F.esbFacts_of_runR : Prop :=
  ∀ {W : Footprint} {sX u : State} {op : UserSysOp} (hI : ExecInvW W sX u)
      (h : EsbRunR W sX u (Call.userSys op)), op = .hint .SystemHintOp_ESB → EsbCallFacts u.regs
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3FormRunScopedCfg:112
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem.Store.Atomic IsaWitness.Std.Mem.ExclusiveMonitor IsaWitness.Std.Forms.Branch
set_option autoImplicit false
theorem callTaken_el0_execW {W : Footprint} {sX t : IsaWitness.Std.State} (h : CallTaken W sX t)
    (hel : t.regs.PSTATE.EL = 0#2) : ExecW sX t := by
  rcases h with ⟨_,⟨el,_,_,_,he,_,ht,_⟩,_⟩ | h
  · rw [hel] at ht
    rcases he with rfl | rfl | rfl <;> contradiction
  · exact h.1.1.1
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3GapCtx:36
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
variable (canon : InventoryWitnesses)
/-- `GapCtx` at the form's footprint, from the S3 hypothesis, the reach, and the census's `Writes ⊆
  takenLocs`. -/
theorem gapCtx_of_run {inv : InventoryWitnesses} {s : IsaWitness.Std.State} {c : Translate.Cfg}
    {acc0 : AccessDescriptor} {sF sX : IsaWitness.Std.State} {drawn : __InstrEnc × BitVec 32} {w :
        BitVec 32}
    (H : S3HypFullG canon inv s c acc0) (hReach : ReachExec s sF sX drawn w) (ws : List Loc) (cs :
        List CallKind)
    (hWs : ∀ l ∈ ws, l ∈ takenLocs) :
    (GapCtx canon) (execWritesFp (ws ++ callWrites cs)) sX :=
  ⟨⟨inv, s, c, acc0, sF, drawn, w, H, hReach⟩, ⟨ws, cs, rfl, hWs⟩⟩
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3MemStateFacts:96
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle
set_option autoImplicit false
/-- OPEN field statement (v10 `execInvW_featureAt_eq`, IsaWitness.Std.Cycle.Proof.S3MemStateFacts).
  -/
@[reducible] def S3V2F.execInvW_featureAt_eq : Prop :=
  ∀ {W : Footprint} {sX u : IsaWitness.Std.State}
      (hI : ExecInvW W sX u) (f : Feature), featureAt u.regs f = featureAt sX.regs f
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3PartTaken:107
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem.Store.Atomic IsaWitness.Std.Mem.ExclusiveMonitor IsaWitness.Std.Forms.Branch
set_option autoImplicit false
theorem mem_execWritesFp_of_mem {ws : List Loc} {l : Loc} (h : l ∈ ws) : l ∈ execWritesFp ws :=
  List.mem_insert_of_mem h
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3PartTaken:110
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem.Store.Atomic IsaWitness.Std.Mem.ExclusiveMonitor IsaWitness.Std.Forms.Branch
set_option autoImplicit false
theorem see_mem_execWritesFp (ws : List Loc) : Loc.bInt .SEE ∈ execWritesFp ws :=
  List.mem_insert_self
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3PartTaken:603
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem.Store.Atomic IsaWitness.Std.Mem.ExclusiveMonitor IsaWitness.Std.Forms.Branch
set_option autoImplicit false
/-- A form calling `setExclusive` has the exclusive monitor in its call footprint. -/
theorem monitor_mem_callWrites {cs : List CallKind} (h : CallKind.setExclusive ∈ cs) :
    Loc.bBool .__ExclusiveMonitorSet ∈ callWrites cs := by
  unfold callWrites
  have : Loc.bBool .__ExclusiveMonitorSet ∈ cs.flatMap callKindWrites :=
    List.mem_flatMap.2 ⟨_, h, by simp [callKindWrites]⟩
  simpa [List.mem_eraseDups] using this
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3PartTaken:611
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem.Store.Atomic IsaWitness.Std.Mem.ExclusiveMonitor IsaWitness.Std.Forms.Branch
set_option autoImplicit false
/-- A form with a `profile` call writes the cycle-ambient profiling state (decision 112). -/
theorem profile_mem_callWrites {cs : List CallKind} (h : CallKind.profile ∈ cs) {l : Loc} (hl : l ∈
    CycleAmbient.tail) :
    l ∈ callWrites cs := by
  unfold callWrites
  have : l ∈ cs.flatMap callKindWrites := List.mem_flatMap.2 ⟨_, h, by
      simpa [callKindWrites] using hl⟩
  simpa [List.mem_eraseDups] using this
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3PartTaken:618
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem.Store.Atomic IsaWitness.Std.Mem.ExclusiveMonitor IsaWitness.Std.Forms.Branch
set_option autoImplicit false
/-- A form with a `pac` call writes `RC` (`callKindWrites .pac = [.field .RC]`). -/
theorem rc_mem_callWrites {cs : List CallKind} (h : CallKind.pac ∈ cs) : Loc.field .RC ∈ callWrites
    cs := by
  unfold callWrites
  have : Loc.field .RC ∈ cs.flatMap callKindWrites := List.mem_flatMap.2 ⟨_, h, by
      simp [callKindWrites]⟩
  simpa [List.mem_eraseDups] using this
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3PartTaken:802
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem.Store.Atomic IsaWitness.Std.Mem.ExclusiveMonitor IsaWitness.Std.Forms.Branch
set_option autoImplicit false
/-- OPEN field statement (v10 `callT_runOK2_of_gaps`, IsaWitness.Std.Cycle.Proof.S3PartTaken). -/
@[reducible] def S3V2F.callT_runOK2_of_gaps : Prop :=
  ∀ {Q : ∀ {α : Type}, IsaWitness.Std.State → Call α → Prop}
      {W : Footprint} {sX u : IsaWitness.Std.State} {α : Type} (c : Call α) (hQ : Q u c) (hT :
          PartTakenTerm c)
      (sysCallsT : ∀ (field : PSTATEField) (operand : BitVec 4), Q u (.sys (.writePState field
          operand)) →
        RunOK2 (ExecW sX) (ExecW sX) (CallTaken W sX) ((Call.sys (.writePState field operand)).run
            u))
      (sysRegCallsT : ∀ (op : SysOp), PartTakenTerm (Call.sys op) → (∀ f o, op ≠ .writePState f o) →
        Q u (.sys op) → RunOK2 (ExecW sX) (ExecW sX) (CallTaken W sX) ((Call.sys op).run u))
      (userSysCallsT : ∀ (op : UserSysOp), PartTakenTerm (Call.userSys op) → Q u (.userSys op) →
        RunOK2 (ExecW sX) (ExecW sX) (CallTaken W sX) ((Call.userSys op).run u)), RunOK2 (ExecW sX)
            (ExecW sX) (CallTaken W sX) ((c.run : SailM α) u)
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3TakenQ:141
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem.Store.Atomic IsaWitness.Std.Mem.ExclusiveMonitor IsaWitness.Std.Forms.Branch
set_option autoImplicit false
/-- The EL3 trap gap (Gap 3b) at `W sX`, as handed to the `userSys` / `sys` terminal routes so that
pipeline's
`FpEl3Trap W sX` / `WfxEl3Trap W sX` / `PacEl3Trap W sX` close against it. -/
def EL3TrapsAt (W : Footprint) (sX : IsaWitness.Std.State) : Prop :=
  ∀ (t : IsaWitness.Std.State) (e : Exc), ExecInvW W sX t → EL3TrapCallR t e →
    RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) ((Call.exc e).run t)
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3TimedWaitCall.Defs:44
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess IsaWitness.Std.Exception
open IsaWitness.Std.Exception.Drive
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
/-- The 4 model wait-state registers written on normal-end paths of `Hint_WFE` / `Hint_WFI`. -/
def waitStateLocs : List Loc :=
  [.bBitVec_1 .EventRegister, .bBool .IsWFEsleep, .bBool .IsWFIsleep, .bBitVec_32 ._DormantCtlReg]
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3PartTakenCensus:109
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem.Store.Atomic IsaWitness.Std.Mem.ExclusiveMonitor IsaWitness.Std.Forms.Branch
set_option autoImplicit false
/-- OPEN field statement (v10 `timedWait_runOK2_el3`, IsaWitness.Std.Cycle.Proof.S3PartTakenCensus).
  -/
@[reducible] def S3V2F.timedWait_runOK2_el3 : Prop :=
  ∀ {W : Footprint} (hW : WriteFpOK W) (hWd : W.Pairwise Exception.Disj)
      (hWait : ∀ l ∈ waitStateLocs, l ∈ W) {sX u : IsaWitness.Std.State} (ha64 : sX.regs.PSTATE.nRW
          = 0#1)
      (hI : ExecInvW W sX u) (hT : EL3TrapsAt W sX) (tw : TimedWait), RunOK2 (ExecInvW W sX) (ExecW
          sX) (CallTaken W sX) ((Call.userSys (.timedWait tw)).run u)
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3PartTakenScoped:136
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem.Store.Atomic IsaWitness.Std.Mem.ExclusiveMonitor IsaWitness.Std.Forms.Branch
set_option autoImplicit false
/-- A form with a `timedWait` call writes the wait state (`callKindWrites .timedWait`, cleanup 3.4).
  -/
theorem waitState_mem_callWrites {cs : List CallKind} (h : CallKind.timedWait ∈ cs) {l : Loc} (hl :
    l ∈ waitStateLocs) :
    l ∈ callWrites cs := by
  unfold callWrites
  have : l ∈ cs.flatMap callKindWrites := List.mem_flatMap.2 ⟨_, h, by
      simpa [callKindWrites, waitStateLocs] using hl⟩
  simpa [List.mem_eraseDups] using this
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3PartTakenScopedCfg:123
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem.Store.Atomic IsaWitness.Std.Mem.ExclusiveMonitor IsaWitness.Std.Forms.Branch
set_option autoImplicit false
variable (canon : InventoryWitnesses)
/-- OPEN field statement (v10 `cfgScope_sX`, IsaWitness.Std.Cycle.Proof.S3PartTakenScopedCfg). -/
@[reducible] def S3V2F.cfgScope_sX : Prop :=
  ∀ {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
      (H : S3HypG canon inv s c acc) {sF sX : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec
          32}
      (hReach : ReachExec s sF sX drawn w) (hFeat : ∀ f, featureAt sX.regs f = featureAt s.regs f)
      (h : CfgScope s), CfgScope sX
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3PartTakenScopedCfg:137
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem.Store.Atomic IsaWitness.Std.Mem.ExclusiveMonitor IsaWitness.Std.Forms.Branch
set_option autoImplicit false
variable (canon : InventoryWitnesses)
/-- OPEN field statement (v10 `cfgScope_of_gap`, IsaWitness.Std.Cycle.Proof.S3PartTakenScopedCfg).
  -/
@[reducible] def S3V2F.cfgScope_of_gap : Prop :=
  ∀ {W : Footprint} {sX u : State} (hC : (GapCtx canon) W sX) (hI : ExecInvW W sX u) (h : CfgScope
      sX), CfgScope u
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3ReachExecInv:461
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Kit.Core.ObservationFrame
set_option autoImplicit false
variable (canon : InventoryWitnesses)
/-- OPEN field statement (v10 `reachExec_execInv`, IsaWitness.Std.Cycle.Proof.S3ReachExecInv). -/
@[reducible] def S3V2F.reachExec_execInv : Prop :=
  ∀ {inv : InventoryWitnesses} {s : IsaWitness.Std.State} {c : Translate.Cfg}
      {acc : AccessDescriptor} (H : S3HypFullG canon inv s c acc)
      {sF sX : IsaWitness.Std.State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
      (hReach : ReachExec s sF sX drawn w), ExecInv sX sX ∧ DataMemoryBacked sX ∧ sX.regs.PSTATE.nRW
          = 0#1 ∧ sX.regs.FeatureImpl = s.regs.FeatureImpl
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3Slice:42
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Forms.AddSubImm
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
/-- `__DecodeExecute` on an A64 word, when not halted and when decoding raises no SEE exception, is
`__DecodeA64`
at the current PC. (An SEE exception makes `__DecodeExecute` decode again; every other error is
rethrown.) -/
theorem decodeExecute_eq {real : Type} [SailReal real] (w : BitVec 32) (s : State)
    (hnoHalt : Halted () s = .ok false s)
    (hnoSEE : ∀ e t, (__DecodeA64 (real := real) (BitVec.toNat s.regs._PC) w : SailM Unit) s =
      .error (.User e) t → IsSEE e = false) :
    (__DecodeExecute (real := real) .__A64 w : SailM Unit) s =
      (__DecodeA64 (real := real) (BitVec.toNat s.regs._PC) w : SailM Unit) s := by
  unfold __DecodeExecute
  simp only [bind, EStateM.bind, hnoHalt, Bool.false_eq_true, ↓reduceIte,
    __TryDecodeExecute, ExecuteA64, PreSail.sailTryCatch, sailTryCatch,
    EStateM.tryCatch, PreSail.readReg_apply, Register._PC]
  cases h : (__DecodeA64 (real := real) (BitVec.toNat s.regs._PC) w : SailM Unit) s with
  | ok v t => rfl
  | error err t =>
    cases err with
    | User e =>
      have he := hnoSEE e t h
      simp only [he, Bool.false_eq_true, ↓reduceIte]
      rfl
    | _ => rfl
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3PartStmts:103
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
variable (canon : InventoryWitnesses)
/-- **(e1) Readiness at decode.** At the real pre-decode state of a classified word: user-ready for
the form (in
particular `SEE < seeIndex`), not halted, and cycle-execute ready. (Feeds
`s3_decodeExecute_of_classify` and (c).) -/
def PartReadyExec : Prop :=
  ∀ (inv : InventoryWitnesses) (s : State) (c : Translate.Cfg) (acc : AccessDescriptor), S3HypFullG
      canon inv s c acc →
    ∀ sF sX drawn w (d : DecodedForm inv), ReachExec s sF sX drawn w → classify inv w = some d →
      UserReady d.form sX ∧ Halted () sX = .ok false sX ∧ CycleExecReady sX ∧ Mem.Store.MemPremises
          sX
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3ReadyExec:323
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Kit.Closure.WKeep (W)
set_option autoImplicit false
variable (canon : InventoryWitnesses)
/-- OPEN field statement (v10 `s3_partReadyExec`, IsaWitness.Std.Cycle.Proof.S3ReadyExec). -/
@[reducible] def S3V2F.s3_partReadyExec : Prop :=
  (PartReadyExec canon)
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3TerminalCallStrict:218
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
set_option autoImplicit false
/-- OPEN field statement (v10 `prog_runOK_execInvTS`,
  IsaWitness.Std.Cycle.Proof.S3TerminalCallStrict). -/
@[reducible] def S3V2F.prog_runOK_execInvTS : Prop :=
  ∀ {E : State → Prop} {ws : List Loc} {cs : List CallKind} {rks : List RaiseKind}
      {Q : ∀ {α : Type}, State → Call α → Prop} {Term : ∀ {α : Type}, Call α → Prop}
      (sX : State) (W : Footprint)
      (hWd : W.Pairwise Exception.Disj) (hwW : ∀ l ∈ ws, l ∈ W) (hws : ∀ l ∈ ws, l ∈ s3DataLocs)
      (hCall : ∀ {α : Type} (c : Call α) s, c.kind ∈ cs → ExecInvW W sX s → Q s c → ¬ Term c →
        RunOK2 (ExecInvW W sX) (ExecW sX) E ((c.run : SailM α) s))
      (hCallT : ∀ {α : Type} (c : Call α) s, c.kind ∈ cs → ExecInvW W sX s → Q s c → Term c →
        RunOK2 (ExecW sX) (ExecW sX) E ((c.run : SailM α) s))
      (hRaise : ∀ (e : exception) s, RaiseKind.of e ∈ rks → ExecInvW W sX s →
        RunOK2 (ExecInvW W sX) (ExecW sX) E (.error (.User e) s : EStateM.Result _ State Unit))
      (p : Prog) (hQ : p.ViewQuietTS Exception.Iesb.entryReadLocs Term) (hW : p.Writes ws) (hC :
          p.Calls cs)
      (hR : p.Raises rks) (hCh : p.DrawsSafe) (hA : p.CallArgs Q (fun _ => True)), ∀ s, ExecInvW W
          sX s → RunOK (ExecW sX) E (p.run s)
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3TimedWaitEl3:62
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess IsaWitness.Std.Exception
open IsaWitness.Std.Exception.Drive
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
/-- `RunOK2` is monotone in the taken-exception end (local copy of
`S3PartTaken.runOK2_weaken_taken`,
which this module cannot import). -/
theorem runOK2_weaken_taken {α : Type} {Is Iw : IsaWitness.Std.State → Prop}
    {E1 E2 : IsaWitness.Std.State → Prop} {r : EStateM.Result (Sail.Error exception)
        IsaWitness.Std.State α}
    (hE : ∀ t, E1 t → E2 t) (h : RunOK2 Is Iw E1 r) : RunOK2 Is Iw E2 r := by
  cases r with
  | ok a s => exact h
  | error e s =>
    cases e with
    | User eu =>
      unfold RunOK2 at h ⊢
      refine ⟨h.1, ?_⟩
      by_cases ht : IsExceptionTaken eu = true
      · simp only [ht, ↓reduceIte] at h ⊢; exact hE s h.2
      · simp only [ht] at h ⊢; exact h.2
    | _ => exact h
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3WaitPremises:71
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
set_option autoImplicit false
/-- Call-site wait premise for the plain `WFE` / `WFI` hints (boss fdef): they run the same
`Hint_WFE` / `Hint_WFI`
bodies as the timed forms, so their wait-state locations must be in the footprint. EL3 `TWE` / `TWI`
traps are
allowed outcomes (`EL3TrapCall`), not premises. Other hints need nothing. -/
def HintWaitPremise (W : Footprint) : SystemHintOp → Prop
  | .SystemHintOp_WFE => ∀ l ∈ waitStateLocs, l ∈ W
  | .SystemHintOp_WFI => ∀ l ∈ waitStateLocs, l ∈ W
  | _ => True
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenArmPS:42
namespace IsaWitness.Std.Cycle.Proof.SysGen
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
set_option autoImplicit false
/-- OPEN field statement (v10 `sys_writePState_runOK2`,
  IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenArmPS). -/
@[reducible] def S3V2F.sys_writePState_runOK2 : Prop :=
  ∀ {W : Footprint} {sX u : State} (field : PSTATEField) (operand : BitVec 4)
      (hI : ExecInvW W sX u)
      (hQ : field ∈ [.PSTATEField_SSBS, .PSTATEField_DIT, .PSTATEField_TCO, .PSTATEField_DAIFSet,
        .PSTATEField_DAIFClr] ∨ featureAt u.regs .FEAT_SME = true), RunOK2 (ExecW sX) (ExecW sX)
            (ExcTakenDone W sX) ((Call.sys (.writePState field operand)).run u)
end IsaWitness.Std.Cycle.Proof.SysGen

-- v10 IsaWitness.Std.Cycle.Proof.S3GapAtomicArgs:91
namespace IsaWitness.Std.Cycle.Proof
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem IsaWitness.Std.Mem.Store IsaWitness.Std.Mem.Store.Atomic
    IsaWitness.Std.Translate
set_option autoImplicit false
variable (canon : InventoryWitnesses)
/-- OPEN field statement (v10 `memAtomicArgs_of_gapCtx`,
  IsaWitness.Std.Cycle.Proof.S3GapAtomicArgs). -/
@[reducible] def S3V2F.memAtomicArgs_of_gapCtx : Prop :=
  ∀ {W : Footprint} {sX u : IsaWitness.Std.State} {k : Nat}
      (va : BitVec 64) (cmp op : BitVec k) (acc : AccessDescriptor)
      {inv : InventoryWitnesses} {s : IsaWitness.Std.State} {c : Translate.Cfg} {acc0 :
          AccessDescriptor}
      {sF : IsaWitness.Std.State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
      (H : S3HypFullG canon inv s c acc0) (hReach : ReachExec s sF sX drawn w)
      (hSO0 : featureAt s.regs .FEAT_MTE_STORE_ONLY = false)
      (hB : DataMemoryBacked sX) (hI : ExecInvW W sX u) (hQ : PartTakenQ u (.mem (.atomic va cmp op
          acc))), MemAtomicPremise u va cmp op acc
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3GapDebug:20
namespace IsaWitness.Std.Cycle.Proof
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
/-- OPEN field statement (v10 `debugCalls_gap`, IsaWitness.Std.Cycle.Proof.S3GapDebug). -/
@[reducible] def S3V2F.debugCalls_gap : Prop :=
  ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (op : DebugOp), WriteFpOK W → W.Pairwise
      Exception.Disj → sX.regs.PSTATE.nRW = 0#1 → ExecInvW W sX u →
      PartTakenQ u (.debug op) →
      RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.debug op).run u)
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3GapExclusive:56
namespace IsaWitness.Std.Cycle.Proof
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem IsaWitness.Std.Mem.ExclusiveMonitor IsaWitness.Std.UserView.Decode
set_option autoImplicit false
/-- OPEN field statement (v10 `memExclusiveArgs_gap`, IsaWitness.Std.Cycle.Proof.S3GapExclusive). -/
@[reducible] def S3V2F.memExclusiveArgs_gap : Prop :=
  ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (va : BitVec 64) (size : Int), W.Pairwise
      Exception.Disj → DataMemoryBacked sX → Mem.Store.MemPremises sX → ExecInvW W sX u →
      (Loc.bBool .__ExclusiveMonitorSet ∈ W → PartTakenQ u (.mem (.setExclusive va size)) →
        MemSetExclusivePremise W u va size) ∧
      (PartTakenQ u (.mem (.exclusivePass va size)) → MemExclusivePassPremise u va size)
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3GapOpenKinds:19
namespace IsaWitness.Std.Cycle.Proof
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
set_option autoImplicit false
theorem memOpenKinds_gap {W : Footprint} {sX u : IsaWitness.Std.State} :
    WriteFpOK W → W.Pairwise Exception.Disj → sX.regs.PSTATE.nRW = 0#1 → DataMemoryBacked sX →
    ExecInvW W sX u →
    (∀ {k : Nat} (va : BitVec 64) (cmp op : BitVec k) (acc : AccessDescriptor),
      PartTakenQ u (.mem (.atomicRCW va cmp op acc)) →
      RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.mem (.atomicRCW va cmp op acc)).run
          u)) ∧
    (∀ va acc, PartTakenQ u (.mem (.tagRead va acc)) →
      RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.mem (.tagRead va acc)).run u)) ∧
    (∀ va acc tag, PartTakenQ u (.mem (.tagWrite va acc tag)) →
      RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.mem (.tagWrite va acc tag)).run u))
          ∧
    (∀ va acc, featureAt u.regs .FEAT_LS64 = false → PartTakenQ u (.mem (.load64B va acc)) →
      RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.mem (.load64B va acc)).run u)) ∧
    (∀ va v acc, featureAt u.regs .FEAT_LS64 = false → PartTakenQ u (.mem (.store64B va v acc)) →
      RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.mem (.store64B va v acc)).run u)) ∧
    (∀ va v acc, featureAt u.regs .FEAT_LS64_V = false ∧ featureAt u.regs .FEAT_LS64_ACCDATA = false
        →
      PartTakenQ u (.mem (.store64BRet va v acc)) →
      RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.mem (.store64BRet va v acc)).run u))
          := by
  intro _ _ _ _ _
  refine ⟨fun _ _ _ _ hq => (hq : False).elim, fun _ _ hq => (hq : False).elim,
    fun _ _ _ hq => (hq : False).elim, fun _ _ hf hq => ?_, fun _ _ _ hf hq => ?_, fun _ _ _ hf
        hq => ?_⟩
  · change featureAt u.regs .FEAT_LS64 = true at hq
    rw [hf] at hq; cases hq
  · change featureAt u.regs .FEAT_LS64 = true at hq
    rw [hf] at hq; cases hq
  · change featureAt u.regs .FEAT_LS64_V = true ∨ featureAt u.regs .FEAT_LS64_ACCDATA = true at hq
    rw [hf.1, hf.2] at hq; simp at hq
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3GapOpenKinds:48
namespace IsaWitness.Std.Cycle.Proof
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
set_option autoImplicit false
/-- Gap 3 at `PartTakenQ`: the `Exc` clause of `PartTakenQ` is the gap's conclusion. -/
theorem excArgs_gap {W : Footprint} {sX u : IsaWitness.Std.State} (e : Exc) :
    ExecInvW W sX u → PartTakenQ u (.exc e) → ExcCallPremise u e ∨ EL3TrapCallR u e :=
  fun _ hq => hq
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3GapOpenKinds:53
namespace IsaWitness.Std.Cycle.Proof
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
set_option autoImplicit false
/-- Gap 8 at `PartTakenQ`: the GCS clauses of `PartTakenQ` are the gap's conclusion. -/
theorem memGcsGuard_gap {W : Footprint} {sX u : IsaWitness.Std.State} :
    ExecInvW W sX u →
    (∀ v, PartTakenQ u (.mem (.gcsPush v)) → Forms.Branch.gcsPushAt u.regs = true) ∧
    (∀ v kind, PartTakenQ u (.mem (.gcsPop v kind)) → Forms.Branch.gcsPushAt u.regs = true) :=
  fun _ => ⟨fun _ hq => hq, fun _ _ hq => hq⟩
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3GapReadArgs:45
namespace IsaWitness.Std.Cycle.Proof
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem IsaWitness.Std.Mem.Store IsaWitness.Std.Translate
set_option autoImplicit false
/-- The `.read` clause of `PartTakenQ` (decision 106, Proposal A). -/
@[expose] def ReadQ (u : IsaWitness.Std.State) (n : Nat) (acc : AccessDescriptor) : Prop :=
  (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧
  (acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD) ∧ acc.write = false ∧ acc.read =
      true ∧
  acc.atomicop = false ∧ acc.rcw = false ∧
  (acc.el = u.regs.PSTATE.EL ∨ acc.el = EL0) ∧ (acc.ss = Mem.security0 u.regs ∨ acc.ss =
      SecurityState.SS_NonSecure) ∧ (acc.transactional = Mem.tmeFlag u.regs ∨ acc.transactional =
      false) ∧
  acc.nonfault = false ∧ acc.firstfault = false ∧ acc.ls64 = false ∧ acc.tagaccess = false ∧
  acc.a32lsmd = false ∧ (acc.exclusive = true → acc.acctype = .AccessType_GPR)
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3GapReadArgsClose:31
namespace IsaWitness.Std.Cycle.Proof
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
set_option autoImplicit false
/-- `PartTakenQ`'s `.read` clause is `ReadQ`. -/
theorem readQ_of {u : IsaWitness.Std.State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    (hQ : PartTakenQ u (.mem (.read va n acc))) : ReadQ u n acc := by
  unfold PartTakenQ at hQ
  exact hQ
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3GapReadArgs:351
namespace IsaWitness.Std.Cycle.Proof
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem IsaWitness.Std.Mem.Store IsaWitness.Std.Translate
set_option autoImplicit false
/-- The `.readP` clause of `PartTakenQ` (decision 106, Proposal A). -/
@[expose] def ReadPQ (u : IsaWitness.Std.State) (n : Nat) (acc : AccessDescriptor) (pair : Bool) :
    Prop :=
  (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧
  (pair = true → n = 8 ∨ n = 16) ∧
  Mem.Store.DataLoadAcc acc ∧
  (acc.el = u.regs.PSTATE.EL ∨ acc.el = EL0) ∧ (acc.ss = Mem.security0 u.regs ∨ acc.ss =
      SecurityState.SS_NonSecure) ∧ (acc.transactional = Mem.tmeFlag u.regs ∨ acc.transactional =
      false) ∧
  acc.nonfault = false ∧ acc.firstfault = false ∧ acc.ls64 = false ∧ acc.tagaccess = false ∧
  acc.a32lsmd = false
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3GapReadArgsClose:37
namespace IsaWitness.Std.Cycle.Proof
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
set_option autoImplicit false
/-- `PartTakenQ`'s `.readP` clause gives `ReadPQ` (it adds `GPR → unordered`). -/
theorem readPQ_of {u : IsaWitness.Std.State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    {pair : Bool}
    (hQ : PartTakenQ u (.mem (.readP va n acc pair))) : ReadPQ u n acc pair := by
  unfold PartTakenQ at hQ
  obtain ⟨h1, h2, h3, -, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hQ
  exact ⟨h1, h2, h3, h5, h6, h7, h8, h9, h10, h11, h12⟩
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3GapStoreArgs:477
namespace IsaWitness.Std.Cycle.Proof
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem IsaWitness.Std.Mem.Store IsaWitness.Std.Translate
set_option autoImplicit false
/-- The `.writeP` clause of `PartTakenQ` (S3TakenQ) with `el`/`ss`/`transactional` fixed under the
invariant
(decision 157). -/
@[expose] def WritePQ (n : Nat) (acc : AccessDescriptor) (pair : Bool) : Prop :=
  (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧
  acc.el = EL0 ∧ acc.ss = SecurityState.SS_NonSecure ∧
  (acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD) ∧
  acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
  acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false ∧
  acc.write = true ∧ acc.read = false ∧ acc.atomicop = false ∧ acc.rcw = false ∧
  (acc.exclusive = true → acc.acctype = .AccessType_GPR) ∧
  (pair = true → n = 8 ∨ n = 16) ∧
  (pair = true → acc.acctype = .AccessType_GPR ∧ acc.exclusive = false) ∧
  (acc.exclusive = false → acc.acqsc = false ∧ acc.acqpc = false ∧ acc.relsc = false) ∧
  (acc.exclusive = true → pair = false) ∧
  pair = true
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3GapStoreArgs:491
namespace IsaWitness.Std.Cycle.Proof
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem IsaWitness.Std.Mem.Store IsaWitness.Std.Translate
set_option autoImplicit false
/-- OPEN field statement (v10 `writePQ_of`, IsaWitness.Std.Cycle.Proof.S3GapStoreArgs). -/
@[reducible] def S3V2F.writePQ_of : Prop :=
  ∀ {u : IsaWitness.Std.State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {pair : Bool}
      {v : BitVec (n * 8)} {W : Footprint} {sX : IsaWitness.Std.State} (hI : ExecInvW W sX u)
      (hQ : PartTakenQ u (.mem (.writeP va n acc pair v))), WritePQ n acc pair
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3GapStraddleArgs:162
namespace IsaWitness.Std.Cycle.Proof
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem IsaWitness.Std.Mem.Store IsaWitness.Std.Translate
set_option autoImplicit false
/-- OPEN field statement (v10 `memReadPremise_of_readQ_any`,
  IsaWitness.Std.Cycle.Proof.S3GapStraddleArgs). -/
@[reducible] def S3V2F.memReadPremise_of_readQ_any : Prop :=
  ∀ {W : Footprint} {sX u : IsaWitness.Std.State}
      (hB : DataMemoryBacked sX) (hM : Mem.Store.MemPremises sX) (hI : ExecInvW W sX u)
      {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} (hQ : ReadQ u n acc), MemReadPremise u va
          n acc
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3GapStraddleArgs:198
namespace IsaWitness.Std.Cycle.Proof
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem IsaWitness.Std.Mem.Store IsaWitness.Std.Translate
set_option autoImplicit false
/-- OPEN field statement (v10 `memReadPPremise_of_readPQ_any`,
  IsaWitness.Std.Cycle.Proof.S3GapStraddleArgs). -/
@[reducible] def S3V2F.memReadPPremise_of_readPQ_any : Prop :=
  ∀ {W : Footprint} {sX u : IsaWitness.Std.State}
      (hB : DataMemoryBacked sX) (hM : Mem.Store.MemPremises sX) (hI : ExecInvW W sX u)
      {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {pair : Bool} (hQ : ReadPQ u n acc pair),
          MemReadPPremise u va n acc pair
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3GapStraddleArgs:400
namespace IsaWitness.Std.Cycle.Proof
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem IsaWitness.Std.Mem.Store IsaWitness.Std.Translate
set_option autoImplicit false
/-- OPEN field statement (v10 `memWritePPremise_of_writePQ_any`,
  IsaWitness.Std.Cycle.Proof.S3GapStraddleArgs). -/
@[reducible] def S3V2F.memWritePPremise_of_writePQ_any : Prop :=
  ∀ {W : Footprint} (hW : WriteFpOK W) {sX u : IsaWitness.Std.State}
      (ha64 : sX.regs.PSTATE.nRW = 0#1)
      (hB : DataMemoryBacked sX) (hM : Mem.Store.MemPremises sX) (hI : ExecInvW W sX u)
      {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {pair : Bool} (v : BitVec (n * 8))
      (hQ : WritePQ n acc pair), MemWritePPremise u va n acc pair v
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3GapWriteV2:15
namespace IsaWitness.Std.Cycle.Proof
open Sail ArmFull ArmFull.Functions IsaWitness.Std
set_option autoImplicit false
/-- OPEN field statement (v10 `memWrite_runOK2_of_writeV2`,
  IsaWitness.Std.Cycle.Proof.S3GapWriteV2). -/
@[reducible] def S3V2F.memWrite_runOK2_of_writeV2 : Prop :=
  ∀ {W : Footprint} (hW : WriteFpOK W) {sX u : State}
      (ha64 : sX.regs.PSTATE.nRW = 0#1) (hB : DataMemoryBacked sX)
      (hM : Mem.Store.MemPremises sX) (hI : ExecInvW W sX u)
      {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {v : BitVec (n * 8)}
      (hq : WithWriteV2 @PartTakenQ Mem.security0 Mem.tmeFlag u (.mem (.write va n acc v))), RunOK2
          (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) (Mem_set va n acc v u)
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3OtherCalls:25
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle
set_option autoImplicit false
variable (canon : InventoryWitnesses)
/-- OPEN field statement (v10 `otherCalls_gap`, IsaWitness.Std.Cycle.Proof.S3OtherCalls). -/
@[reducible] def S3V2F.otherCalls_gap : Prop :=
  ∀ {W : Footprint} {sX u : IsaWitness.Std.State}
      (hC : (GapCtx canon) W sX) (hW : WriteFpOK W) (hWd : W.Pairwise Exception.Disj) (ha64 :
          sX.regs.PSTATE.nRW = 0#1)
      (hI : ExecInvW W sX u) (hT : EL3TrapsAt W sX), (∀ op, PartTakenQ u (.profile op) → (∀ l ∈
          CycleAmbient.tail, l ∈ W) →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.profile op).run u)) ∧
      (∀ op, PartTakenQ u (.pac op) → Loc.field .RC ∈ W →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.pac op).run u)) ∧
      (∀ {α : Type} (q : RegQuery α), PartTakenQ u (.query q) → LdstKit.BigEnd.bigEndPre u.regs →
          q.pre u.regs) ∧
      (∀ d, PartTakenQ u (.defect d) →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.defect d).run u))
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3PartTakenFinalScopedImp:101
namespace IsaWitness.Std.Cycle.Proof
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
set_option autoImplicit false
/-- `PMUSERENR_EL0.SW = 0` at every call state of the gap (the body of surge-stageb's
  `PerfSwOffAt`). -/
@[expose] def PmuSwOffAt (W : Footprint) (sX : IsaWitness.Std.State) : Prop :=
  ∀ u : IsaWitness.Std.State, ExecInvW W sX u → _get_PMUSERENR_EL0_Type_SW
      (Register.PMUSERENR_EL0.get u.regs) = 0#1
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3PartTakenScoped357:73
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
set_option autoImplicit false
def SysRegDispatchOK357 (W : Footprint) (sX : IsaWitness.Std.State) : Prop :=
  (∀ op0 op1 crn crm op2 t : Int, 0 ≤ t ∧ t ≤ 31 → EncRange op0 op1 crn crm op2 →
      SysGen.NotImpDefEnc op0 crn →
    NotPmxevCntrEnc op0 op1 crn crm op2 →
    SysGT W sX (AArch64_SysRegRead op0 op1 crn crm op2 t)) ∧
  (∀ op0 op1 crn crm op2 t : Int, 0 ≤ t ∧ t ≤ 31 → EncRange op0 op1 crn crm op2 →
      SysGen.NotImpDefEnc op0 crn →
    NotPmuTempxtEnc op0 op1 crn crm op2 →
    NotDbgTempxtEnc op0 op1 crn crm op2 → NotGicTempxtEnc op0 op1 crn crm op2 →
    SysGT W sX (AArch64_SysRegWrite op0 op1 crn crm op2 t))
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysSpmOffDefs:22
namespace IsaWitness.Std.Cycle.Proof.SysGen
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.UserView
set_option autoImplicit false
/-- (boss decision, SPM class; config field for signed batch 3) EL0 access to the system PMU is off:
`MDSCR_EL1.EnSPM = 0` (the Linux default). -/
def SpmUserAccessOff (s : State) : Prop :=
  _get_MDSCR_EL1_Type_EnSPM (Register.MDSCR_EL1.get s.regs) = 0#1
end IsaWitness.Std.Cycle.Proof.SysGen

-- v10 IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysSpmOffDefs:26
namespace IsaWitness.Std.Cycle.Proof.SysGen
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.UserView
set_option autoImplicit false
/-- `SpmUserAccessOff` at every `ExecInvW` state; the explicit premise of the roots that test
  `MDSCR_EL1.EnSPM`. -/
def SpmOffAt (W : Footprint) (sX : State) : Prop :=
  ∀ u : State, ExecInvW W sX u → SpmUserAccessOff u
end IsaWitness.Std.Cycle.Proof.SysGen

-- v10 IsaWitness.Std.Cycle.Proof.S3PartTakenScoped357:119
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
set_option autoImplicit false
variable (canon : InventoryWitnesses)
abbrev SysRegDispatchClosedPt357 : Prop :=
  ∀ {W : Footprint} {sX : IsaWitness.Std.State}, (GapCtx canon) W sX → WriteFpOK W → W.Pairwise
      Exception.Disj →
    sX.regs.PSTATE.nRW = 0#1 → SysGen.SpmOffAt W sX → PmuSwOffAt W sX →
    featureAt sX.regs .FEAT_S1PIE = false → featureAt sX.regs .FEAT_S1POE = false → tdccAtom.holds
        sX.regs = true →
    SysRegDispatchOK357 W sX
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3PartTakenBoundFinal:21
namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false
variable (canon : InventoryWitnesses)
/-- OPEN field statement (v10 `sysRegDispatchClosedPt357_proved`,
  IsaWitness.Std.Cycle.Proof.S3PartTakenBoundFinal). -/
@[reducible] def S3V2F.sysRegDispatchClosedPt357_proved : Prop :=
  (SysRegDispatchClosedPt357 canon)
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3PartTakenFinal:67
namespace IsaWitness.Std.Cycle.Proof
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
set_option autoImplicit false
/-- OPEN field statement (v10 `userSysOtherCalls_gap`, IsaWitness.Std.Cycle.Proof.S3PartTakenFinal).
  -/
@[reducible] def S3V2F.userSysOtherCalls_gap : Prop :=
  ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (op : UserSysOp)
      (hne : ∀ tw, op ≠ .timedWait tw) (hnt : ¬ PartTakenTerm (Call.userSys op)) (hI : ExecInvW W sX
          u)
      (hZva : SysLeafOK W sX DC_ZVA_SysOpsWrite_4df78ae16ed9b1bc), RunOK2 (ExecInvW W sX) (ExecW sX)
          (CallTaken W sX) ((Call.userSys op).run u)
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3PartTakenFinalScoped:52
namespace IsaWitness.Std.Cycle.Proof
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
set_option autoImplicit false
/-- The land scope names no `.defect` call (decision 167), so the census condition `CensusQ` gives
  `PartTakenQ` under it. -/
theorem noDefect_of_callScope {α : Type} (u : IsaWitness.Std.State) (c : Call α) (h : CallScopeQ u
    c) : NoDefectQ u c := by
  cases c <;> first | trivial | exact h | exact h.1 | exact h.2
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3SysRegClose:47
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
/-- burn-5's field condition of `SysGen.sys_writePState_runOK2`. -/
abbrev PStateFieldScope (field : PSTATEField) (u : IsaWitness.Std.State) : Prop :=
  field ∈ [.PSTATEField_SSBS, .PSTATEField_DIT, .PSTATEField_TCO, .PSTATEField_DAIFSet,
      .PSTATEField_DAIFClr] ∨
    featureAt u.regs .FEAT_SME = true
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3PartTakenFinal:90
namespace IsaWitness.Std.Cycle.Proof
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
set_option autoImplicit false
/-- Gap 11T residual: burn-5's `SysGen.sys_writePState_runOK2`. -/
abbrev WritePStateRes : Prop :=
  ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (field : PSTATEField) (operand : BitVec 4),
    ExecInvW W sX u → PStateFieldScope field u →
    RunOK2 (ExecW sX) (ExecW sX) (ExcTakenDone W sX) ((Call.sys (.writePState field operand)).run u)
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3PartTakenFinalScopedEnc:82
namespace IsaWitness.Std.Cycle.Proof
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
set_option autoImplicit false
theorem landScopeQImp_of {α : Type} (u : IsaWitness.Std.State) (c : Call α) (hS : LandScopeQS u c)
    (hE : EncQ u c) :
    LandScopeQImp u c := by
  obtain ⟨h1, h2⟩ := hS
  refine ⟨h1, ?_⟩
  cases c with
  | sys op =>
    cases op <;> simp only [ExtraImpQS, ExtraImpQ, SysRWScopeNoEnc, SysRWImpScope, SysRWScopeV2,
        EncQ] at h2 hE ⊢ <;>
      first | exact h2 | exact ⟨⟨hE, h2.1⟩, h2.2⟩ | exact ⟨⟨hE, h2.1⟩, h2.2⟩ | simp_all
  | _ => simp only [ExtraImpQS, ExtraImpQ] at h2 ⊢
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3PartTakenScoped357:111
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
set_option autoImplicit false
variable (canon : InventoryWitnesses)
abbrev SysRegCallsT357 : Prop :=
  ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (op : SysOp), (GapCtx canon) W sX → PartTakenTerm
      (Call.sys op) →
    (∀ f o, op ≠ .writePState f o) →
    WriteFpOK W → W.Pairwise Exception.Disj → sX.regs.PSTATE.nRW = 0#1 → DataMemoryBacked sX →
    UserView.CycleInterruptEntryConfig u.regs → EL3TrapsAt W sX → ExecInvW W sX u →
    (PartTakenQ u (.sys op) ∧ LandScopeQImp u (.sys op) ∧ PmxevReadQ (.sys op)) →
    RunOK2 (ExecW sX) (ExecW sX) (CallTaken W sX) ((Call.sys op).run u)
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3PartTakenScoped357:126
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
set_option autoImplicit false
variable (canon : InventoryWitnesses)
/-- OPEN field statement (v10 `sysRegCallsT357_of_closedPt`,
  IsaWitness.Std.Cycle.Proof.S3PartTakenScoped357). -/
@[reducible] def S3V2F.sysRegCallsT357_of_closedPt : Prop :=
  ∀ (closed : (SysRegDispatchClosedPt357 canon)), (SysRegCallsT357 canon)
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3ReadyExec:279
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Kit.Closure.WKeep (W)
set_option autoImplicit false
variable (canon : InventoryWitnesses)
/-- OPEN field statement (v10 `memPremises_reachExec`, IsaWitness.Std.Cycle.Proof.S3ReadyExec). -/
@[reducible] def S3V2F.memPremises_reachExec : Prop :=
  ∀ {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
      (H : S3HypFullG canon inv s c acc) {sF sX : State} {drawn : __InstrEnc × BitVec 32} {w :
          BitVec 32}
      (hReach : ReachExec s sF sX drawn w) (hM : Mem.Store.MemPremises s), Mem.Store.MemPremises sX
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3SeeRetryFinal:29
namespace IsaWitness.Std.Cycle.Proof.S3SeeRetryFinal
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
    IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
variable (canon : InventoryWitnesses)
/-- OPEN field statement (v10 `seeRetryInv_of_link`, IsaWitness.Std.Cycle.Proof.S3SeeRetryFinal). -/
@[reducible] def S3V2F.seeRetryInv_of_link : Prop :=
  ∀ {inv : InventoryWitnesses}
      (link : ∀ (f : Form) (w : FormWitness f), inv f = some w → canon f = some w)
      (hDraws : ∀ (f : Form) (w : FormWitness f), inv f = some w →
        ∀ (real : Type) [SailReal real] [SailReal.Laws real] (cs : Case w.spec.Fields), cs ∈
            w.spec.cases →
          ∀ fields, (cs.prog real fields).DrawsSafe)
      {real : Type} [SailReal real] [SailReal.Laws real]
      {w : BitVec 32} {sX sExec : IsaWitness.Std.State} {d0 : DecodedForm inv}
      {c0 : Case d0.witness.spec.Fields} {e : exception}
      (_hcl : classify inv w = some d0) (hc0 : c0 ∈ d0.witness.spec.cases) (_hctx : c0.ctx.Holds
          sX.regs)
      (hrun : (c0.prog real d0.fields).run sX = .error (.User e) sExec) (hsee : IsSEE e = true)
      (hEI : ExecInv sX sX), ExecInvW [.bInt .SEE] sX sExec
end IsaWitness.Std.Cycle.Proof.S3SeeRetryFinal

-- v10 IsaWitness.Std.Cycle.Proof.S3SysCalls:127
namespace IsaWitness.Std.Cycle.Proof
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
set_option autoImplicit false
variable (canon : InventoryWitnesses)
/-- OPEN field statement (v10 `sysCalls_gap`, IsaWitness.Std.Cycle.Proof.S3SysCalls). -/
@[reducible] def S3V2F.sysCalls_gap : Prop :=
  ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (op : SysOp) (hC : (GapCtx canon) W sX)
      (hNT : ¬ PartTakenTerm (Call.sys op)) (hW : WriteFpOK W) (hWd : W.Pairwise Exception.Disj)
      (ha64 : sX.regs.PSTATE.nRW = 0#1) (hI : ExecInvW W sX u) (hQ : PartTakenQ u (.sys op))
      (hTZ : SysTagZeroScope op)
      -- The 14 by-VA DC / IC leaves (proved under the translation contract, decision 194) and DC
      -- ZVA (named, decision 195).
      (hDcByVa : ∀ leaf ∈ dcByVaLeaves, SysLeafOK W sX leaf)
      (hZva : SysLeafOK W sX DC_ZVA_SysOpsWrite_4df78ae16ed9b1bc), RunOK2 (ExecInvW W sX) (ExecW sX)
          (CallTaken W sX) ((Call.sys op).run u)
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3SysRegClose:107
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
variable (canon : InventoryWitnesses)
/-- OPEN field statement (v10 `sysCallsT_of_writePState`, IsaWitness.Std.Cycle.Proof.S3SysRegClose).
  -/
@[reducible] def S3V2F.sysCallsT_of_writePState : Prop :=
  ∀ (hPS : ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (field : PSTATEField) (operand : BitVec
      4),
        ExecInvW W sX u → PStateFieldScope field u →
        RunOK2 (ExecW sX) (ExecW sX) (ExcTakenDone W sX) ((Call.sys (.writePState field
            operand)).run u)), ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (field : PSTATEField)
            (operand : BitVec 4),
        (GapCtx canon) W sX → ExecInvW W sX u → PartTakenQ u (.sys (.writePState field operand)) →
        RunOK2 (ExecW sX) (ExecW sX) (CallTaken W sX) ((Call.sys (.writePState field operand)).run
            u)
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3EsbWiring:72
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
variable (canon : InventoryWitnesses)
/-- OPEN field statement (v10 `esbCallFacts_reachExec`, IsaWitness.Std.Cycle.Proof.S3EsbWiring). -/
@[reducible] def S3V2F.esbCallFacts_reachExec : Prop :=
  ∀ {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
      (H : S3HypG canon inv s c acc) {sF sX : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec
          32}
      (hReach : ReachExec s sF sX drawn w) (h : EsbCallFacts s.regs), EsbCallFacts sX.regs
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3UserSysCallsT:151
namespace IsaWitness.Std.Cycle.Proof
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
set_option autoImplicit false
variable (canon : InventoryWitnesses)
/-- OPEN field statement (v10 `userSysCallsT_gap`, IsaWitness.Std.Cycle.Proof.S3UserSysCallsT). -/
@[reducible] def S3V2F.userSysCallsT_gap : Prop :=
  ∀ {W : Footprint} {sX : IsaWitness.Std.State} {u : IsaWitness.Std.State} (op : UserSysOp) (_hC :
      (GapCtx canon) W sX)
      (hTerm : PartTakenTerm (Call.userSys op))
      (hW : WriteFpOK W) (hWd : W.Pairwise Exception.Disj) (ha64 : sX.regs.PSTATE.nRW = 0#1)
      (_hB : DataMemoryBacked sX) (hCfg : UserView.CycleInterruptEntryConfig u.regs) (hT :
          EL3TrapsAt W sX)
      (hI : ExecInvW W sX u) (hQ : PartTakenQ u (.userSys op))
      -- burn-5's Gap 11T at this state, in its gap shape: the assembly passes `fun f o => sysCallsT
      -- f o hC hI`
      (hWP : ∀ f o, PartTakenQ u (.sys (.writePState f o)) →
        RunOK2 (ExecW sX) (ExecW sX) (CallTaken W sX) ((Call.sys (.writePState f o)).run u))
      -- Q12d (decision 115): word-scoped, from the assembly via `esbCallFacts_reachExec`
      (hEsb : op = .hint .SystemHintOp_ESB → EsbCallFacts u.regs), RunOK2 (ExecW sX) (ExecW sX)
          (CallTaken W sX) ((Call.userSys op).run u)
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3PartTakenScoped357CfgW:41
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
set_option autoImplicit false
/-- The structural scope with the configuration gives the old land scope. -/
theorem landScopeQ357_of_S {α : Type} {u : IsaWitness.Std.State} {c : Call α} (hcfg : CfgScope u)
    (h : LandScopeQ357S u c) : LandScopeQ357 u c := by
  refine ⟨⟨h.1.1, ?_⟩, h.2⟩
  have h0 := h.1.2
  cases c with
  | sys op => exact ⟨h0, hcfg⟩
  | _ => trivial
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3GapStoreArgs:604
namespace IsaWitness.Std.Cycle.Proof
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem IsaWitness.Std.Mem.Store IsaWitness.Std.Translate
set_option autoImplicit false
/-- **Gap 5 `.writePO`** (decision 138 (a)): `PartTakenQ` rules the call out. -/
theorem writePO_absurd {u : IsaWitness.Std.State} {va : BitVec 64} {n : Nat} {acc :
    AccessDescriptor} {pair : Bool}
    {hi : Bool} {v : BitVec (n * 8)} (hQ : PartTakenQ u (.mem (.writePO va n acc pair hi v))) :
        False := by
  unfold PartTakenQ at hQ
  exact hQ
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3PartTakenScoped357CfgW:50
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
set_option autoImplicit false
/-- `writePO_absurd` at the V2 write condition (the `writePO` clause is unchanged). -/
theorem writePO_absurdV2 {u : IsaWitness.Std.State} {va : BitVec 64} {n : Nat} {acc :
    AccessDescriptor} {pair : Bool}
    {hi : Bool} {v : BitVec (n * 8)}
    (hQ : WithWriteV2 @PartTakenQ Mem.security0 Mem.tmeFlag u (.mem (.writePO va n acc pair hi v)))
        : False := by
  unfold WithWriteV2 at hQ
  exact writePO_absurd hQ
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3PartTakenScoped:124
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem.Store.Atomic IsaWitness.Std.Mem.ExclusiveMonitor IsaWitness.Std.Forms.Branch
set_option autoImplicit false
variable (canon : InventoryWitnesses)
/-- **(d-taken), run-scoped (decisions 159.3, 160).** `PartTaken` for runs whose executing case
program meets the call
predicate `S` at every call (`RunScope S`: a SCOPE EXCLUSION on the actual run, card rows). -/
@[expose] def PartTakenScopedBy (S : ∀ {α : Type}, IsaWitness.Std.State → Call α → Prop) : Prop :=
  ∀ (real : Type) [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses) (s : State) (c :
      Translate.Cfg)
    (acc : AccessDescriptor), S3HypFullG canon inv s c acc →
    ∀ sF sX sExec drawn w (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ReachExec s sF sX drawn w → ExecForm real inv w sX sExec d cs →
      (cs.prog real d.fields).CallArgs S (fun _ => True) →
    ∀ tE, (cs.prog real d.fields).run sExec = .error (.User (.Error_ExceptionTaken ())) tE →
      tE.regs.PSTATE.EL ≠ 0#2 →
      ∃ t cls, ExceptionOutcomeTaken (takenWrites d.witness.effects.writes ++ callWrites
          d.witness.effects.calls ++ [.bInt .SEE]) cls sX tE ∧
        SyncEnd tE t ∧ EdscrOk t
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3PartTakenScopedCfgDefs:24
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
set_option autoImplicit false
variable (canon : InventoryWitnesses)
/-- **(d-taken), run-scoped, configuration at the actual start (D363).** `PartTakenScopedBy` with
`CfgScope s` as a premise on
the run's actual start state; `S` (in `Prog.CallArgs`) is meant to be structural. -/
@[expose] def PartTakenScopedByCfg (S : ∀ {α : Type}, IsaWitness.Std.State → Call α → Prop) : Prop
    :=
  ∀ (real : Type) [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses) (s : State) (c :
      Translate.Cfg)
    (acc : AccessDescriptor), S3HypFullG canon inv s c acc → CfgScope s →
    ∀ sF sX sExec drawn w (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ReachExec s sF sX drawn w → ExecForm real inv w sX sExec d cs →
      (cs.prog real d.fields).CallArgs S (fun _ => True) →
    ∀ tE, (cs.prog real d.fields).run sExec = .error (.User (.Error_ExceptionTaken ())) tE →
      tE.regs.PSTATE.EL ≠ 0#2 →
      ∃ t cls, ExceptionOutcomeTaken (takenWrites d.witness.effects.writes ++ callWrites
          d.witness.effects.calls ++ [.bInt .SEE]) cls sX tE ∧
        SyncEnd tE t ∧ EdscrOk t
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3PartTakenBridge:89
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.UserView.LocAlg
set_option autoImplicit false
/-- OPEN field statement (v10 `exceptionOutcomeTaken_mono`,
  IsaWitness.Std.Cycle.Proof.S3PartTakenBridge). -/
@[reducible] def S3V2F.exceptionOutcomeTaken_mono : Prop :=
  ∀ {E E' : Footprint} (hE : E ⊆ E') {cls : ExceptionClass} {s t : State}, ExceptionOutcomeTaken E
      cls s t → ExceptionOutcomeTaken E' cls s t
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly:41
namespace IsaWitness.Std.UserView
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Mem IsaWitness.Std.Regime IsaWitness.Std.SimdAccess
open IsaWitness.Std.Kit.Core.ObservationFrame
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000
theorem cycleExecReady_iff (s : State) : CycleExecReady s ↔ StepReady s ∧ NonSecureCycle s.regs :=
    Iff.rfl
end IsaWitness.Std.UserView

-- v10 IsaWitness.Std.Cycle.Proof.S3ScopedV2:68
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
variable (canon : InventoryWitnesses)
/-- D363 checks configuration at the initial state. The structural call scope covers
executing cases, including the case at sExec when a retry has a target. -/
def S3ClassifiedScopedV2 (S : ∀ {α : Type}, State → Call α → Prop) : Prop :=
  ∀ (real : Type) [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses) (s : State)
    (c : Translate.Cfg) (acc : AccessDescriptor), S3HypFullG canon inv s c acc → CfgScope s →
    WitnessedRetry inv s c acc → S3RunScope real S inv s → S3ConclusionV2 real inv s c acc
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3PartStmts:169
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
variable (canon : InventoryWitnesses)
/-- **(f) Retire and end.** (AMENDMENT (signed by Doug 2026-12-10): split into normal and early-end
arms;
AMENDMENT (signed by Doug 2026-12-10): executing form reached via `ExecForm`.) -/
def PartRetire : Prop :=
  (∀ (real : Type) [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses) (s : State) (c :
      Translate.Cfg)
    (acc : AccessDescriptor), S3HypFullG canon inv s c acc →
    ∀ sF sX sExec drawn w (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ReachExec s sF sX drawn w → ExecForm real inv w sX sExec d cs →
    LdxpOverlap128Word w = false →
    ∀ sR, (cs.prog real d.fields).run sExec = .ok () sR →
      ∃ sP t, (PMUEvent PMU_EVENT_INST_RETIRED : SailM Unit) sR = .ok () sP ∧ userEnd sP = .ok () t
          ∧
        EndOfInstructionPost sR t ∧ t.regs.PSTATE.EL = 0#2 ∧ EdscrOk t) ∧
  (∀ (real : Type) [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses) (s : State) (c :
      Translate.Cfg)
    (acc : AccessDescriptor), S3HypFullG canon inv s c acc →
    ∀ sF sX sExec drawn w (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ReachExec s sF sX drawn w → ExecForm real inv w sX sExec d cs →
    LdxpOverlap128Word w = false →
    ∀ sMid, (cs.prog real d.fields).run sExec = .error (.User (.Error_ExceptionTaken ())) sMid →
      sMid.regs.PSTATE.EL = 0#2 →
      ∃ t, userEnd sMid = .ok () t ∧ EndOfInstructionPost sMid t ∧ t.regs.PSTATE.EL = 0#2 ∧ EdscrOk
          t)
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3EarlyEnd.Defs:33
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
/-- The early-end retirement postcondition (`PartRetire.2` conclusion) at an EL0 state `sMid`. -/
def EarlyEndDone (sMid : IsaWitness.Std.State) : Prop :=
  ∃ t : IsaWitness.Std.State,
    userEnd sMid = .ok () t ∧ EndOfInstructionPost sMid t ∧ t.regs.PSTATE.EL = 0#2 ∧ EdscrOk t
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3EarlyEnd:46
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
theorem earlyEndDone_iff (sMid : IsaWitness.Std.State) :
    EarlyEndDone sMid ↔
      ∃ t : IsaWitness.Std.State,
        userEnd sMid = .ok () t ∧ EndOfInstructionPost sMid t ∧ t.regs.PSTATE.EL = 0#2 ∧ EdscrOk t
            :=
  Iff.rfl
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3EarlyEnd:53
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
/-- OPEN field statement (v10 `earlyEndDone_of_execW`, IsaWitness.Std.Cycle.Proof.S3EarlyEnd). -/
@[reducible] def S3V2F.earlyEndDone_of_execW : Prop :=
  ∀ {sX u : IsaWitness.Std.State} (h : ExecW sX u), u.regs.PSTATE.EL = 0#2 ∧ EarlyEndDone u
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3PartStmts:39
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
/-- A cycle that ends in an interrupt entry of a class allowed by `P`, measured from the cycle start
  `s`. -/
def ExcEnd (P : ExceptionClass → Prop) (s t : State) : Prop :=
  ∃ cls, P cls ∧ InterruptOutcome cls s t ∧ EdscrOk t
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.UserView.Cycle.Internal.CycleStmt:70
namespace IsaWitness.Std.UserView
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
open ArmFull.Register
set_option autoImplicit false
variable {real : Type} [SailReal real]
/-- `__TopLevel`'s exception handler (SError entry; `ExceptionTaken` is a normal end). -/
def topHandler (e : exception) : SailM Unit :=
  match e with
  | .Error_SError iesb_req =>
    (do
      let w__2 ← (( do (UsingAArch32 ()) ) : SailM Bool )
      if (w__2 : Bool)
      then (AArch32_TakePhysicalSErrorException iesb_req)
      else (AArch64_TakePhysicalSErrorException iesb_req))
  | .Error_ExceptionTaken () => (pure (()))
  | e => sailThrow (e)
end IsaWitness.Std.UserView

-- v10 IsaWitness.Std.UserView.Cycle.Internal.CycleStmt:191
namespace IsaWitness.Std.UserView
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
open ArmFull.Register
set_option autoImplicit false
variable {real : Type} [SailReal real]
/-- **Cycle split** (statement). On a state that is not halted, the step is `cycleDraws`, then under
`topHandler`
the interrupt decision; with no interrupt, the literal `RESET` check and `__InstructionExecute`. -/
def CycleSplit : Prop :=
  ∀ (real : Type) [SailReal real] (s : State), Debug.Off s →
    (__TopLevel (real := real) () : SailM Unit) s =
      (do
        let req ← cycleDraws
        sailTryCatch (do
            let taken ← (TakePendingInterrupts req)
            if (! taken : Bool)
            then
              (do
                let w__1 ← (( do readReg Branchtypetaken ) : SailM BranchType )
                if ((BEq.beq w__1 BranchType.BranchType_RESET) : Bool)
                then
                  (do
                    (CheckResetCatch ())
                    writeReg Branchtypetaken BranchType.BranchType_UNKNOWN)
                else (pure (()))
                (__InstructionExecute (real := real) ()))
            else (pure (())))
          topHandler) s
end IsaWitness.Std.UserView

-- v10 IsaWitness.Std.Cycle.Proof.S3PartStmts:43
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
/-- `__TopLevel`'s catch block (from `CycleSplit`) with the not-taken continuation abstracted. -/
noncomputable def interruptCatch (req : InterruptReq) (k : SailM Unit) : SailM Unit :=
  sailTryCatch (do
      let taken ← TakePendingInterrupts req
      if (! taken : Bool) then k else pure ())
    topHandler
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3PartStmts:57
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
variable (canon : InventoryWitnesses)
/-- **(a1) Interrupt decision.** The draws succeed; either a pending interrupt is taken (for every
not-taken
continuation the catch block ends normally with an IRQ/FIQ/SError entry from `s`), or none is taken.
-/
def PartInterrupt : Prop :=
  ∀ (inv : InventoryWitnesses) (s : State) (c : Translate.Cfg) (acc : AccessDescriptor), S3HypFullG
      canon inv s c acc →
    ∃ req s0, cycleDraws s = .ok req s0 ∧
      ((∀ k : SailM Unit, ∃ t, interruptCatch req k s0 = .ok () t ∧
          ExcEnd (fun cls => cls = .irq ∨ cls = .fiq ∨ cls = .serror) s t) ∨
       ∃ s1, TakePendingInterrupts req s0 = .ok false s1)
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3PartInterrupt:86
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
set_option autoImplicit false
variable (canon : InventoryWitnesses)
/-- OPEN field statement (v10 `s3_partInterrupt`, IsaWitness.Std.Cycle.Proof.S3PartInterrupt). -/
@[reducible] def S3V2F.s3_partInterrupt : Prop :=
  (PartInterrupt canon)
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3PartStmts:95
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
variable (canon : InventoryWitnesses)
/-- **(a4) Mid.** After a successful fetch, `userMid` succeeds. -/
def PartMid : Prop :=
  ∀ (inv : InventoryWitnesses) (s : State) (c : Translate.Cfg) (acc : AccessDescriptor), S3HypFullG
      canon inv s c acc →
    ∀ s4 drawn w sF, ReachFetch s s4 drawn →
      (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s4 = .ok (.__A64, w) sF →
      ∃ sX, userMid .__A64 w sF = .ok () sX
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3PartMidRetire:59
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
variable (canon : InventoryWitnesses)
/-- OPEN field statement (v10 `s3_partMid`, IsaWitness.Std.Cycle.Proof.S3PartMidRetire). -/
@[reducible] def S3V2F.s3_partMid : Prop :=
  (PartMid canon)
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3PartStmts:66
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
variable (canon : InventoryWitnesses)
/-- **(a2) Prefix to the fetch.** After a not-taken interrupt decision, the RESET check,
`userPrefix` and
`userFetchAddr` succeed, the last returning the cycle-start PC. -/
def PartPrefix : Prop :=
  ∀ (inv : InventoryWitnesses) (s : State) (c : Translate.Cfg) (acc : AccessDescriptor), S3HypFullG
      canon inv s c acc →
    ∀ req s0 s1, cycleDraws s = .ok req s0 → TakePendingInterrupts req s0 = .ok false s1 →
      ∃ s2 drawn s3 s4, resetCheck s1 = .ok () s2 ∧ userPrefix s2 = .ok drawn s3 ∧
        userFetchAddr s3 = .ok s.regs._PC s4
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3PartPrefixFetch:22
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
variable (canon : InventoryWitnesses)
/-- OPEN field statement (v10 `s3_partPrefix`, IsaWitness.Std.Cycle.Proof.S3PartPrefixFetch). -/
@[reducible] def S3V2F.s3_partPrefix : Prop :=
  (PartPrefix canon)
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3PartStmts:50
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
/-- The word fetched through a mapped alternative. -/
noncomputable def altWord (s : State) (c : Translate.Cfg) (alt : Translate.Alt) (pa : Nat) : BitVec
    32 :=
  readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3PartStmts:77
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
variable (canon : InventoryWitnesses)
/-- **(a3) Fetch.** From the real pre-fetch state, the fetch either returns the word of some mapped
alternative
(and so does the virtual fetch from `s` that `CycleOutcome.instr` records), or takes an exception;
on a
`.fault` translation outcome it never returns a word, and the exception is an instruction abort or a
PC alignment
fault. The entry is measured from the real pre-fetch state `s4` (pre-entry writes: `fetchEntryFp`);
the exception
path ends the cycle (`execHandler` is `pure` on `ExceptionTaken`; then `userEnd`). -/
def PartFetch : Prop :=
  ∀ (inv : InventoryWitnesses) (s : State) (c : Translate.Cfg) (acc : AccessDescriptor), S3HypFullG
      canon inv s c acc →
    ∀ s4 drawn, ReachFetch s s4 drawn →
      ((∃ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true)
          s.regs._PC).alts,
        ∃ pa a g p sF sF0, alt.outcome = .ok pa a g p ∧
          (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s4 = .ok (.__A64, altWord s c
              alt pa) sF ∧
          (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s = .ok (.__A64, altWord s c
              alt pa) sF0) ∨
      (∃ tE t cls,
        (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s4 = .error (.User
            (.Error_ExceptionTaken ())) tE ∧
        ExceptionOutcomeFrom fetchEntryFp cls s4 tE ∧ SyncEnd tE t ∧ EdscrOk t ∧
        (cls = .instrAbort ∨ cls = .alignment ∨
          ((∃ k lvl, ∀ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc
              true)
              s.regs._PC).alts, alt.outcome = .fault k lvl) → False)))) ∧
      ((∃ k lvl, ∀ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true)
          s.regs._PC).alts,
          alt.outcome = .fault k lvl) →
        ∀ r sF, (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s4 ≠ .ok r sF)
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3PartPrefixFetch:29
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
variable (canon : InventoryWitnesses)
/-- OPEN field statement (v10 `s3_partFetch`, IsaWitness.Std.Cycle.Proof.S3PartPrefixFetch). -/
@[reducible] def S3V2F.s3_partFetch : Prop :=
  (PartFetch canon)
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3PartStmts:126
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
variable (canon : InventoryWitnesses)
/-- **(d-see) SEE retry resolution.** (AMENDMENT (signed by Doug 2026-12-10), replacing
`PartNoSee`.)
When the classified form's program raises `Error_See` from `sX` to `s1` (the 3 shadowing families:
PAC hints, `XAFLAG`/`AXFLAG`, `asimdimm`), `__DecodeExecute` retries `ExecuteA64`: `s1` is not
halted,
keeps `CycleExecReady` and `MemPremises`, and decodes to a witnessed form `d` (`encode d.fields =
w`,
`UserReady d.form s1`, covering case `cs`) whose program agrees with `__DecodeA64` at `s1` and
raises
no further `Error_See`. -/
def PartSeeRetry : Prop :=
  ∀ (real : Type) [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses) (s : State) (c :
      Translate.Cfg)
    (acc : AccessDescriptor), S3HypFullG canon inv s c acc →
    ∀ sF sX drawn w (d0 : DecodedForm inv), ReachExec s sF sX drawn w → classify inv w = some d0 →
    ∀ (c0 : Case d0.witness.spec.Fields), c0 ∈ d0.witness.spec.cases → c0.ctx.Holds sX.regs →
    ∀ e s1, (c0.prog real d0.fields).run sX = .error (.User e) s1 → IsSEE e = true →
      ∃ (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
        classifyAbove inv (Register.SEE.get s1.regs) w = some d ∧
        cs ∈ d.witness.spec.cases ∧ cs.ctx.Holds s1.regs ∧
        UserReady d.form s1 ∧ Halted () s1 = .ok false s1 ∧
        CycleExecReady s1 ∧ Mem.Store.MemPremises s1 ∧
        (__DecodeA64 (real := real) (BitVec.toNat s1.regs._PC) w : SailM Unit) s1 =
          (cs.prog real d.fields).run s1 ∧
        (∀ e' t', (cs.prog real d.fields).run s1 = .error (.User e') t' → IsSEE e' = false)
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3PartSeeRetryV2:59
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
variable (canon : InventoryWitnesses)
/-- **(d-see) SEE retry resolution, V2** (decisions 234, 236, 241). As `PartSeeRetry`, with a second
arm for a retry
that finds no decode clause above the raiser (`classifyAbove` is `none` and the retried
`__DecodeA64` is
`__ArmCertEndOfDecode ()` followed by `Error_Undefined`), and a third for the two AUTIA/AUTIB
selector words (the
retried decode is the unallocated hint). -/
def PartSeeRetryV2 : Prop :=
  ∀ (real : Type) [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses) (s : State) (c :
      Translate.Cfg)
    (acc : AccessDescriptor), S3HypFullG canon inv s c acc → WitnessedRetry inv s c acc →
    ∀ sF sX drawn w (d0 : DecodedForm inv), ReachExec s sF sX drawn w → classify inv w = some d0 →
    ∀ (c0 : Case d0.witness.spec.Fields), c0 ∈ d0.witness.spec.cases → c0.ctx.Holds sX.regs →
    ∀ e s1, (c0.prog real d0.fields).run sX = .error (.User e) s1 → IsSEE e = true →
      (∃ (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
        classifyAbove inv (Register.SEE.get s1.regs) w = some d ∧
        cs ∈ d.witness.spec.cases ∧ cs.ctx.Holds s1.regs ∧
        UserReady d.form s1 ∧ Halted () s1 = .ok false s1 ∧
        CycleExecReady s1 ∧ Mem.Store.MemPremises s1 ∧
        (__DecodeA64 (real := real) (BitVec.toNat s1.regs._PC) w : SailM Unit) s1 =
          (cs.prog real d.fields).run s1 ∧
        (∀ e' t', (cs.prog real d.fields).run s1 = .error (.User e') t' → IsSEE e' = false)) ∨
      (classifyAbove inv (Register.SEE.get s1.regs) w = none ∧
        Halted () s1 = .ok false s1 ∧ CycleExecReady s1 ∧ Mem.Store.MemPremises s1 ∧
        (__DecodeA64 (real := real) (BitVec.toNat s1.regs._PC) w : SailM Unit) s1 =
          ((do __ArmCertEndOfDecode (); sailThrow (.Error_Undefined ())) : SailM Unit) s1) ∨
      ((w = 0xD50321BF#32 ∨ w = 0xD50321FF#32) ∧
        classifyAbove inv (Register.SEE.get s1.regs) w = none ∧
        Halted () s1 = .ok false s1 ∧ CycleExecReady s1 ∧ Mem.Store.MemPremises s1 ∧
        (__DecodeA64 (real := real) (BitVec.toNat s1.regs._PC) w : SailM Unit) s1 =
          EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => EndOfInstruction ())
            (BtiStep.bumpsState [4018] { s1 with regs := Register.SEE.set 104 s1.regs }))
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3Parts:51
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
theorem classify_of_word (inv : InventoryWitnesses) (w : BitVec 32) (hcl : classifyForm w ≠ none)
    (hwit : ∀ f, classifyForm w = some f → (inv f).isSome) : ∃ d, classify inv w = some d := by
  obtain ⟨f, hf⟩ := Option.ne_none_iff_exists'.mp hcl
  have hm : matchesForm f w = true := by
    unfold classifyForm at hf
    have h := List.find?_some hf
    simpa using h
  obtain ⟨W, hW⟩ := Option.isSome_iff_exists.mp (hwit f hf)
  have hm' : w &&& f.mask = f.value ∧ ∀ c ∈ f.reserved, w &&& c.1 ≠ c.2 := by
    unfold matchesForm at hm
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne, ne_eq] at hm
    exact ⟨hm.1, hm.2⟩
  unfold classify
  simp only [hf]
  split
  next hinv => rw [hinv] at hW; cases hW
  next => exact ⟨_, dite_eq_left_of_eq_true (eq_true hm')⟩
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3Parts:69
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
theorem execHandler_taken (drawn : __InstrEnc × BitVec 32) (tE : State) :
    execHandler drawn.1 drawn.2 (.Error_ExceptionTaken ()) tE = .ok () tE := by
  unfold execHandler
  simp [IsSEE, IsUNDEFINED, IsUNPREDICTABLE, IsExceptionTaken]
  rfl
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.UserView.Cycle.Internal.CycleUsable:16
namespace IsaWitness.Std.UserView
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
open ArmFull.Register
variable {real : Type} [SailReal real]
/-- The user body: the instruction step with fetch, decode-execute and epilogue named. -/
def userBody : SailM Unit := do
  let drawn ← userPrefix
  sailTryCatch (do
      let pc ← userFetchAddr
      let fetched ← __FetchInstr pc
      userMid fetched.1 fetched.2
      __DecodeExecute fetched.1 fetched.2
      PMUEvent PMU_EVENT_INST_RETIRED)
    (execHandler drawn.1 drawn.2)
  userEnd
end IsaWitness.Std.UserView

-- v10 IsaWitness.Std.Cycle.Proof.S3Parts:75
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
/-- OPEN field statement (v10 `topLevel_eq`, IsaWitness.Std.Cycle.Proof.S3Parts). -/
@[reducible] def S3V2F.topLevel_eq : Prop :=
  ∀ (real : Type) [SailReal real] (s : State) (hoff : Debug.Off s), (__TopLevel (real := real) () :
      SailM Unit) s =
        (do let req ← cycleDraws; interruptCatch req (do
              resetCheck; (userBody (real := real) : SailM Unit))) s
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3Parts:100
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
theorem userBody_err (real : Type) [SailReal real] {s2 s3 tE tH t : State}
    {drawn : __InstrEnc × BitVec 32} {e : exception} (hpre : userPrefix s2 = .ok drawn s3)
    (hbody : (do
        let pc ← userFetchAddr
        let fetched ← (__FetchInstr pc : SailM (__InstrEnc × BitVec 32))
        userMid fetched.1 fetched.2
        (__DecodeExecute (real := real) fetched.1 fetched.2 : SailM Unit)
        (PMUEvent PMU_EVENT_INST_RETIRED : SailM Unit)) s3 = .error (.User e) tE)
    (hh : execHandler drawn.1 drawn.2 e tE = .ok () tH) (hend : userEnd tH = .ok () t) :
    (userBody (real := real) : SailM Unit) s2 = .ok () t := by
  unfold userBody
  simp only [bind, EStateM.bind, hpre, sailTryCatch, PreSail.sailTryCatch, EStateM.tryCatch]
      at hbody ⊢
  rw [hbody]
  have hres : EStateM.Backtrackable.restore tE (EStateM.Backtrackable.save s3) = tE := rfl
  simp only [hres, hh, hend]
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3Parts:117
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
/-- The undefined path: the handler's `ExceptionTaken` leaves the user body, skipping `userEnd`. -/
theorem userBody_err_err (real : Type) [SailReal real] {s2 s3 tE t : State}
    {drawn : __InstrEnc × BitVec 32} {e : exception} (hpre : userPrefix s2 = .ok drawn s3)
    (hbody : (do
        let pc ← userFetchAddr
        let fetched ← (__FetchInstr pc : SailM (__InstrEnc × BitVec 32))
        userMid fetched.1 fetched.2
        (__DecodeExecute (real := real) fetched.1 fetched.2 : SailM Unit)
        (PMUEvent PMU_EVENT_INST_RETIRED : SailM Unit)) s3 = .error (.User e) tE)
    (hh : execHandler drawn.1 drawn.2 e tE = .error (.User (.Error_ExceptionTaken ())) t) :
    (userBody (real := real) : SailM Unit) s2 = .error (.User (.Error_ExceptionTaken ())) t := by
  unfold userBody
  simp only [bind, EStateM.bind, hpre, sailTryCatch, PreSail.sailTryCatch, EStateM.tryCatch]
      at hbody ⊢
  rw [hbody]
  have hres : EStateM.Backtrackable.restore tE (EStateM.Backtrackable.save s3) = tE := rfl
  simp only [hres, hh]
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3Parts:144
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
theorem userBody_ok (real : Type) [SailReal real] {s2 s3 sP t : State}
    {drawn : __InstrEnc × BitVec 32} (hpre : userPrefix s2 = .ok drawn s3)
    (hbody : (do
        let pc ← userFetchAddr
        let fetched ← (__FetchInstr pc : SailM (__InstrEnc × BitVec 32))
        userMid fetched.1 fetched.2
        (__DecodeExecute (real := real) fetched.1 fetched.2 : SailM Unit)
        (PMUEvent PMU_EVENT_INST_RETIRED : SailM Unit)) s3 = .ok () sP)
    (hend : userEnd sP = .ok () t) :
    (userBody (real := real) : SailM Unit) s2 = .ok () t := by
  unfold userBody
  simp only [bind, EStateM.bind, hpre, sailTryCatch, PreSail.sailTryCatch, EStateM.tryCatch]
      at hbody ⊢
  rw [hbody]
  simp only [hend]
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3Parts:174
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
theorem taken_of_kind (e : exception)
    (hk : (IsSEE e || IsUNDEFINED e || IsUNPREDICTABLE e || IsExceptionTaken e) = true)
    (hs : IsSEE e = false) (hu : ¬ (IsUNDEFINED e || IsUNPREDICTABLE e) = true) :
    e = .Error_ExceptionTaken () := by
  cases e <;> simp_all [IsSEE, IsUNDEFINED, IsUNPREDICTABLE, IsExceptionTaken]
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3Retire:282
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.UserView
open IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL IsaWitness.Std.Kit.Closure.WKeep
open IsaWitness.Std.Kit.Core.ObservationFrame IsaWitness.Std.UserView.LocAlg
open IsaWitness.Std.Exception.Drive (Same)
set_option autoImplicit false
/-- OPEN field statement (v10 `retire_of_ready`, IsaWitness.Std.Cycle.Proof.S3Retire). -/
@[reducible] def S3V2F.retire_of_ready : Prop :=
  ∀ (sR : State) (hstep : StepReady sR) (hns : NonSecureCycle sR.regs)
      (hel0 : sR.regs.PSTATE.EL = 0#2)
      (henc : Register.__ThisInstrEnc.get sR.regs = .__A64)
      (hIT : Register.ShouldAdvanceIT.get sR.regs = false), ∃ sP t, (PMUEvent PMU_EVENT_INST_RETIRED
          : SailM Unit) sR = .ok () sP ∧ userEnd sP = .ok () t ∧
        EndOfInstructionPost sR t ∧ t.regs.PSTATE.EL = 0#2 ∧
        (Register._EDSCR.get t.regs).extractLsb' 0 6 ∈ ([1#6, 2#6] : List (BitVec 6))
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3RetryRunV2:25
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000
def RetryHandlerV2 (drawn : __InstrEnc × BitVec 32) (e : exception) (tE t : State) : Prop :=
  execHandler drawn.1 drawn.2 e tE = .error (.User (.Error_ExceptionTaken ())) t ∨
  (e = .Error_ExceptionTaken () ∧ userEnd tE = .ok () t)
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3RetryRunV2:29
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000
/-- OPEN field statement (v10 `retryRun`, IsaWitness.Std.Cycle.Proof.S3RetryRunV2). -/
@[reducible] def S3V2F.retryRun : Prop :=
  ∀ (real : Type) [SailReal real] (drawn : __InstrEnc × BitVec 32)
      {sX u : State} {w : BitVec 32} (ha64 : sX.regs.PSTATE.nRW = 0#1) (h : ExecInvW [.bInt .SEE] sX
          u)
      (tail : RetryTailV2 real w u), ∃ e tE t, (__DecodeA64 (real := real) u.regs._PC.toNat w :
          SailM Unit) u = .error (.User e) tE ∧
        RetryEndV2 w drawn e sX tE t ∧ EdscrOk t ∧ RetryHandlerV2 drawn e tE t
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.UserView.Cycle.Internal.CycleEpilogue:27
namespace IsaWitness.Std.UserView
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Mem IsaWitness.Std.Regime IsaWitness.Std.SimdAccess
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
/-- The debug-routing facts used when the step-advance flag is set. -/
def CycleEndRouting (s : State) : Prop :=
  featureAt s.regs .FEAT_RME = false ∧
  haveEL s.regs EL3 = true ∧
  _get_SCR_EL3_Type_NS (Register.SCR_EL3.get s.regs) = 1#1 ∧
  noAArch32Above s.regs ∧ featureAt s.regs .FEAT_AA64EL0 = true ∧
  (s.regs.PSTATE.EL = EL2 → el2At s.regs = true) ∧
  _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get s.regs) = 0#1
end IsaWitness.Std.UserView

-- v10 IsaWitness.Std.UserView.Cycle.Internal.CycleEpilogue:44
namespace IsaWitness.Std.UserView
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Mem IsaWitness.Std.Regime IsaWitness.Std.SimdAccess
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
/-- The sample and software-step readiness required by the actual epilogue. -/
def CycleEpilogueReady (s : State) : Prop :=
  Register.SPESampleInFlight.get s.regs = false ∧
    (s.regs.ShouldAdvanceSS = true → CycleEndRouting s)
end IsaWitness.Std.UserView

-- v10 IsaWitness.Std.Cycle.Proof.S3UndefinedV2:101
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Mem IsaWitness.Std.Regime
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Exception.Drive
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Kit.Core.ObservationFrame
open ArmFull.Register
open IsaWitness.Std.Kit.Closure.UserOnly
open IsaWitness.Std (State)
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Exception IsaWitness.Std.Exception.Drive
open IsaWitness.Std.UserView.Decode
set_option autoImplicit false
/-- OPEN field statement (v10 `undefined_entryV2`, IsaWitness.Std.Cycle.Proof.S3UndefinedV2). -/
@[reducible] def S3V2F.undefined_entryV2 : Prop :=
  ∀ (s : State) (phase : CycleExecReady s)
      (controls : CycleSynchronousEntryConfig s.regs) (kernel : KernelMaintainedCfg s.regs)
      (enc : __InstrEnc) (w : BitVec 32) (ex : exception)
      (trapped : (IsUNDEFINED ex || IsUNPREDICTABLE ex) = true), ∃ t, execHandler enc w ex s =
          .error (.User (.Error_ExceptionTaken ())) t ∧
        ExceptionOutcomeFrom [] .undefined s t ∧ EdscrOk t ∧ CycleEpilogueReady t
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64:24
namespace IsaWitness.Std.UserView
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Exception IsaWitness.Std.Exception.Drive
theorem thisInstrA64_iff {r : Regs} : ThisInstrA64 r ↔ r.«__ThisInstrEnc» = .__A64 := Iff.rfl
end IsaWitness.Std.UserView

-- v10 IsaWitness.Std.Cycle.Proof.S3SeeRetryV2F:126
namespace IsaWitness.Std.Cycle.Proof.SeeRetryV2F
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000
variable (canon : InventoryWitnesses)
/-- OPEN field statement (v10 `s3_partSeeRetryV2_proved`, IsaWitness.Std.Cycle.Proof.S3SeeRetryV2F).
  -/
@[reducible] def S3V2F.s3_partSeeRetryV2_proved : Prop :=
  (PartSeeRetryV2 canon)
end IsaWitness.Std.Cycle.Proof.SeeRetryV2F

end
