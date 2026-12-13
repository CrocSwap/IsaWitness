/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import IsaWitness.Cycle.Proof.S3V2.Defs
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
public import IsaWitness.Chip.Interface.Discharge
public import IsaWitness.Chip.Interface.GB10
public import IsaWitness.Chip.Interface.GB10Data
public import IsaWitness.Chip.Interface.Profile
public import IsaWitness.Chip.Interface.Readiness
public import IsaWitness.Chip.Interface.Valid
public import IsaWitness.Cycle.Interface.CycleStmt
public import IsaWitness.Cycle.Interface.EntryCtx
public import IsaWitness.Cycle.Interface.L2
public import IsaWitness.Cycle.Interface.L2Sat
public import IsaWitness.Cycle.Interface.Outcome
public import IsaWitness.Cycle.Interface.RefConfigR1
public import IsaWitness.Cycle.Interface.S3.Calls
public import IsaWitness.Cycle.Interface.S3.CensusDefs
public import IsaWitness.Cycle.Interface.S3.Hyp
public import IsaWitness.Cycle.Interface.S3.Scope
public import IsaWitness.Cycle.Interface.S3.V2
public import IsaWitness.Cycle.Interface.S3.V2Census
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
public import
    IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Frames.CacheWalkFaultFlow
public import
    IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Frames.CacheWalkFaultLeaves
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
public import
    IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Frames.CacheWalkFaultLeaves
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
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.ArchFactsProof.Witness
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
public import IsaWitness.ModelIface.Core.Interface.Agreement
public import IsaWitness.ModelIface.Core.Interface.Laws
public import IsaWitness.ModelIface.Core.Interface.MemCallAcc
public import IsaWitness.ModelIface.Core.Interface.Model
public import IsaWitness.ModelIface.Core.Interface.Model.Add2
public import IsaWitness.ModelIface.Core.Interface.Model.Add3
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Arch.Exception.Defs.EntryLiveness
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Arch.Exception.Defs.EntryReportRuns
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Arch.Memory.Defs.MemPlanStmt
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Arch.SysTableCatalog.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Arch.SysTableFpModel.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Arch.SysTableRows.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Forms.Conditional.Common.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubExtend.Extend.Defs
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
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDFPEffects.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDFPImmediate.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDFPPair.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDFPPairEffects.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDFPPairLoad.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDFPPairStore.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDFPRegister.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDSingleStructure.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDStructureAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDStructure.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDStructureLane
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDStructureLoop.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDStructureModel
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDStructurePost.Defs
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
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.Readiness.Pac.Defs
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
public import IsaWitness.ModelIface.Core.Interface.Vocab.Kit.AddSubExtend.Extend.Defs
public import IsaWitness.ModelIface.Core.Interface.Vocab.Kit.LoadStore.Ordered.Defs
public import IsaWitness.ModelIface.Core.Interface.Vocab.Kit.LoadStore.RegOffset.Defs
public import IsaWitness.ModelIface.Core.Interface.Vocab.Kit.LoadStore.SIMDFPEffects.Defs
public import IsaWitness.ModelIface.Core.Interface.Vocab.Kit.LoadStore.SIMDFPReads.Defs
public import IsaWitness.ModelIface.Core.Interface.Vocab.Kit.LoadStore.SIMDStructureAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.Vocab.Kit.LoadStore.SIMDStructureEffects.Defs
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
public import IsaWitness.Cycle.Proof.Census
public import IsaWitness.Cycle.Interface.Kit
public import IsaWitness.Cycle.Proof.S7Sound
public import IsaWitness.Cycle.Proof.S7DecodeAgrees

/-! S3 V2 top (D849): verbatim port of the v10 assembly; generated by factgen.py. -/

@[expose] public noncomputable section
set_option autoImplicit false

open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof

/-- OPEN leaves of the v10 S3 V2 top (D586/D664), the ones not mentioning the inventory: each field
is a
v10 theorem statement, verbatim (its `S3V2F` def). -/
class _root_.IsaWitness.Cycle.Proof.S3V2Top.Leaves : Prop where
  restore_self : _root_.IsaWitness.Std.Exception.S3V2F.restore_self
  restore_append : _root_.IsaWitness.Std.Exception.S3V2F.restore_append
  restore_perm : _root_.IsaWitness.Std.Exception.S3V2F.restore_perm
  prog_runOK_execInv : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.prog_runOK_execInv
  raiseOK2_untaken : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.raiseOK2_untaken
  classifyAbove_sound : _root_.IsaWitness.Std.Cycle.S3V2F.classifyAbove_sound
  dcByVa_sysLeafOK : _root_.IsaWitness.Std.Cycle.Proof.DcVa.S3V2F.dcByVa_sysLeafOK
  exclReadObligationNT : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.exclReadObligationNT
  simdHalvesReadPObligationNT : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.simdHalvesReadPObligationNT
  memSet2DataByteCross_runOK2V :
      _root_.IsaWitness.Std.Cycle.Proof.S3V2F.memSet2DataByteCross_runOK2V
  memSet1_runOK2 : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.memSet1_runOK2
  memSet1Pair_runOK2 : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.memSet1Pair_runOK2
  memSet2_runOK2 : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.memSet2_runOK2
  memSet2Pair_runOK2 : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.memSet2Pair_runOK2
  memSet2SimdHalves_runOK2 : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.memSet2SimdHalves_runOK2
  call_runOK2_of_gaps_writeV2 : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.call_runOK2_of_gaps_writeV2
  prog_runOK_execInvTS_sets : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.prog_runOK_execInvTS_sets
  censusWrites_eq_taken : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.censusWrites_eq_taken
  censusWritesNC_gap : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.censusWritesNC_gap
  el3Traps_of_gapFp : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.el3Traps_of_gapFp
  hintEsbCall_runOK2 : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.hintEsbCall_runOK2
  esbFacts_of_runR : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.esbFacts_of_runR
  callTaken_el0_execW : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.callTaken_el0_execW
  execInvW_featureAt_eq : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.execInvW_featureAt_eq
  mem_execWritesFp_of_mem : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.mem_execWritesFp_of_mem
  see_mem_execWritesFp : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.see_mem_execWritesFp
  monitor_mem_callWrites : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.monitor_mem_callWrites
  profile_mem_callWrites : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.profile_mem_callWrites
  rc_mem_callWrites : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.rc_mem_callWrites
  callT_runOK2_of_gaps : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.callT_runOK2_of_gaps
  timedWait_runOK2_el3 : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.timedWait_runOK2_el3
  waitState_mem_callWrites : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.waitState_mem_callWrites
  s3_decodeExecute_of_classify :
      _root_.IsaWitness.Std.Cycle.Proof.S3V2F.s3_decodeExecute_of_classify
  prog_runOK_execInvTS : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.prog_runOK_execInvTS
  runOK2_weaken_taken : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.runOK2_weaken_taken
  sys_writePState_runOK2 : _root_.IsaWitness.Std.Cycle.Proof.SysGen.S3V2F.sys_writePState_runOK2
  debugCalls_gap : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.debugCalls_gap
  memExclusiveArgs_gap : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.memExclusiveArgs_gap
  memOpenKinds_gap : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.memOpenKinds_gap
  excArgs_gap : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.excArgs_gap
  memGcsGuard_gap : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.memGcsGuard_gap
  readQ_of : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.readQ_of
  readPQ_of : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.readPQ_of
  writePQ_of : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.writePQ_of
  memReadPremise_of_readQ_any : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.memReadPremise_of_readQ_any
  memReadPPremise_of_readPQ_any :
      _root_.IsaWitness.Std.Cycle.Proof.S3V2F.memReadPPremise_of_readPQ_any
  memWritePPremise_of_writePQ_any :
      _root_.IsaWitness.Std.Cycle.Proof.S3V2F.memWritePPremise_of_writePQ_any
  memWrite_runOK2_of_writeV2 : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.memWrite_runOK2_of_writeV2
  userSysOtherCalls_gap : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.userSysOtherCalls_gap
  noDefect_of_callScope : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.noDefect_of_callScope
  writePStateRes_proved : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.writePStateRes_proved
  landScopeQImp_of : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.landScopeQImp_of
  landScopeQ357_of_S : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.landScopeQ357_of_S
  writePO_absurdV2 : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.writePO_absurdV2
  excTakenDone_of_insert_see : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.excTakenDone_of_insert_see
  exceptionOutcomeTaken_mono : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.exceptionOutcomeTaken_mono
  cycleExecReady_iff : _root_.IsaWitness.Std.UserView.S3V2F.cycleExecReady_iff
  earlyEndDone_iff : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.earlyEndDone_iff
  earlyEndDone_of_execW : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.earlyEndDone_of_execW
  classify_of_word : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.classify_of_word
  execHandler_taken : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.execHandler_taken
  topLevel_eq : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.topLevel_eq
  topLevel_of_body : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.topLevel_of_body
  userBody_err : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.userBody_err
  userBody_err_err : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.userBody_err_err
  topLevel_of_body_taken : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.topLevel_of_body_taken
  userBody_ok : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.userBody_ok
  decodeExecute_retry_eq : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.decodeExecute_retry_eq
  taken_of_kind : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.taken_of_kind
  retire_of_ready : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.retire_of_ready
  retryRun : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.retryRun
  undefined_entryV2 : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.undefined_entryV2
  thisInstrA64_iff : _root_.IsaWitness.Std.UserView.S3V2F.thisInstrA64_iff

/-- OPEN leaves of the v10 S3 V2 top (D586/D664) that mention the canonical inventory `canon`. -/
class _root_.IsaWitness.Cycle.Proof.S3V2Top.Facts (canon : InventoryWitnesses) : Prop where
  zva_sysLeafOK : _root_.IsaWitness.Std.Cycle.Proof.DcVa.S3V2F.zva_sysLeafOK canon
  census_enc_v2 : _root_.IsaWitness.Std.Cycle.Proof.S3PartTakenCensusV2.S3V2F.census_enc_v2 canon
  dcLeavesResV2_proved : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.dcLeavesResV2_proved canon
  drawsSafe_s3_free : _root_.IsaWitness.Std.Cycle.Proof.S3PartTakenCensusV2.S3V2F.drawsSafe_s3_free
      canon
  failDsbTransaction_gap : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.failDsbTransaction_gap canon
  esbRunR_callArgs : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.esbRunR_callArgs canon
  gapCtx_of_run : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.gapCtx_of_run canon
  cfgScope_sX : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.cfgScope_sX canon
  cfgScope_of_gap : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.cfgScope_of_gap canon
  reachExec_execInv : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.reachExec_execInv canon
  s3_partReadyExec : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.s3_partReadyExec canon
  memAtomicArgs_of_gapCtx : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.memAtomicArgs_of_gapCtx canon
  otherCalls_gap : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.otherCalls_gap canon
  sysRegDispatchClosedPt357_proved :
      _root_.IsaWitness.Std.Cycle.Proof.S3V2F.sysRegDispatchClosedPt357_proved canon
  sysRegCallsT357_of_closedPt : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.sysRegCallsT357_of_closedPt
      canon
  memPremises_reachExec : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.memPremises_reachExec canon
  seeRetryInv_of_link : _root_.IsaWitness.Std.Cycle.Proof.S3SeeRetryFinal.S3V2F.seeRetryInv_of_link
      canon
  sysCalls_gap : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.sysCalls_gap canon
  sysCallsT_of_writePState : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.sysCallsT_of_writePState canon
  esbCallFacts_reachExec : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.esbCallFacts_reachExec canon
  userSysCallsT_gap : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.userSysCallsT_gap canon
  s3_partInterrupt : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.s3_partInterrupt canon
  s3_partMid : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.s3_partMid canon
  s3_partPrefix : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.s3_partPrefix canon
  s3_partFetch : _root_.IsaWitness.Std.Cycle.Proof.S3V2F.s3_partFetch canon
  s3_partSeeRetryV2_proved :
      _root_.IsaWitness.Std.Cycle.Proof.SeeRetryV2F.S3V2F.s3_partSeeRetryV2_proved canon

end
