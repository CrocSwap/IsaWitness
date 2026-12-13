/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import IsaWitness.Cycle.Proof.S3V2.Class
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

variable [IsaWitness.Cycle.Proof.S3V2Top.Leaves]

-- v10 IsaWitness.Std.Arch.Exception.Internal.RestoreAlg:26
namespace IsaWitness.Std.Exception
open IsaWitness.Std IsaWitness.Std.UserView.LocAlg
set_option autoImplicit false
private theorem restore_self : ∀ (fp : List Loc) (a : ArmFull.Regs), Footprint.restore fp a a = a :=
  IsaWitness.Cycle.Proof.S3V2Top.Leaves.restore_self
end IsaWitness.Std.Exception

-- v10 IsaWitness.Std.Arch.Exception.Internal.RestoreCompose:16
namespace IsaWitness.Std.Exception
open IsaWitness.Std IsaWitness.Std.UserView.LocAlg
set_option autoImplicit false
private theorem restore_append : ∀ (A B : List Loc) (a r : ArmFull.Regs), Footprint.restore (A ++ B)
    a r = Footprint.restore B a (Footprint.restore A a r) :=
  IsaWitness.Cycle.Proof.S3V2Top.Leaves.restore_append
end IsaWitness.Std.Exception

-- v10 IsaWitness.Std.Arch.Exception.Internal.RestoreCompose:20
namespace IsaWitness.Std.Exception
open IsaWitness.Std IsaWitness.Std.UserView.LocAlg
set_option autoImplicit false
private theorem restore_perm : ∀ {A B : List Loc} (hp : A.Perm B) (hA : A.Pairwise Disj) (a r :
    ArmFull.Regs), Footprint.restore A a r = Footprint.restore B a r :=
  IsaWitness.Cycle.Proof.S3V2Top.Leaves.restore_perm
end IsaWitness.Std.Exception

-- v10 IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2:676
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
set_option autoImplicit false
private theorem prog_runOK_execInv : ∀ {E : State → Prop} {ws : List Loc} {cs : List CallKind} {rks
    : List RaiseKind}
    {Q : ∀ {α : Type}, State → Call α → Prop} (sX : State) (W : Footprint)
    (hWd : W.Pairwise Exception.Disj) (hwW : ∀ l ∈ ws, l ∈ W) (hws : ∀ l ∈ ws, l ∈ s3DataLocs)
    (hCall : ∀ {α : Type} (c : Call α) s, c.kind ∈ cs → ExecInvW W sX s → Q s c →
      RunOK2 (ExecInvW W sX) (ExecW sX) E ((c.run : SailM α) s))
    (hRaise : ∀ (e : exception) s, RaiseKind.of e ∈ rks → ExecInvW W sX s →
      RunOK2 (ExecInvW W sX) (ExecW sX) E (.error (.User e) s : EStateM.Result _ State Unit))
    (p : Prog) (hQ : p.ViewQuiet Exception.Iesb.entryReadLocs) (hW : p.Writes ws) (hC : p.Calls cs)
    (hR : p.Raises rks) (hCh : p.DrawsSafe) (hA : p.CallArgs Q (fun _ => True)), ∀ s, ExecInvW W sX
        s → RunOK (ExecW sX) E (p.run s) :=
  IsaWitness.Cycle.Proof.S3V2Top.Leaves.prog_runOK_execInv
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2:695
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
set_option autoImplicit false
private theorem raiseOK2_untaken : ∀ {Is Iw E : State → Prop} (hSW : ∀ s, Is s → Iw s) (e :
    exception) (s : State)
    (hk : RaiseKind.of e ∈ [RaiseKind.undefined, .see, .unpredictable]) (hs : Is s), RunOK2 Is Iw E
        (.error (.User e) s : EStateM.Result _ State Unit) :=
  IsaWitness.Cycle.Proof.S3V2Top.Leaves.raiseOK2_untaken
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Outcome:96
namespace IsaWitness.Std.Cycle
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
set_option autoImplicit false
private theorem classifyAbove_sound : ∀ (inv : InventoryWitnesses) (see : Int) (w : BitVec 32)
    (d : DecodedForm inv) (h : classifyAbove inv see w = some d), d.witness.spec.encode d.fields = w
        :=
  IsaWitness.Cycle.Proof.S3V2Top.Leaves.classifyAbove_sound
end IsaWitness.Std.Cycle

-- v10 IsaWitness.Std.Cycle.Proof.DcVa.Leaves:37
namespace IsaWitness.Std.Cycle.Proof.DcVa
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false
private theorem dcByVa_sysLeafOK : ∀ {W : Footprint} {sX : State} (hFp : WriteFpOK W) (ha64 :
    sX.regs.PSTATE.nRW = 0#1)
    (hDc : DcTranslateContract W sX), ∀ leaf ∈ dcByVaLeaves, SysLeafOK W sX leaf :=
  IsaWitness.Cycle.Proof.S3V2Top.Leaves.dcByVa_sysLeafOK
end IsaWitness.Std.Cycle.Proof.DcVa

-- v10 IsaWitness.Std.Cycle.Proof.DcVa.ZvaLeaf:72
namespace IsaWitness.Std.Cycle.Proof.DcVa
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
variable {canon : InventoryWitnesses} [IsaWitness.Cycle.Proof.S3V2Top.Facts canon]
private theorem zva_sysLeafOK : ∀ {W : Footprint} {sX : State} (hC : (GapCtx canon) W sX) (hFp :
    WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (hT : DcZeroTranslateContract W sX) (hS : ZvaStoreFrame W sX), SysLeafOK W sX
        DC_ZVA_SysOpsWrite_4df78ae16ed9b1bc :=
  IsaWitness.Cycle.Proof.S3V2Top.Facts.zva_sysLeafOK (canon := canon)
end IsaWitness.Std.Cycle.Proof.DcVa

-- v10 IsaWitness.Std.Cycle.Proof.S3ReadTagFree:633
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem.Store IsaWitness.Std.Regime IsaWitness.Std.Translate
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)
open IsaWitness.Std.Mem IsaWitness.Std.Regime
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Exception IsaWitness.Std.Exception.Drive
open IsaWitness.Std.UserView.Decode
set_option autoImplicit false
private theorem exclReadObligationNT : ExclReadObligationNT :=
  IsaWitness.Cycle.Proof.S3V2Top.Leaves.exclReadObligationNT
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
private theorem simdHalvesReadPObligationNT : SimdHalvesReadPObligationNT :=
  IsaWitness.Cycle.Proof.S3V2Top.Leaves.simdHalvesReadPObligationNT
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3StoreByteCrossValue:146
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem.Store IsaWitness.Std.Regime IsaWitness.Std.Translate
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)
set_option autoImplicit false
private theorem memSet2DataByteCross_runOK2V : ∀ {W : Footprint} (hW : WriteFpOK W) {sX u : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hB : DataMemoryBacked sX) (h : ExecInvW W sX u) {va : BitVec
        64} {n : Nat}
    {acc : AccessDescriptor} {c : Translate.Cfg} (scope : Translate.InScope u va acc c)
    (scopes : ∀ i < n, Translate.InScope u (va + BitVec.ofNat 64 i) acc c)
    (store : Mem.Store.StoreAcc acc) (memory : Mem.Store.MemPremises u)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (value : BitVec (n * 8)) (width : n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (pair : Bool)
    (misaligned : IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int))
        = false)
    (crosses : ¬ Mem.Store.inQuantity16 va n) (little : Translate.runVal (BigEndian acc.acctype) u =
        some false)
    (ram : ∀ i < n, ∀ aligned (t : State), t.regs = u.regs → Translate.Proof.CrossingReadMemory u c
        acc va n t.mem →
      Translate.Proof.StoreWalked c acc va n u.mem t.mem →
      ∀ alt ∈ (Translate.translate c (Translate.memOf t) (Translate.accessOf acc aligned) (va +
          BitVec.ofNat 64 i)).alts,
        ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
          Translate.isMMIO pa = false ∧ pa + 1 ≤ 2 ^ 56 ∧
          ∀ j < n, ∀ a ∈ (Translate.translate c (Translate.memOf u) (Translate.accessOf acc true)
            (va + BitVec.ofNat 64 j)).reads, ∀ k < 8, pa ≠ a + k), RunOK2 (ExecInvW W sX) (ExecW sX)
                (ReadAbortDone W sX) (Mem_set__2 va n acc pair false value u) :=
  IsaWitness.Cycle.Proof.S3V2Top.Leaves.memSet2DataByteCross_runOK2V
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3StoreCall:246
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Mem IsaWitness.Std.Regime
open IsaWitness.Std.UserView IsaWitness.Std.Exception
set_option autoImplicit false
private theorem memSet1_runOK2 : ∀ {W : Footprint} (hW : WriteFpOK W) {sX u : State} (ha64 :
    sX.regs.PSTATE.nRW = 0#1)
    (hB : DataMemoryBacked sX) (h : ExecInvW W sX u) {va : BitVec 64} {n : Nat} {acc :
        AccessDescriptor}
    {c : Translate.Cfg} (scope : Translate.InScope u va acc c) (store : Mem.Store.StoreAcc acc)
    (memory : Mem.Store.MemPremises u)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (quantity : Mem.Store.inQuantity16 va n)
    (little : Translate.runVal (BigEndian acc.acctype) u = some false) (v : BitVec (n * 8))
    (ram : ∀ alt ∈ (Translate.translate c (Translate.memOf u) (Translate.accessOf acc (IsAligned__1
        va n)) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, Translate.isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56)
    (htags : ∀ t, Mem_set__1 va n acc false v u = .ok () t → t.tags = u.tags), RunOK2 (ExecInvW W
        sX) (ExecW sX) (ReadAbortDone W sX) (Mem_set__1 va n acc false v u) :=
  IsaWitness.Cycle.Proof.S3V2Top.Leaves.memSet1_runOK2
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3StoreCall:262
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Mem IsaWitness.Std.Regime
open IsaWitness.Std.UserView IsaWitness.Std.Exception
set_option autoImplicit false
private theorem memSet1Pair_runOK2 : ∀ {W : Footprint} (hW : WriteFpOK W) {sX u : State} (ha64 :
    sX.regs.PSTATE.nRW = 0#1)
    (hB : DataMemoryBacked sX) (h : ExecInvW W sX u) {va : BitVec 64} {n : Nat} {acc :
        AccessDescriptor}
    {c : Translate.Cfg} (scope : Translate.InScope u va acc c) (store : Mem.Store.StoreAcc acc)
    (gpr : acc.acctype = .AccessType_GPR) (memory : Mem.Store.MemPremises u) (width : n = 8 ∨ n =
        16)
    (quantity : Mem.Store.inQuantity16 va n) (little : Translate.runVal (BigEndian acc.acctype) u =
        some false)
    (v : BitVec (n * 8))
    (ram : ∀ alt ∈ (Translate.translate c (Translate.memOf u)
      (Translate.accessOf acc (Mem.Store.isAligned va (n / 2))) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, Translate.isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56)
    (htags : ∀ t, Mem_set__1 va n acc true v u = .ok () t → t.tags = u.tags), RunOK2 (ExecInvW W sX)
        (ExecW sX) (ReadAbortDone W sX) (Mem_set__1 va n acc true v u) :=
  IsaWitness.Cycle.Proof.S3V2Top.Leaves.memSet1Pair_runOK2
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3StoreCall:108
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Mem IsaWitness.Std.Regime
open IsaWitness.Std.UserView IsaWitness.Std.Exception
set_option autoImplicit false
private theorem memSet2_runOK2 : ∀ {W : Footprint} (hW : WriteFpOK W) {sX u : State} (ha64 :
    sX.regs.PSTATE.nRW = 0#1)
    (hB : DataMemoryBacked sX) (h : ExecInvW W sX u) {va : BitVec 64} {n : Nat} {acc :
        AccessDescriptor}
    {c : Translate.Cfg} (scope : Translate.InScope u va acc c) (store : Mem.Store.StoreAcc acc)
    (memory : Mem.Store.MemPremises u)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (quantity : Mem.Store.inQuantity16 va n)
    (little : Translate.runVal (BigEndian acc.acctype) u = some false) (v : BitVec (n * 8))
    (ram : ∀ alt ∈ (Translate.translate c (Translate.memOf u) (Translate.accessOf acc (IsAligned__1
        va n)) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, Translate.isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56)
    (htags : ∀ t, Mem_set__2 va n acc false false v u = .ok () t → t.tags = u.tags), RunOK2
        (ExecInvW W sX) (ExecW sX) (ReadAbortDone W sX) (Mem_set__2 va n acc false false v u) :=
  IsaWitness.Cycle.Proof.S3V2Top.Leaves.memSet2_runOK2
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3StoreCall:180
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Mem IsaWitness.Std.Regime
open IsaWitness.Std.UserView IsaWitness.Std.Exception
set_option autoImplicit false
private theorem memSet2Pair_runOK2 : ∀ {W : Footprint} (hW : WriteFpOK W) {sX u : State} (ha64 :
    sX.regs.PSTATE.nRW = 0#1)
    (hB : DataMemoryBacked sX) (h : ExecInvW W sX u) {va : BitVec 64} {n : Nat} {acc :
        AccessDescriptor}
    {c : Translate.Cfg} (scope : Translate.InScope u va acc c) (store : Mem.Store.StoreAcc acc)
    (gpr : acc.acctype = .AccessType_GPR) (memory : Mem.Store.MemPremises u) (width : n = 8 ∨ n =
        16)
    (quantity : Mem.Store.inQuantity16 va n) (little : Translate.runVal (BigEndian acc.acctype) u =
        some false)
    (v : BitVec (n * 8))
    (ram : ∀ alt ∈ (Translate.translate c (Translate.memOf u)
      (Translate.accessOf acc (Mem.Store.isAligned va (n / 2))) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, Translate.isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56)
    (htags : ∀ t, Mem_set__2 va n acc true false v u = .ok () t → t.tags = u.tags), RunOK2 (ExecInvW
        W sX) (ExecW sX) (ReadAbortDone W sX) (Mem_set__2 va n acc true false v u) :=
  IsaWitness.Cycle.Proof.S3V2Top.Leaves.memSet2Pair_runOK2
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3StoreSimd:219
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Mem.Store IsaWitness.Std.Regime
set_option autoImplicit false
private theorem memSet2SimdHalves_runOK2 : ∀ {W : Footprint} (hW : WriteFpOK W) {sX u : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hB : DataMemoryBacked sX) (h : ExecInvW W sX u) {va : BitVec
        64}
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
            (∀ i < 8, Translate.isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56), RunOK2 (ExecInvW W sX)
                (ExecW sX) (ReadAbortDone W sX) (Mem_set__2 va 16 acc pair false value u) :=
  IsaWitness.Cycle.Proof.S3V2Top.Leaves.memSet2SimdHalves_runOK2
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3CallWriteV2:19
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem.Store.Atomic IsaWitness.Std.Mem.ExclusiveMonitor IsaWitness.Std.Forms.Branch
set_option autoImplicit false
private theorem call_runOK2_of_gaps_writeV2 : ∀ {Q : ∀ {α : Type}, IsaWitness.Std.State → Call α →
    Prop}
    {W : Footprint} (hW : WriteFpOK W) (hWd : W.Pairwise Exception.Disj)
    {sX u : IsaWitness.Std.State} (ha64 : sX.regs.PSTATE.nRW = 0#1) (hB : DataMemoryBacked sX)
    {calls : List CallKind} {α : Type} (c : Call α) (hk : c.kind ∈ calls) (hI : ExecInvW W sX u) (hQ
        : Q u c)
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
      (∀ va n acc pair v, Q u (.mem (.writeP va n acc pair v)) → MemWritePPremise u va n acc pair v)
          ∧
      (∀ va n acc pair hi v, Q u (.mem (.writePO va n acc pair hi v)) → MemWritePOPremise u va n acc
          pair hi v))
    (memAtomicArgs : ∀ {k : Nat} (va : BitVec 64) (cmp op : BitVec k) (acc : AccessDescriptor),
      Q u (.mem (.atomic va cmp op acc)) → MemAtomicPremise u va cmp op acc)
    (memExclusiveArgs : ∀ (va : BitVec 64) (size : Int),
      (CallKind.setExclusive ∈ calls → Q u (.mem (.setExclusive va size)) → MemSetExclusivePremise W
          u va size) ∧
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
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.mem (.store64B va v acc)).run u))
            ∧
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
            (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((c.run : SailM α) u) :=
  IsaWitness.Cycle.Proof.S3V2Top.Leaves.call_runOK2_of_gaps_writeV2
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3CensusEncFinalV2:25
namespace IsaWitness.Std.Cycle.Proof.S3PartTakenCensusV2
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false
variable {canon : InventoryWitnesses} [IsaWitness.Cycle.Proof.S3V2Top.Facts canon]
private theorem census_enc_v2 : ∀ (inv : InventoryWitnesses) (s : IsaWitness.Std.State) (c :
    Translate.Cfg) (acc : AccessDescriptor),
      S3HypFullG canon inv s c acc → PartTakenInventoryCensus2
        (fun {α : Type} (u : State) (c : Call α) =>
          (NoDefectQ u c → WithWriteV2 @PartTakenQ Mem.security0 Mem.tmeFlag u c) ∧ EncQ u c) inv :=
  IsaWitness.Cycle.Proof.S3V2Top.Facts.census_enc_v2 (canon := canon)
end IsaWitness.Std.Cycle.Proof.S3PartTakenCensusV2

-- v10 IsaWitness.Std.Cycle.Proof.S3CensusFp:278
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
set_option autoImplicit false
private theorem prog_runOK_execInvTS_sets : ∀ {E : State → Prop} {cs : List CallKind} {rks : List
    RaiseKind}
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
    (hC : p.Calls cs) (hR : p.Raises rks) (hCh : p.DrawsSafe) (hA : p.CallArgs Q (fun _ => True)), ∀
        s, ExecInvW W sX s → RunOK (ExecW sX) E (p.run s) :=
  IsaWitness.Cycle.Proof.S3V2Top.Leaves.prog_runOK_execInvTS_sets
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3CensusFp:433
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
set_option autoImplicit false
private theorem censusWrites_eq_taken : ∀ {f : Form} (w : FormWitness f), censusWrites w =
    Cycle.takenWrites w.effects.writes :=
  IsaWitness.Cycle.Proof.S3V2Top.Leaves.censusWrites_eq_taken
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3CensusFp:438
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
set_option autoImplicit false
private theorem censusWritesNC_gap : ∀ {f : Form} {w : FormWitness f} {l : Loc} (h : l ∈
    censusWritesNC w), l ∈ Cycle.takenLocs :=
  IsaWitness.Cycle.Proof.S3V2Top.Leaves.censusWritesNC_gap
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3DcClosed:12
namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate.Proof
variable {canon : InventoryWitnesses} [IsaWitness.Cycle.Proof.S3V2Top.Facts canon]
private theorem dcLeavesResV2_proved : (DcLeavesResV2 canon) :=
  IsaWitness.Cycle.Proof.S3V2Top.Facts.dcLeavesResV2_proved (canon := canon)
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3DrawsInventoryFree:832
namespace IsaWitness.Std.Cycle.Proof.S3PartTakenCensusV2
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
variable {canon : InventoryWitnesses} [IsaWitness.Cycle.Proof.S3V2Top.Facts canon]
private theorem drawsSafe_s3_free : ∀ (inv : InventoryWitnesses) (s : IsaWitness.Std.State) (c :
    Translate.Cfg)
    (acc : AccessDescriptor), S3HypFullG canon inv s c acc → ∀ (f : Form) (w : FormWitness f), inv f
        = some w →
      ∀ (real : Type) [SailReal real] [SailReal.Laws real] (cs : Case w.spec.Fields), cs ∈
          w.spec.cases →
        ∀ fields, (cs.prog real fields).DrawsSafe :=
  IsaWitness.Cycle.Proof.S3V2Top.Facts.drawsSafe_s3_free (canon := canon)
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
private theorem el3Traps_of_gapFp : ∀ {W : Footprint} {sX u : State} (e : Exc)
    (hF : ∃ (ws : List Loc) (cs : List CallKind), W = execWritesFp (ws ++ callWrites cs) ∧ ∀ l ∈ ws,
        l ∈ Cycle.takenLocs)
    (hW : WriteFpOK W) (_hD : W.Pairwise Exception.Disj) (ha64 : sX.regs.PSTATE.nRW = 0#1) (hI :
        ExecInvW W sX u)
    (h : EL3TrapCallR u e), RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) ((Call.exc e).run
        u) :=
  IsaWitness.Cycle.Proof.S3V2Top.Leaves.el3Traps_of_gapFp
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3EsbMain:236
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle
open IsaWitness.Std.Translate.Proof (Frame)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
private theorem hintEsbCall_runOK2 : ∀ {W : Footprint} {sX : IsaWitness.Std.State} {u :
    IsaWitness.Std.State} (hI : ExecInvW W sX u)
    (hCfg : CycleInterruptEntryConfig u.regs) (hA : (Register.PSTATE.get u.regs).A = 0#1)
    (hV : (SimdAccess.el2At u.regs && _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get u.regs) == 0#1 &&
      _get_HCR_EL2_Type_AMO (Register.HCR_EL2.get u.regs) == 1#1 &&
      _get_HCR_EL2_Type_VSE (Register.HCR_EL2.get u.regs) == 1#1) = false)
    (hInt : _get_EDSCR_Type_INTdis (Register._EDSCR.get u.regs) = 0#2), RunOK2 (ExecW sX) (ExecW sX)
        (CallTaken W sX) ((Call.userSys (.hint .SystemHintOp_ESB)).run u) :=
  IsaWitness.Cycle.Proof.S3V2Top.Leaves.hintEsbCall_runOK2
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3FailDsbGap:82
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Forms IsaWitness.Std.UserView
set_option autoImplicit false
variable {canon : InventoryWitnesses} [IsaWitness.Cycle.Proof.S3V2Top.Facts canon]
private theorem failDsbTransaction_gap : ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (hC :
    (GapCtx canon) W sX)
    (hI : ExecInvW W sX u) (hQ : PartTakenQ u Call.failDsbTransaction), RunOK2 (ExecInvW W sX)
        (ExecW sX) (CallTaken W sX) (Call.failDsbTransaction.run u) :=
  IsaWitness.Cycle.Proof.S3V2Top.Facts.failDsbTransaction_gap (canon := canon)
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3EsbScope:92
namespace IsaWitness.Std.Cycle.Proof
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
variable {canon : InventoryWitnesses} [IsaWitness.Cycle.Proof.S3V2Top.Facts canon]
private theorem esbRunR_callArgs : ∀ {real : Type} [SailReal real] {inv : InventoryWitnesses} {s :
    State} {c : Translate.Cfg}
    {acc : AccessDescriptor} (H : S3HypFullG canon inv s c acc) {sF sX sExec : State} {drawn :
        __InstrEnc × BitVec 32}
    {w : BitVec 32} {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}
    (hReach : ReachExec s sF sX drawn w) (hE : ExecForm real inv w sX sExec d cs), (cs.prog real
        d.fields).CallArgs
      (EsbRunR (execWritesFp (censusWritesNC d.witness ++ callWrites d.witness.effects.calls)) sX)
          (fun _ => True) :=
  IsaWitness.Cycle.Proof.S3V2Top.Facts.esbRunR_callArgs (canon := canon)
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3EsbScope:106
namespace IsaWitness.Std.Cycle.Proof
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
private theorem esbFacts_of_runR : ∀ {W : Footprint} {sX u : State} {op : UserSysOp} (hI : ExecInvW
    W sX u)
    (h : EsbRunR W sX u (Call.userSys op)), op = .hint .SystemHintOp_ESB → EsbCallFacts u.regs :=
  IsaWitness.Cycle.Proof.S3V2Top.Leaves.esbFacts_of_runR
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3FormRunScopedCfg:112
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem.Store.Atomic IsaWitness.Std.Mem.ExclusiveMonitor IsaWitness.Std.Forms.Branch
set_option autoImplicit false
private theorem callTaken_el0_execW : ∀ {W : Footprint} {sX t : IsaWitness.Std.State} (h : CallTaken
    W sX t)
    (hel : t.regs.PSTATE.EL = 0#2), ExecW sX t :=
  IsaWitness.Cycle.Proof.S3V2Top.Leaves.callTaken_el0_execW
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3GapCtx:36
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
variable {canon : InventoryWitnesses} [IsaWitness.Cycle.Proof.S3V2Top.Facts canon]
private theorem gapCtx_of_run : ∀ {inv : InventoryWitnesses} {s : IsaWitness.Std.State} {c :
    Translate.Cfg}
    {acc0 : AccessDescriptor} {sF sX : IsaWitness.Std.State} {drawn : __InstrEnc × BitVec 32} {w :
        BitVec 32}
    (H : S3HypFullG canon inv s c acc0) (hReach : ReachExec s sF sX drawn w) (ws : List Loc) (cs :
        List CallKind)
    (hWs : ∀ l ∈ ws, l ∈ takenLocs), (GapCtx canon) (execWritesFp (ws ++ callWrites cs)) sX :=
  IsaWitness.Cycle.Proof.S3V2Top.Facts.gapCtx_of_run (canon := canon)
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3MemStateFacts:96
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle
set_option autoImplicit false
private theorem execInvW_featureAt_eq : ∀ {W : Footprint} {sX u : IsaWitness.Std.State}
    (hI : ExecInvW W sX u) (f : Feature), featureAt u.regs f = featureAt sX.regs f :=
  IsaWitness.Cycle.Proof.S3V2Top.Leaves.execInvW_featureAt_eq
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3PartTaken:107
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem.Store.Atomic IsaWitness.Std.Mem.ExclusiveMonitor IsaWitness.Std.Forms.Branch
set_option autoImplicit false
private theorem mem_execWritesFp_of_mem : ∀ {ws : List Loc} {l : Loc} (h : l ∈ ws), l ∈ execWritesFp
    ws :=
  IsaWitness.Cycle.Proof.S3V2Top.Leaves.mem_execWritesFp_of_mem
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3PartTaken:110
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem.Store.Atomic IsaWitness.Std.Mem.ExclusiveMonitor IsaWitness.Std.Forms.Branch
set_option autoImplicit false
private theorem see_mem_execWritesFp : ∀ (ws : List Loc), Loc.bInt .SEE ∈ execWritesFp ws :=
  IsaWitness.Cycle.Proof.S3V2Top.Leaves.see_mem_execWritesFp
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3PartTaken:603
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem.Store.Atomic IsaWitness.Std.Mem.ExclusiveMonitor IsaWitness.Std.Forms.Branch
set_option autoImplicit false
private theorem monitor_mem_callWrites : ∀ {cs : List CallKind} (h : CallKind.setExclusive ∈ cs),
    Loc.bBool .__ExclusiveMonitorSet ∈ callWrites cs :=
  IsaWitness.Cycle.Proof.S3V2Top.Leaves.monitor_mem_callWrites
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3PartTaken:611
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem.Store.Atomic IsaWitness.Std.Mem.ExclusiveMonitor IsaWitness.Std.Forms.Branch
set_option autoImplicit false
private theorem profile_mem_callWrites : ∀ {cs : List CallKind} (h : CallKind.profile ∈ cs) {l :
    Loc} (hl : l ∈ CycleAmbient.tail), l ∈ callWrites cs :=
  IsaWitness.Cycle.Proof.S3V2Top.Leaves.profile_mem_callWrites
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3PartTaken:618
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem.Store.Atomic IsaWitness.Std.Mem.ExclusiveMonitor IsaWitness.Std.Forms.Branch
set_option autoImplicit false
private theorem rc_mem_callWrites : ∀ {cs : List CallKind} (h : CallKind.pac ∈ cs), Loc.field .RC ∈
    callWrites cs :=
  IsaWitness.Cycle.Proof.S3V2Top.Leaves.rc_mem_callWrites
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3PartTaken:802
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem.Store.Atomic IsaWitness.Std.Mem.ExclusiveMonitor IsaWitness.Std.Forms.Branch
set_option autoImplicit false
private theorem callT_runOK2_of_gaps : ∀ {Q : ∀ {α : Type}, IsaWitness.Std.State → Call α → Prop}
    {W : Footprint} {sX u : IsaWitness.Std.State} {α : Type} (c : Call α) (hQ : Q u c) (hT :
        PartTakenTerm c)
    (sysCallsT : ∀ (field : PSTATEField) (operand : BitVec 4), Q u (.sys (.writePState field
        operand)) →
      RunOK2 (ExecW sX) (ExecW sX) (CallTaken W sX) ((Call.sys (.writePState field operand)).run u))
    (sysRegCallsT : ∀ (op : SysOp), PartTakenTerm (Call.sys op) → (∀ f o, op ≠ .writePState f o) →
      Q u (.sys op) → RunOK2 (ExecW sX) (ExecW sX) (CallTaken W sX) ((Call.sys op).run u))
    (userSysCallsT : ∀ (op : UserSysOp), PartTakenTerm (Call.userSys op) → Q u (.userSys op) →
      RunOK2 (ExecW sX) (ExecW sX) (CallTaken W sX) ((Call.userSys op).run u)), RunOK2 (ExecW sX)
          (ExecW sX) (CallTaken W sX) ((c.run : SailM α) u) :=
  IsaWitness.Cycle.Proof.S3V2Top.Leaves.callT_runOK2_of_gaps
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3PartTakenCensus:109
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem.Store.Atomic IsaWitness.Std.Mem.ExclusiveMonitor IsaWitness.Std.Forms.Branch
set_option autoImplicit false
private theorem timedWait_runOK2_el3 : ∀ {W : Footprint} (hW : WriteFpOK W) (hWd : W.Pairwise
    Exception.Disj)
    (hWait : ∀ l ∈ waitStateLocs, l ∈ W) {sX u : IsaWitness.Std.State} (ha64 : sX.regs.PSTATE.nRW =
        0#1)
    (hI : ExecInvW W sX u) (hT : EL3TrapsAt W sX) (tw : TimedWait), RunOK2 (ExecInvW W sX) (ExecW
        sX) (CallTaken W sX) ((Call.userSys (.timedWait tw)).run u) :=
  IsaWitness.Cycle.Proof.S3V2Top.Leaves.timedWait_runOK2_el3
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3PartTakenScoped:136
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem.Store.Atomic IsaWitness.Std.Mem.ExclusiveMonitor IsaWitness.Std.Forms.Branch
set_option autoImplicit false
private theorem waitState_mem_callWrites : ∀ {cs : List CallKind} (h : CallKind.timedWait ∈ cs) {l :
    Loc} (hl : l ∈ waitStateLocs), l ∈ callWrites cs :=
  IsaWitness.Cycle.Proof.S3V2Top.Leaves.waitState_mem_callWrites
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3PartTakenScopedCfg:123
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem.Store.Atomic IsaWitness.Std.Mem.ExclusiveMonitor IsaWitness.Std.Forms.Branch
set_option autoImplicit false
variable {canon : InventoryWitnesses} [IsaWitness.Cycle.Proof.S3V2Top.Facts canon]
private theorem cfgScope_sX : ∀ {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg} {acc :
    AccessDescriptor}
    (H : S3HypG canon inv s c acc) {sF sX : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (hReach : ReachExec s sF sX drawn w) (hFeat : ∀ f, featureAt sX.regs f = featureAt s.regs f)
    (h : CfgScope s), CfgScope sX :=
  IsaWitness.Cycle.Proof.S3V2Top.Facts.cfgScope_sX (canon := canon)
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3PartTakenScopedCfg:137
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem.Store.Atomic IsaWitness.Std.Mem.ExclusiveMonitor IsaWitness.Std.Forms.Branch
set_option autoImplicit false
variable {canon : InventoryWitnesses} [IsaWitness.Cycle.Proof.S3V2Top.Facts canon]
private theorem cfgScope_of_gap : ∀ {W : Footprint} {sX u : State} (hC : (GapCtx canon) W sX) (hI :
    ExecInvW W sX u) (h : CfgScope sX), CfgScope u :=
  IsaWitness.Cycle.Proof.S3V2Top.Facts.cfgScope_of_gap (canon := canon)
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3ReachExecInv:461
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Kit.Core.ObservationFrame
set_option autoImplicit false
variable {canon : InventoryWitnesses} [IsaWitness.Cycle.Proof.S3V2Top.Facts canon]
private theorem reachExec_execInv : ∀ {inv : InventoryWitnesses} {s : IsaWitness.Std.State} {c :
    Translate.Cfg}
    {acc : AccessDescriptor} (H : S3HypFullG canon inv s c acc)
    {sF sX : IsaWitness.Std.State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (hReach : ReachExec s sF sX drawn w), ExecInv sX sX ∧ DataMemoryBacked sX ∧ sX.regs.PSTATE.nRW =
        0#1 ∧ sX.regs.FeatureImpl = s.regs.FeatureImpl :=
  IsaWitness.Cycle.Proof.S3V2Top.Facts.reachExec_execInv (canon := canon)
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3Slice:67
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Forms.AddSubImm
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
private theorem s3_decodeExecute_of_classify : ∀ (real : Type) [SailReal real] [SailReal.Laws real]
    (inv : InventoryWitnesses) (w : BitVec 32) (d : DecodedForm inv)
    (hclass : classify inv w = some d) (s : State)
    (hready : UserReady d.form s) (hnoHalt : Halted () s = .ok false s), ∃ c ∈ d.witness.spec.cases,
        c.ctx.Holds s.regs ∧
      ((∀ e t, (c.prog real d.fields).run s = .error (.User e) t → IsSEE e = false) →
        (__DecodeExecute (real := real) .__A64 w : SailM Unit) s = (c.prog real d.fields).run s) :=
  IsaWitness.Cycle.Proof.S3V2Top.Leaves.s3_decodeExecute_of_classify
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3ReadyExec:323
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Kit.Closure.WKeep (W)
set_option autoImplicit false
variable {canon : InventoryWitnesses} [IsaWitness.Cycle.Proof.S3V2Top.Facts canon]
private theorem s3_partReadyExec : (PartReadyExec canon) :=
  IsaWitness.Cycle.Proof.S3V2Top.Facts.s3_partReadyExec (canon := canon)
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3TerminalCallStrict:218
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
set_option autoImplicit false
private theorem prog_runOK_execInvTS : ∀ {E : State → Prop} {ws : List Loc} {cs : List CallKind}
    {rks : List RaiseKind}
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
    (hR : p.Raises rks) (hCh : p.DrawsSafe) (hA : p.CallArgs Q (fun _ => True)), ∀ s, ExecInvW W sX
        s → RunOK (ExecW sX) E (p.run s) :=
  IsaWitness.Cycle.Proof.S3V2Top.Leaves.prog_runOK_execInvTS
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
private theorem runOK2_weaken_taken : ∀ {α : Type} {Is Iw : IsaWitness.Std.State → Prop}
    {E1 E2 : IsaWitness.Std.State → Prop} {r : EStateM.Result (Sail.Error exception)
        IsaWitness.Std.State α}
    (hE : ∀ t, E1 t → E2 t) (h : RunOK2 Is Iw E1 r), RunOK2 Is Iw E2 r :=
  IsaWitness.Cycle.Proof.S3V2Top.Leaves.runOK2_weaken_taken
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenArmPS:42
namespace IsaWitness.Std.Cycle.Proof.SysGen
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
set_option autoImplicit false
private theorem sys_writePState_runOK2 : ∀ {W : Footprint} {sX u : State} (field : PSTATEField)
    (operand : BitVec 4)
    (hI : ExecInvW W sX u)
    (hQ : field ∈ [.PSTATEField_SSBS, .PSTATEField_DIT, .PSTATEField_TCO, .PSTATEField_DAIFSet,
      .PSTATEField_DAIFClr] ∨ featureAt u.regs .FEAT_SME = true), RunOK2 (ExecW sX) (ExecW sX)
          (ExcTakenDone W sX) ((Call.sys (.writePState field operand)).run u) :=
  IsaWitness.Cycle.Proof.S3V2Top.Leaves.sys_writePState_runOK2
end IsaWitness.Std.Cycle.Proof.SysGen

-- v10 IsaWitness.Std.Cycle.Proof.S3FormRunScopedCfg:119
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem.Store.Atomic IsaWitness.Std.Mem.ExclusiveMonitor IsaWitness.Std.Forms.Branch
set_option autoImplicit false
variable {canon : InventoryWitnesses} [IsaWitness.Cycle.Proof.S3V2Top.Facts canon]
theorem formRun_of_gaps_scopedCfgW {Q P S : ∀ {α : Type}, IsaWitness.Std.State → Call α → Prop}
    -- **Gap 1a (Census — `ct-1` `S3Census` & open census forms)**: per-form `Writes ⊆ s3DataLocs`,
    -- `WriteFpOK`/`Pairwise Disj` on `writes.insert SEE`, `ViewQuiet entryReadLocs`, `Raises`,
    -- and `CallArgs Q`.
    (census : ∀ (inv : InventoryWitnesses) (s : IsaWitness.Std.State) (c : Translate.Cfg)
      (acc : AccessDescriptor), S3HypFullG canon inv s c acc → PartTakenInventoryCensus2 Q inv)
    -- **Gap 1b (draw safety, per program: `Prog.DrawsSafe`, the corrected `prog_runOK_execInv`
    -- premise)**.
    -- **Scope link (decision 159.3)**: the census condition together with the run scope gives the
    -- gap condition.
    (hP : ∀ {α : Type} (u : IsaWitness.Std.State) (c : Call α), CfgScope u → Q u c → S u c → P u c)
    (drawsSafe : ∀ (inv : InventoryWitnesses) (s : IsaWitness.Std.State) (c : Translate.Cfg)
      (acc : AccessDescriptor), S3HypFullG canon inv s c acc → ∀ (f : Form) (w : FormWitness f), inv
          f = some w →
      ∀ (real : Type) [SailReal real] [SailReal.Laws real] (cs : Case w.spec.Fields), cs ∈
          w.spec.cases →
        ∀ fields, (cs.prog real fields).DrawsSafe)
    -- **Gap 1c (SEE-retry `ExecInvW` preservation)**: a shadowing form that raises `Error_See` from
    -- `sX`
    -- to `sExec` preserves `ExecInv` and modifies only `Register.SEE` (proved for all 3 shadowing
    -- families
    -- in `S3SeeRetry`).
    (seeRetryInv : ∀ {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
      {s0 : IsaWitness.Std.State} {c0' : Translate.Cfg} {acc0 : AccessDescriptor}
      {w : BitVec 32} {sX sExec : IsaWitness.Std.State} {d0 : DecodedForm inv}
      {c0 : Case d0.witness.spec.Fields} {e : exception},
      S3HypFullG canon inv s0 c0' acc0 → classify inv w = some d0 → c0 ∈ d0.witness.spec.cases →
          c0.ctx.Holds sX.regs →
      (c0.prog real d0.fields).run sX = .error (.User e) sExec → IsSEE e = true →
      ExecInv sX sX → ExecInvW [.bInt .SEE] sX sExec)
    -- **Gap 3 (`Exc` call arguments — Q-side `ExcArgsOK` + EL3 disjuncts; all 10 `Exc` constructors
    -- wired)**.
    (excArgs : ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (e : Exc),
      ExecInvW W sX u → P u (.exc e) → ExcCallPremise u e ∨ EL3TrapCallR u e)
    -- **Gap 3b (EL3 synchronous trap calls — `EL3TrapCallR` = `S3El3Traps.EL3TrapCall` ∨
    -- `EL3RouteTrap` (userSys FP,
    -- WFx); provable under signed `el = 3#2`; also handed to the `userSys` / `sys` terminal gaps as
    -- `EL3TrapsAt`)**.
    (el3Traps : ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (e : Exc),
      (GapCtx canon) W sX →
      WriteFpOK W → W.Pairwise Exception.Disj → sX.regs.PSTATE.nRW = 0#1 → ExecInvW W sX u →
      EL3TrapCallR u e → RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) ((Call.exc e).run u))
    -- **Gap 4 (`Mem.Call.read`/`readP` call arguments)**.
    (memReadArgs : ∀ {W : Footprint} {sX u : IsaWitness.Std.State},
      (GapCtx canon) W sX →
      DataMemoryBacked sX → ExecInvW W sX u →
      (∀ va n acc, P u (.mem (.read va n acc)) → MemReadPremise u va n acc) ∧
      (∀ va n acc pair, P u (.mem (.readP va n acc pair)) → MemReadPPremise u va n acc pair))
    -- **Gap 5 (`Mem.Call.write`/`writeP`/`writePO` call arguments & `StorePost` tags)**.
    (memStoreArgs : ∀ {W : Footprint} {sX u : IsaWitness.Std.State},
      (GapCtx canon) W sX → WriteFpOK W → sX.regs.PSTATE.nRW = 0#1 →
      DataMemoryBacked sX → ExecInvW W sX u →
      (∀ va n acc v, P u (.mem (.write va n acc v)) → RunOK2 (ExecInvW W sX) (ExecW sX)
          (ExcTakenDone W sX) (Mem_set va n acc v u)) ∧
      (∀ va n acc pair v, P u (.mem (.writeP va n acc pair v)) → MemWritePPremise u va n acc pair v)
          ∧
      (∀ va n acc pair hi v, P u (.mem (.writePO va n acc pair hi v)) → MemWritePOPremise u va n acc
          pair hi v))
    -- **Gap 6 (`Mem.Call.atomic` call arguments & tags)**.
    (memAtomicArgs : ∀ {W : Footprint} {sX u : IsaWitness.Std.State} {k : Nat}
      (va : BitVec 64) (cmp op : BitVec k) (acc : AccessDescriptor),
      (GapCtx canon) W sX →
      DataMemoryBacked sX → ExecInvW W sX u → P u (.mem (.atomic va cmp op acc)) →
        MemAtomicPremise u va cmp op acc)
    -- **Gap 7 (`Mem.Call.setExclusive`/`exclusivePass` call arguments & `__ExclusiveMonitorSet ∈
    -- W`)**.
    (memExclusiveArgs : ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (va : BitVec 64) (size :
        Int),
      (GapCtx canon) W sX →
      W.Pairwise Exception.Disj → DataMemoryBacked sX → Mem.Store.MemPremises sX → ExecInvW W sX u →
      (Loc.bBool .__ExclusiveMonitorSet ∈ W → P u (.mem (.setExclusive va size)) →
        MemSetExclusivePremise W u va size) ∧
      (P u (.mem (.exclusivePass va size)) → MemExclusivePassPremise u va size))
    -- **Gap 8 (`Mem.Call.gcsPush`/`gcsPop` guard: `gcsPushAt u.regs = true`, contradicted by
    -- `S3GcsUnreachable`)**.
    (memGcsGuard : ∀ {W : Footprint} {sX u : IsaWitness.Std.State},
      ExecInvW W sX u →
      (∀ v, P u (.mem (.gcsPush v)) → gcsPushAt u.regs = true) ∧
      (∀ v kind, P u (.mem (.gcsPop v kind)) → gcsPushAt u.regs = true))
    -- **Gap 9 (Open `Mem.Call` kinds — RCW/MTE tags vacuous via Q; LS64 unreachable via `ls64Out` +
    -- census field 7)**.
    (memOpenKinds : ∀ {W : Footprint} {sX u : IsaWitness.Std.State},
      (GapCtx canon) W sX →
      WriteFpOK W → W.Pairwise Exception.Disj → sX.regs.PSTATE.nRW = 0#1 → DataMemoryBacked sX →
      ExecInvW W sX u →
      (∀ {k : Nat} (va : BitVec 64) (cmp op : BitVec k) (acc : AccessDescriptor),
        P u (.mem (.atomicRCW va cmp op acc)) →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.mem (.atomicRCW va cmp op
            acc)).run u)) ∧
      (∀ va acc, P u (.mem (.tagRead va acc)) →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.mem (.tagRead va acc)).run u)) ∧
      (∀ va acc tag, P u (.mem (.tagWrite va acc tag)) →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.mem (.tagWrite va acc tag)).run
            u)) ∧
      (∀ va acc, featureAt u.regs .FEAT_LS64 = false → P u (.mem (.load64B va acc)) →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.mem (.load64B va acc)).run u)) ∧
      (∀ va v acc, featureAt u.regs .FEAT_LS64 = false → P u (.mem (.store64B va v acc)) →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.mem (.store64B va v acc)).run u))
            ∧
      (∀ va v acc, featureAt u.regs .FEAT_LS64_V = false ∧ featureAt u.regs .FEAT_LS64_ACCDATA =
          false →
        P u (.mem (.store64BRet va v acc)) →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.mem (.store64BRet va v acc)).run
            u)))
    -- **Gap 10 (`UserSysOp.timedWait`; decision 147: the EL3 `TWE`/`TWI` trap is an allowed outcome
    -- (`S3TimedWaitEl3`, decision 111 option B), so only `waitStateLocs ⊆ W` is left)**.
    -- **Gap 11 (non-terminal `Call.sys`: `accessCheck`, `instr`, `instrR`, `instr128`, `read128`,
    -- `write128`; strong
    -- shape)**.
    (sysCalls : ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (op : SysOp), (GapCtx canon) W sX →
        ¬ PartTakenTerm (Call.sys op) →
      WriteFpOK W → W.Pairwise Exception.Disj → sX.regs.PSTATE.nRW = 0#1 → ExecInvW W sX u →
      P u (.sys op) →
      RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.sys op).run u))
    -- **Gap 11T (`Call.sys (.writePState ..)`, the form's last call — terminal shape via
    -- `prog_runOK_execInvTS`;
    -- burn-5 `SysGen.sys_writePState_runOK2`)**: a PSTATE write changes entry reads, so only `ExecW
    -- sX` holds after it.
    (sysCallsT : ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (field : PSTATEField) (operand :
        BitVec 4),
      (GapCtx canon) W sX →
      ExecInvW W sX u → P u (.sys (.writePState field operand)) →
      RunOK2 (ExecW sX) (ExecW sX) (CallTaken W sX) ((Call.sys (.writePState field operand)).run u))
    -- **Gap 11R (generic `Call.sys (.read ..)` / `(.write ..)` as the form's last call — terminal
    -- shape; pipeline's
    -- per-register `Pt` lemmas)**.
    (sysRegCallsT : ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (op : SysOp), (GapCtx canon) W
        sX → PartTakenTerm (Call.sys op) →
      (∀ f o, op ≠ .writePState f o) →
      WriteFpOK W → W.Pairwise Exception.Disj → sX.regs.PSTATE.nRW = 0#1 → DataMemoryBacked sX →
      UserView.CycleInterruptEntryConfig u.regs → EL3TrapsAt W sX → ExecInvW W sX u → P u (.sys op)
          →
      RunOK2 (ExecW sX) (ExecW sX) (CallTaken W sX) ((Call.sys op).run u))
    -- **Gap 12 (Non-`timedWait`, non-terminal `Call.userSys`: `dcZva`; strong shape)**.
    (userSysOtherCalls : ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (op : UserSysOp),
      (GapCtx canon) W sX →
      (∀ tw, op ≠ .timedWait tw) → ¬ PartTakenTerm (Call.userSys op) →
      WriteFpOK W → W.Pairwise Exception.Disj → sX.regs.PSTATE.nRW = 0#1 → DataMemoryBacked sX →
      UserView.CycleInterruptEntryConfig u.regs →
      ExecInvW W sX u → P u (.userSys op) →
      RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.userSys op).run u))
    -- **Gap 12T (terminal `Call.userSys`: `read`, `write`, `msrImm`, `keyed`, `hint` as the form's
    -- last call;
    -- `S3UserSysReg` / `S3UserSysHint`'s `Pt` shape, boss bdbf). The interrupt-entry configuration
    -- (`S3HypFullG canon.intCfg`,
    -- features constant) is threaded in for ESB (boss c64d); a plain WFE / WFI gets its
    -- `HintWaitPremise` (boss fdef)**.
    (userSysCallsT : ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (op : UserSysOp),
      (GapCtx canon) W sX →
      PartTakenTerm (Call.userSys op) →
      WriteFpOK W → W.Pairwise Exception.Disj → sX.regs.PSTATE.nRW = 0#1 → DataMemoryBacked sX →
      UserView.CycleInterruptEntryConfig u.regs →
      EL3TrapsAt W sX → ExecInvW W sX u → (op = .hint .SystemHintOp_ESB → EsbCallFacts u.regs) → P u
          (.userSys op) →
      RunOK2 (ExecW sX) (ExecW sX) (CallTaken W sX) ((Call.userSys op).run u))
    -- **Gap 13 (`Call.debug` — rows 9–10)**.
    (debugCalls : ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (op : DebugOp),
      (GapCtx canon) W sX →
      WriteFpOK W → W.Pairwise Exception.Disj → sX.regs.PSTATE.nRW = 0#1 → ExecInvW W sX u →
      P u (.debug op) →
      RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.debug op).run u))
    -- **Gap 14 (`Call.failDsbTransaction` — rows 11–12, unreachable under `FEAT_TME = false`)**.
    (failDsbTransaction : ∀ {W : Footprint} {sX u : IsaWitness.Std.State},
      (GapCtx canon) W sX →
      ExecInvW W sX u → P u .failDsbTransaction →
      RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) (Call.failDsbTransaction.run u))
    -- **Gap 15 (Remaining non-exc call classes: `profile`, `pac`, `query`, `defect`)**.
    (otherCalls : ∀ {W : Footprint} {sX u : IsaWitness.Std.State},
      (GapCtx canon) W sX →
      WriteFpOK W → W.Pairwise Exception.Disj → sX.regs.PSTATE.nRW = 0#1 → ExecInvW W sX u →
      EL3TrapsAt W sX →
      (∀ op, P u (.profile op) → (∀ l ∈ CycleAmbient.tail, l ∈ W) →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.profile op).run u)) ∧
      (∀ op, P u (.pac op) → Loc.field .RC ∈ W →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.pac op).run u)) ∧
      (∀ {α : Type} (q : RegQuery α), P u (.query q) → LdstKit.BigEnd.bigEndPre u.regs → q.pre
          u.regs) ∧
      (∀ d, P u (.defect d) →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.defect d).run u))) :
    (FormRunScopedByCfg canon) S := by
  intro real _ _ inv s c acc H hCfg sF sX sExec drawn w d cs hReach hExecF hScope
  have hEsbR := esbRunR_callArgs H hReach hExecF
  obtain ⟨hcs, _, hExecArm⟩ := hExecF
  have hInv : inv d.form = some d.witness := d.inInv
  obtain ⟨⟨hSets, _, hDedup, hWriteDisj, hNodup⟩, hViewQuiet, hRaisesAllowed, hCallArgs, hLs64Calls⟩
      :=
    census inv s c acc H d.form d.witness hInv
  obtain ⟨hExec, hBacked, ha64, hFIX⟩ := reachExec_execInv H hReach
  -- (e1) readiness at decode (`s3_partReadyExec`) gives the memory configuration at `sX`.
  have hMemX : Mem.Store.MemPremises sX := hExecArm.elim
    (fun h => (s3_partReadyExec inv s c acc H sF sX drawn w d hReach h.1).2.2.2)
    (fun ⟨d0, _, _, hcl, _⟩ => (s3_partReadyExec inv s c acc H sF sX drawn w d0 hReach hcl).2.2.2)
  have hFeatS : ∀ f, featureAt sX.regs f = featureAt s.regs f := fun f =>
      by simp only [featureAt, hFIX]
  have hIntU : ∀ {W : Footprint} {u : IsaWitness.Std.State}, ExecInvW W sX u →
      UserView.CycleInterruptEntryConfig u.regs := fun hI =>
    ⟨hI.1.1.2.1.1.1, ((execInvW_featureAt_eq hI _).trans (hFeatS _)).trans H.intCfg.2.1,
        hI.1.1.2.1.1.2.1,
      ((execInvW_featureAt_eq hI _).trans (hFeatS _)).trans H.intCfg.2.2.2⟩
  have hLs64Off : d.form ∈ ls64Forms → featureAt sX.regs .FEAT_LS64 = false := by
    intro hMem
    cases hF : featureAt sX.regs .FEAT_LS64 with
    | false => rfl
    | true =>
      have hFs : featureAt s.regs .FEAT_LS64 = true := by
        simpa only [featureAt, hFIX] using hF
      have hNone := H.ls64Out hFs d.form hMem
      rw [hInv] at hNone
      cases hNone
  let W' : Footprint := execWritesFp (censusWritesNC d.witness ++ callWrites
      d.witness.effects.calls)
  have hWriteDisj : W'.Pairwise Exception.Disj := hWriteDisj
  have hWriteFpOK : WriteFpOK W' := ⟨hDedup, hWriteDisj, hNodup⟩
  -- l6-2's `(GapCtx canon)` at the census footprint: the run reaches `sX` from an `S3HypFullG
  -- canon` start, and `W'` has gap shape
  have hCtx : (GapCtx canon) W' sX :=
    gapCtx_of_run H hReach (censusWritesNC d.witness) d.witness.effects.calls (fun l hl =>
        censusWritesNC_gap hl)
  -- D363: the configuration at every call state, from the actual start's `CfgScope s`.
  have hCfgU : ∀ {u : IsaWitness.Std.State}, ExecInvW W' sX u → CfgScope u := fun hI =>
    cfgScope_of_gap hCtx hI (cfgScope_sX H.toS3HypG hReach hFeatS hCfg)
  have hEL3 : EL3TrapsAt W' sX := fun _ e hIt h => el3Traps e hCtx hWriteFpOK hWriteDisj ha64 hIt h
  have hStart : ExecInvW W' sX sExec := by
    rcases hExecArm with ⟨_, hEq⟩ | ⟨d0, c0, e0, hcl0, hc0, hctx0, hrun0, hsee0, _, _⟩
    · rw [hEq]; exact ⟨hExec, Exception.restore_self W' sX.regs⟩
    · have hSeeInv : ExecInvW [.bInt .SEE] sX sExec :=
        seeRetryInv H hcl0 hc0 hctx0 hrun0 hsee0 hExec
      refine ⟨hSeeInv.1, ?_⟩
      have hPerm : W'.Perm (.bInt .SEE :: W'.erase (.bInt .SEE)) :=
        List.perm_cons_erase (see_mem_execWritesFp _)
      rw [Exception.restore_perm hPerm hWriteDisj]
      change Footprint.restore ([Loc.bInt .SEE] ++ W'.erase (.bInt .SEE)) sX.regs sExec.regs =
          sX.regs
      rw [Exception.restore_append, hSeeInv.2, Exception.restore_self]
  have hRunOK : RunOK (ExecW sX) (fun t => t.regs.PSTATE.EL = 0#2 → ExecW sX t)
      ((cs.prog real d.fields).run sExec) :=
    prog_runOK_execInvTS_sets (Term := PartTakenTerm) sX W' hWriteDisj
      (fun c u hk hI hQ hNT =>
        runOK2_weaken_taken (E2 := fun t => t.regs.PSTATE.EL = 0#2 → ExecW sX t)
          (fun _ h => callTaken_el0_execW h) <|
        call_runOK2_of_gaps_writeV2 hWriteFpOK hWriteDisj ha64 hBacked c hk hI (hP u c (hCfgU hI)
            hQ.1.1 hQ.1.2) hNT
          (fun e h => excArgs e hI h)
          (fun e h => el3Traps e hCtx hWriteFpOK hWriteDisj ha64 hI h)
          (memReadArgs hCtx hBacked hI)
          (memStoreArgs hCtx hWriteFpOK ha64 hBacked hI)
          (fun va cmp op acc h => memAtomicArgs va cmp op acc hCtx hBacked hI h)
          (fun va sz => ⟨fun hk hq => (memExclusiveArgs va sz hCtx hWriteDisj hBacked hMemX hI).1
              (mem_execWritesFp_of_mem (List.mem_append_right _ (monitor_mem_callWrites hk))) hq,
            (memExclusiveArgs va sz hCtx hWriteDisj hBacked hMemX hI).2⟩)
          (memGcsGuard hI)
          (let hOpen := memOpenKinds hCtx hWriteFpOK hWriteDisj ha64 hBacked hI
           ⟨hOpen.1, hOpen.2.1, hOpen.2.2.1,
            fun va acc hkc => hOpen.2.2.2.1 va acc
              ((execInvW_featureAt_eq hI .FEAT_LS64).trans
                (hLs64Off (hLs64Calls .load64B (by simp) hkc))),
            fun va v acc hkc => hOpen.2.2.2.2.1 va v acc
              ((execInvW_featureAt_eq hI .FEAT_LS64).trans
                (hLs64Off (hLs64Calls .store64B (by simp) hkc))),
            fun va v acc hkc => hOpen.2.2.2.2.2 va v acc (by
              -- decision 15 (`ls64Dep`) at `s`, transported to `u`: LS64 off forces LS64_V/ACCDATA
              -- off.
              have hUS : ∀ f, featureAt _ f = featureAt s.regs f := fun f =>
                (execInvW_featureAt_eq hI f).trans (hFeatS f)
              have hs : featureAt s.regs .FEAT_LS64 = false :=
                (hFeatS _).symm.trans (hLs64Off (hLs64Calls .store64BRet (by simp) hkc))
              refine ⟨(hUS _).trans ?_, (hUS _).trans ?_⟩
              · cases h : featureAt s.regs .FEAT_LS64_V with
                | false => rfl
                | true => exact absurd (H.ls64Dep (Or.inl h)) (by rw [hs]; decide)
              · cases h : featureAt s.regs .FEAT_LS64_ACCDATA with
                | false => rfl
                | true => exact absurd (H.ls64Dep (Or.inr h)) (by rw [hs]; decide))⟩)
          (fun tw hk _ => timedWait_runOK2_el3 hWriteFpOK hWriteDisj
            (fun _ hl => mem_execWritesFp_of_mem (List.mem_append_right _ (waitState_mem_callWrites
                           hk hl))) ha64 hI hEL3 tw)
          (fun op hne h => sysCalls op hCtx hne hWriteFpOK hWriteDisj ha64 hI h)
          (fun op hne hnt h =>
              userSysOtherCalls op hCtx hne hnt hWriteFpOK hWriteDisj ha64 hBacked (hIntU hI) hI h)
          (fun op h => debugCalls op hCtx hWriteFpOK hWriteDisj ha64 hI h)
          (failDsbTransaction hCtx hI)
          (let hO := otherCalls hCtx hWriteFpOK hWriteDisj ha64 hI hEL3
           ⟨fun op hk hq => hO.1 op hq
              (fun l hl =>
                  mem_execWritesFp_of_mem (List.mem_append_right _ (profile_mem_callWrites hk hl))),
            fun op hk hq => hO.2.1 op hq
              (mem_execWritesFp_of_mem (List.mem_append_right _ (rc_mem_callWrites hk))), hO.2.2⟩))
      (fun c u _ hI hQ hT =>
        runOK2_weaken_taken (E2 := fun t => t.regs.PSTATE.EL = 0#2 → ExecW sX t)
          (fun _ h => callTaken_el0_execW h) <|
        callT_runOK2_of_gaps c (Q := fun u c => P u c ∧ _) ⟨hP u c (hCfgU hI) hQ.1.1 hQ.1.2, hQ.2⟩
            hT (fun f o h => sysCallsT f o hCtx hI h.1)
          (fun op ht hne h =>
              sysRegCallsT op hCtx ht hne hWriteFpOK hWriteDisj ha64 hBacked (hIntU hI) hEL3 hI h.1)
          (fun op ht h => userSysCallsT op hCtx ht hWriteFpOK hWriteDisj ha64 hBacked (hIntU hI)
                            hEL3 hI (esbFacts_of_runR hI h.2) h.1))
      (fun e u hrk hI => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrk
        rcases hrk with hU | hS | hT | hP
        · exact raiseOK2_untaken (fun _ h => h.1.1) e u (by simp [hU]) hI
        · exact raiseOK2_untaken (fun _ h => h.1.1) e u (by simp [hS]) hI
        · have he : e = .Error_ExceptionTaken () := by cases e <;> simp [RaiseKind.of] at hT; rfl
          subst he
          unfold RunOK2
          refine ⟨by simp [AllowedExc, IsExceptionTaken], ?_⟩
          simp only [IsExceptionTaken, ↓reduceIte]
          exact fun _ => hI.1.1
        · exact raiseOK2_untaken (fun _ h => h.1.1) e u (by simp [hP]) hI)
      (cs.prog real d.fields)
      (hViewQuiet real cs hcs d.fields)
      (hSets real cs hcs d.fields)
      (d.witness.effects.calls_ok cs hcs real d.fields)
      (hRaisesAllowed real cs hcs d.fields)
      (drawsSafe inv s c acc H d.form d.witness hInv real cs hcs d.fields)
      (Prog.CallArgs.and (Prog.CallArgs.and (hCallArgs real cs hcs d.fields) hScope) hEsbR)
      sExec hStart
  exact hRunOK
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3GapAtomicArgs:91
namespace IsaWitness.Std.Cycle.Proof
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem IsaWitness.Std.Mem.Store IsaWitness.Std.Mem.Store.Atomic
    IsaWitness.Std.Translate
set_option autoImplicit false
variable {canon : InventoryWitnesses} [IsaWitness.Cycle.Proof.S3V2Top.Facts canon]
private theorem memAtomicArgs_of_gapCtx : ∀ {W : Footprint} {sX u : IsaWitness.Std.State} {k : Nat}
    (va : BitVec 64) (cmp op : BitVec k) (acc : AccessDescriptor)
    {inv : InventoryWitnesses} {s : IsaWitness.Std.State} {c : Translate.Cfg} {acc0 :
        AccessDescriptor}
    {sF : IsaWitness.Std.State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (H : S3HypFullG canon inv s c acc0) (hReach : ReachExec s sF sX drawn w)
    (hSO0 : featureAt s.regs .FEAT_MTE_STORE_ONLY = false)
    (hB : DataMemoryBacked sX) (hI : ExecInvW W sX u) (hQ : PartTakenQ u (.mem (.atomic va cmp op
        acc))), MemAtomicPremise u va cmp op acc :=
  IsaWitness.Cycle.Proof.S3V2Top.Facts.memAtomicArgs_of_gapCtx (canon := canon)
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3GapDebug:20
namespace IsaWitness.Std.Cycle.Proof
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
private theorem debugCalls_gap : ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (op : DebugOp),
    WriteFpOK W → W.Pairwise Exception.Disj → sX.regs.PSTATE.nRW = 0#1 → ExecInvW W sX u →
    PartTakenQ u (.debug op) →
    RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.debug op).run u) :=
  IsaWitness.Cycle.Proof.S3V2Top.Leaves.debugCalls_gap
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3GapExclusive:56
namespace IsaWitness.Std.Cycle.Proof
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem IsaWitness.Std.Mem.ExclusiveMonitor IsaWitness.Std.UserView.Decode
set_option autoImplicit false
private theorem memExclusiveArgs_gap : ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (va : BitVec
    64) (size : Int), W.Pairwise Exception.Disj → DataMemoryBacked sX → Mem.Store.MemPremises sX →
    ExecInvW W sX u →
    (Loc.bBool .__ExclusiveMonitorSet ∈ W → PartTakenQ u (.mem (.setExclusive va size)) →
      MemSetExclusivePremise W u va size) ∧
    (PartTakenQ u (.mem (.exclusivePass va size)) → MemExclusivePassPremise u va size) :=
  IsaWitness.Cycle.Proof.S3V2Top.Leaves.memExclusiveArgs_gap
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3GapOpenKinds:19
namespace IsaWitness.Std.Cycle.Proof
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
set_option autoImplicit false
private theorem memOpenKinds_gap : ∀ {W : Footprint} {sX u : IsaWitness.Std.State}, WriteFpOK W →
    W.Pairwise Exception.Disj → sX.regs.PSTATE.nRW = 0#1 → DataMemoryBacked sX →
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
          :=
  IsaWitness.Cycle.Proof.S3V2Top.Leaves.memOpenKinds_gap
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3GapOpenKinds:48
namespace IsaWitness.Std.Cycle.Proof
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
set_option autoImplicit false
private theorem excArgs_gap : ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (e : Exc), ExecInvW W
    sX u → PartTakenQ u (.exc e) → ExcCallPremise u e ∨ EL3TrapCallR u e :=
  IsaWitness.Cycle.Proof.S3V2Top.Leaves.excArgs_gap
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3GapOpenKinds:53
namespace IsaWitness.Std.Cycle.Proof
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
set_option autoImplicit false
private theorem memGcsGuard_gap : ∀ {W : Footprint} {sX u : IsaWitness.Std.State}, ExecInvW W sX u →
    (∀ v, PartTakenQ u (.mem (.gcsPush v)) → Forms.Branch.gcsPushAt u.regs = true) ∧
    (∀ v kind, PartTakenQ u (.mem (.gcsPop v kind)) → Forms.Branch.gcsPushAt u.regs = true) :=
  IsaWitness.Cycle.Proof.S3V2Top.Leaves.memGcsGuard_gap
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3GapReadArgsClose:31
namespace IsaWitness.Std.Cycle.Proof
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
set_option autoImplicit false
private theorem readQ_of : ∀ {u : IsaWitness.Std.State} {va : BitVec 64} {n : Nat} {acc :
    AccessDescriptor}
    (hQ : PartTakenQ u (.mem (.read va n acc))), ReadQ u n acc :=
  IsaWitness.Cycle.Proof.S3V2Top.Leaves.readQ_of
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3GapReadArgsClose:37
namespace IsaWitness.Std.Cycle.Proof
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
set_option autoImplicit false
private theorem readPQ_of : ∀ {u : IsaWitness.Std.State} {va : BitVec 64} {n : Nat} {acc :
    AccessDescriptor} {pair : Bool}
    (hQ : PartTakenQ u (.mem (.readP va n acc pair))), ReadPQ u n acc pair :=
  IsaWitness.Cycle.Proof.S3V2Top.Leaves.readPQ_of
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3GapStoreArgs:491
namespace IsaWitness.Std.Cycle.Proof
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem IsaWitness.Std.Mem.Store IsaWitness.Std.Translate
set_option autoImplicit false
private theorem writePQ_of : ∀ {u : IsaWitness.Std.State} {va : BitVec 64} {n : Nat} {acc :
    AccessDescriptor} {pair : Bool}
    {v : BitVec (n * 8)} {W : Footprint} {sX : IsaWitness.Std.State} (hI : ExecInvW W sX u)
    (hQ : PartTakenQ u (.mem (.writeP va n acc pair v))), WritePQ n acc pair :=
  IsaWitness.Cycle.Proof.S3V2Top.Leaves.writePQ_of
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3GapStraddleArgs:162
namespace IsaWitness.Std.Cycle.Proof
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem IsaWitness.Std.Mem.Store IsaWitness.Std.Translate
set_option autoImplicit false
private theorem memReadPremise_of_readQ_any : ∀ {W : Footprint} {sX u : IsaWitness.Std.State}
    (hB : DataMemoryBacked sX) (hM : Mem.Store.MemPremises sX) (hI : ExecInvW W sX u)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} (hQ : ReadQ u n acc), MemReadPremise u va n
        acc :=
  IsaWitness.Cycle.Proof.S3V2Top.Leaves.memReadPremise_of_readQ_any
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3GapStraddleArgs:198
namespace IsaWitness.Std.Cycle.Proof
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem IsaWitness.Std.Mem.Store IsaWitness.Std.Translate
set_option autoImplicit false
private theorem memReadPPremise_of_readPQ_any : ∀ {W : Footprint} {sX u : IsaWitness.Std.State}
    (hB : DataMemoryBacked sX) (hM : Mem.Store.MemPremises sX) (hI : ExecInvW W sX u)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {pair : Bool} (hQ : ReadPQ u n acc pair),
        MemReadPPremise u va n acc pair :=
  IsaWitness.Cycle.Proof.S3V2Top.Leaves.memReadPPremise_of_readPQ_any
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3GapStraddleArgs:400
namespace IsaWitness.Std.Cycle.Proof
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem IsaWitness.Std.Mem.Store IsaWitness.Std.Translate
set_option autoImplicit false
private theorem memWritePPremise_of_writePQ_any : ∀ {W : Footprint} (hW : WriteFpOK W) {sX u :
    IsaWitness.Std.State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (hB : DataMemoryBacked sX) (hM : Mem.Store.MemPremises sX) (hI : ExecInvW W sX u)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {pair : Bool} (v : BitVec (n * 8))
    (hQ : WritePQ n acc pair), MemWritePPremise u va n acc pair v :=
  IsaWitness.Cycle.Proof.S3V2Top.Leaves.memWritePPremise_of_writePQ_any
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3GapWriteV2:15
namespace IsaWitness.Std.Cycle.Proof
open Sail ArmFull ArmFull.Functions IsaWitness.Std
set_option autoImplicit false
private theorem memWrite_runOK2_of_writeV2 : ∀ {W : Footprint} (hW : WriteFpOK W) {sX u : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hB : DataMemoryBacked sX)
    (hM : Mem.Store.MemPremises sX) (hI : ExecInvW W sX u)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {v : BitVec (n * 8)}
    (hq : WithWriteV2 @PartTakenQ Mem.security0 Mem.tmeFlag u (.mem (.write va n acc v))), RunOK2
        (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) (Mem_set va n acc v u) :=
  IsaWitness.Cycle.Proof.S3V2Top.Leaves.memWrite_runOK2_of_writeV2
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3OtherCalls:25
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle
set_option autoImplicit false
variable {canon : InventoryWitnesses} [IsaWitness.Cycle.Proof.S3V2Top.Facts canon]
private theorem otherCalls_gap : ∀ {W : Footprint} {sX u : IsaWitness.Std.State}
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
      RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.defect d).run u)) :=
  IsaWitness.Cycle.Proof.S3V2Top.Facts.otherCalls_gap (canon := canon)
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3PartTakenBoundFinal:21
namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false
variable {canon : InventoryWitnesses} [IsaWitness.Cycle.Proof.S3V2Top.Facts canon]
private theorem sysRegDispatchClosedPt357_proved : (SysRegDispatchClosedPt357 canon) :=
  IsaWitness.Cycle.Proof.S3V2Top.Facts.sysRegDispatchClosedPt357_proved (canon := canon)
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3PartTakenFinal:67
namespace IsaWitness.Std.Cycle.Proof
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
set_option autoImplicit false
private theorem userSysOtherCalls_gap : ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (op :
    UserSysOp)
    (hne : ∀ tw, op ≠ .timedWait tw) (hnt : ¬ PartTakenTerm (Call.userSys op)) (hI : ExecInvW W sX
        u)
    (hZva : SysLeafOK W sX DC_ZVA_SysOpsWrite_4df78ae16ed9b1bc), RunOK2 (ExecInvW W sX) (ExecW sX)
        (CallTaken W sX) ((Call.userSys op).run u) :=
  IsaWitness.Cycle.Proof.S3V2Top.Leaves.userSysOtherCalls_gap
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3PartTakenFinalScoped:52
namespace IsaWitness.Std.Cycle.Proof
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
set_option autoImplicit false
private theorem noDefect_of_callScope : ∀ {α : Type} (u : IsaWitness.Std.State) (c : Call α) (h :
    CallScopeQ u c), NoDefectQ u c :=
  IsaWitness.Cycle.Proof.S3V2Top.Leaves.noDefect_of_callScope
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3PartTakenFinalScoped:56
namespace IsaWitness.Std.Cycle.Proof
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
set_option autoImplicit false
private theorem writePStateRes_proved : WritePStateRes :=
  IsaWitness.Cycle.Proof.S3V2Top.Leaves.writePStateRes_proved
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3PartTakenFinalScopedEnc:82
namespace IsaWitness.Std.Cycle.Proof
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
set_option autoImplicit false
private theorem landScopeQImp_of : ∀ {α : Type} (u : IsaWitness.Std.State) (c : Call α) (hS :
    LandScopeQS u c) (hE : EncQ u c), LandScopeQImp u c :=
  IsaWitness.Cycle.Proof.S3V2Top.Leaves.landScopeQImp_of
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3PartTakenScoped357:126
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
set_option autoImplicit false
variable {canon : InventoryWitnesses} [IsaWitness.Cycle.Proof.S3V2Top.Facts canon]
private theorem sysRegCallsT357_of_closedPt : ∀ (closed : (SysRegDispatchClosedPt357 canon)),
    (SysRegCallsT357 canon) :=
  IsaWitness.Cycle.Proof.S3V2Top.Facts.sysRegCallsT357_of_closedPt (canon := canon)
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3ReadyExec:279
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Kit.Closure.WKeep (W)
set_option autoImplicit false
variable {canon : InventoryWitnesses} [IsaWitness.Cycle.Proof.S3V2Top.Facts canon]
private theorem memPremises_reachExec : ∀ {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg}
    {acc : AccessDescriptor}
    (H : S3HypFullG canon inv s c acc) {sF sX : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec
        32}
    (hReach : ReachExec s sF sX drawn w) (hM : Mem.Store.MemPremises s), Mem.Store.MemPremises sX :=
  IsaWitness.Cycle.Proof.S3V2Top.Facts.memPremises_reachExec (canon := canon)
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3SeeRetryFinal:29
namespace IsaWitness.Std.Cycle.Proof.S3SeeRetryFinal
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
    IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
variable {canon : InventoryWitnesses} [IsaWitness.Cycle.Proof.S3V2Top.Facts canon]
private theorem seeRetryInv_of_link : ∀ {inv : InventoryWitnesses}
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
    (hEI : ExecInv sX sX), ExecInvW [.bInt .SEE] sX sExec :=
  IsaWitness.Cycle.Proof.S3V2Top.Facts.seeRetryInv_of_link (canon := canon)
end IsaWitness.Std.Cycle.Proof.S3SeeRetryFinal

-- v10 IsaWitness.Std.Cycle.Proof.S3SysCalls:127
namespace IsaWitness.Std.Cycle.Proof
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
set_option autoImplicit false
variable {canon : InventoryWitnesses} [IsaWitness.Cycle.Proof.S3V2Top.Facts canon]
private theorem sysCalls_gap : ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (op : SysOp) (hC :
    (GapCtx canon) W sX)
    (hNT : ¬ PartTakenTerm (Call.sys op)) (hW : WriteFpOK W) (hWd : W.Pairwise Exception.Disj)
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hI : ExecInvW W sX u) (hQ : PartTakenQ u (.sys op))
    (hTZ : SysTagZeroScope op)
    -- The 14 by-VA DC / IC leaves (proved under the translation contract, decision 194) and DC ZVA
    -- (named, decision 195).
    (hDcByVa : ∀ leaf ∈ dcByVaLeaves, SysLeafOK W sX leaf)
    (hZva : SysLeafOK W sX DC_ZVA_SysOpsWrite_4df78ae16ed9b1bc), RunOK2 (ExecInvW W sX) (ExecW sX)
        (CallTaken W sX) ((Call.sys op).run u) :=
  IsaWitness.Cycle.Proof.S3V2Top.Facts.sysCalls_gap (canon := canon)
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3SysRegClose:107
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
variable {canon : InventoryWitnesses} [IsaWitness.Cycle.Proof.S3V2Top.Facts canon]
private theorem sysCallsT_of_writePState : ∀ (hPS : ∀ {W : Footprint} {sX u : IsaWitness.Std.State}
    (field : PSTATEField) (operand : BitVec 4),
      ExecInvW W sX u → PStateFieldScope field u →
      RunOK2 (ExecW sX) (ExecW sX) (ExcTakenDone W sX) ((Call.sys (.writePState field operand)).run
          u)), ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (field : PSTATEField) (operand :
          BitVec 4),
      (GapCtx canon) W sX → ExecInvW W sX u → PartTakenQ u (.sys (.writePState field operand)) →
      RunOK2 (ExecW sX) (ExecW sX) (CallTaken W sX) ((Call.sys (.writePState field operand)).run u)
          :=
  IsaWitness.Cycle.Proof.S3V2Top.Facts.sysCallsT_of_writePState (canon := canon)
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3EsbWiring:72
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
variable {canon : InventoryWitnesses} [IsaWitness.Cycle.Proof.S3V2Top.Facts canon]
private theorem esbCallFacts_reachExec : ∀ {inv : InventoryWitnesses} {s : State} {c :
    Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypG canon inv s c acc) {sF sX : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (hReach : ReachExec s sF sX drawn w) (h : EsbCallFacts s.regs), EsbCallFacts sX.regs :=
  IsaWitness.Cycle.Proof.S3V2Top.Facts.esbCallFacts_reachExec (canon := canon)
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3UserSysCallsT:151
namespace IsaWitness.Std.Cycle.Proof
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
set_option autoImplicit false
variable {canon : InventoryWitnesses} [IsaWitness.Cycle.Proof.S3V2Top.Facts canon]
private theorem userSysCallsT_gap : ∀ {W : Footprint} {sX : IsaWitness.Std.State} {u :
    IsaWitness.Std.State} (op : UserSysOp) (_hC : (GapCtx canon) W sX)
    (hTerm : PartTakenTerm (Call.userSys op))
    (hW : WriteFpOK W) (hWd : W.Pairwise Exception.Disj) (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (_hB : DataMemoryBacked sX) (hCfg : UserView.CycleInterruptEntryConfig u.regs) (hT : EL3TrapsAt
        W sX)
    (hI : ExecInvW W sX u) (hQ : PartTakenQ u (.userSys op))
    -- burn-5's Gap 11T at this state, in its gap shape: the assembly passes `fun f o => sysCallsT f
    -- o hC hI`
    (hWP : ∀ f o, PartTakenQ u (.sys (.writePState f o)) →
      RunOK2 (ExecW sX) (ExecW sX) (CallTaken W sX) ((Call.sys (.writePState f o)).run u))
    -- Q12d (decision 115): word-scoped, from the assembly via `esbCallFacts_reachExec`
    (hEsb : op = .hint .SystemHintOp_ESB → EsbCallFacts u.regs), RunOK2 (ExecW sX) (ExecW sX)
        (CallTaken W sX) ((Call.userSys op).run u) :=
  IsaWitness.Cycle.Proof.S3V2Top.Facts.userSysCallsT_gap (canon := canon)
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3FormRunClosed:43
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
set_option autoImplicit false
variable {canon : InventoryWitnesses} [IsaWitness.Cycle.Proof.S3V2Top.Facts canon]
/-- Every in-scope executing form, including a witnessed retry, has the run
outcome needed by the whole-cycle assembly. -/
theorem formRun_scoped_closed :
    (FormRunScopedByCfg canon) @LandScopeQ357S :=
    formRun_of_gaps_scopedCfgW (Q := fun {α : Type} (u : State) (c : Call α) =>
        (NoDefectQ u c → WithWriteV2 @PartTakenQ Mem.security0 Mem.tmeFlag u c) ∧ EncQ u c) (S :=
        @LandScopeQ357S)
        (P := fun u c => WithWriteV2 @PartTakenQ Mem.security0 Mem.tmeFlag u c ∧ LandScopeQImp u c ∧
                           PmxevReadQ c)
        (census := S3PartTakenCensusV2.census_enc_v2) (drawsSafe :=
            S3PartTakenCensusV2.drawsSafe_s3_free) (hP := fun u c hcfg h1 h2 =>
            ⟨h1.1 (noDefect_of_callScope u c h2.1.1), landScopeQImp_of u c (formRunScope357 hcfg
            h2).1 h1.2, h2.2⟩)
        (seeRetryInv := fun H hcl hc0 hctx hrun hsee hEI =>
          S3SeeRetryFinal.seeRetryInv_of_link H.invCanon (S3PartTakenCensusV2.drawsSafe_s3_free _ _
              _ _ H) hcl hc0 hctx hrun hsee hEI)
        (excArgs := fun e hI h => excArgs_gap e hI h.1)
        (el3Traps := fun e hC hW hWd ha64 hI h => el3Traps_of_gapFp e hC.foot hW hWd ha64 hI h)
        (memReadArgs := fun hC hB hI => by
          obtain ⟨_, _, _, _, _, _, _, H, hReach⟩ := hC.reach
          have hM := memPremises_reachExec H hReach H.memCfg
          exact ⟨fun va n acc hQ =>
              memReadPremise_of_readQ_any hB hM hI (readQ_of (va := va) (n := n) (acc := acc) hQ.1),
            fun va n acc pair hQ => memReadPPremise_of_readPQ_any hB hM hI (readPQ_of (va := va) (n
                                      := n) (acc := acc) (pair := pair) hQ.1)⟩)
        (memStoreArgs := fun {W sX u} hC hW ha64 hB hI => by
          obtain ⟨_, _, _, _, _, _, _, H, hReach⟩ := hC.reach
          have hM := memPremises_reachExec H hReach H.memCfg
          exact ⟨fun va n acc v hQ => memWrite_runOK2_of_writeV2 (va := va) (n := n) (acc := acc) (v
                                        := v) hW ha64 hB hM hI hQ.1,
            fun va n acc pair v hQ =>
                memWritePPremise_of_writePQ_any hW ha64 hB hM hI v (writePQ_of (va := va) (n := n)
                (acc := acc) (pair := pair) (v := v) hI hQ.1),
            fun _ _ _ _ _ _ hQ => False.elim hQ.1⟩)
        (memAtomicArgs := fun va cmp op acc hC hB hI hQ => by
          obtain ⟨_, _, _, _, _, _, _, H, hReach⟩ := hC.reach
          exact memAtomicArgs_of_gapCtx va cmp op acc H hReach H.noMteStoreOnly hB hI hQ.1)
        (memExclusiveArgs := fun va size _ hWd hB hM hI =>
          ⟨fun hW h => (memExclusiveArgs_gap va size hWd hB hM hI).1 hW h.1,
           fun h => (memExclusiveArgs_gap va size hWd hB hM hI).2 h.1⟩)
        (memGcsGuard := fun hI =>
            ⟨fun v h => (memGcsGuard_gap hI).1 v h.1, fun v k h => (memGcsGuard_gap hI).2 v k h.1⟩)
        (memOpenKinds := fun _ hW hWd ha64 hB hI =>
          let r := memOpenKinds_gap hW hWd ha64 hB hI
          ⟨fun va cmp op acc h => r.1 va cmp op acc h.1, fun va acc h => r.2.1 va acc h.1,
           fun va acc tag h => r.2.2.1 va acc tag h.1, fun va acc hf h => r.2.2.2.1 va acc hf h.1,
           fun va v acc hf h => r.2.2.2.2.1 va v acc hf h.1, fun va v acc hf h =>
               r.2.2.2.2.2 va v acc hf h.1⟩)
        (sysCalls := fun op hC hNT hW hWd ha64 hI hQ =>
          sysCalls_gap op hC hNT hW hWd ha64 hI hQ.1 hQ.2.1.1.2
            (DcVa.dcByVa_sysLeafOK hW ha64 (dcLeavesResV2_proved hC).1) (DcVa.zva_sysLeafOK hC hW
                ha64 (dcLeavesResV2_proved hC).2.1 (dcLeavesResV2_proved hC).2.2))
        (sysCallsT := fun f o hC hI h =>
            sysCallsT_of_writePState writePStateRes_proved f o hC hI h.1)
        (sysRegCallsT := sysRegCallsT357_of_closedPt sysRegDispatchClosedPt357_proved)
        (userSysOtherCalls := fun op hC hne hnt hW _ ha64 _ _ hI _ =>
          userSysOtherCalls_gap op hne hnt hI (DcVa.zva_sysLeafOK hC hW ha64 (dcLeavesResV2_proved
              hC).2.1 (dcLeavesResV2_proved hC).2.2))
        (userSysCallsT := fun op hC hTerm hW hWd ha64 hB hCfg hT hI hEsb hQ => by
          by_cases hE : op = .hint .SystemHintOp_ESB
          · subst hE; obtain ⟨hA, hV, hInt⟩ := hEsb rfl; exact hintEsbCall_runOK2 hI hCfg hA hV hInt
          · exact userSysCallsT_gap op hC hTerm hW hWd ha64 hB hCfg hT hI hQ.1
              (fun f o hQ' => sysCallsT_of_writePState writePStateRes_proved f o hC hI hQ') (fun
                  h => absurd h hE))
        (debugCalls := fun op _ hW hWd ha64 hI h => debugCalls_gap op hW hWd ha64 hI h.1)
        (failDsbTransaction := fun hC hI hQ => failDsbTransaction_gap hC hI hQ.1)
        (otherCalls := fun hC hW hWd ha64 hI hT =>
          let r := otherCalls_gap hC hW hWd ha64 hI hT
          ⟨fun op h => r.1 op h.1, fun op h => r.2.1 op h.1, fun q h => r.2.2.1 q h.1, fun d h =>
              r.2.2.2 d h.1⟩)
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3PartTakenScoped357CfgW:41
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
set_option autoImplicit false
private theorem landScopeQ357_of_S : ∀ {α : Type} {u : IsaWitness.Std.State} {c : Call α} (hcfg :
    CfgScope u)
    (h : LandScopeQ357S u c), LandScopeQ357 u c :=
  IsaWitness.Cycle.Proof.S3V2Top.Leaves.landScopeQ357_of_S
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3PartTakenScoped357CfgW:50
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
set_option autoImplicit false
private theorem writePO_absurdV2 : ∀ {u : IsaWitness.Std.State} {va : BitVec 64} {n : Nat} {acc :
    AccessDescriptor} {pair : Bool}
    {hi : Bool} {v : BitVec (n * 8)}
    (hQ : WithWriteV2 @PartTakenQ Mem.security0 Mem.tmeFlag u (.mem (.writePO va n acc pair hi v))),
        False :=
  IsaWitness.Cycle.Proof.S3V2Top.Leaves.writePO_absurdV2
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3PartTaken:154
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem.Store.Atomic IsaWitness.Std.Mem.ExclusiveMonitor IsaWitness.Std.Forms.Branch
set_option autoImplicit false
private theorem excTakenDone_of_insert_see : ∀ {ws : List Loc}
    (hWd : (execWritesFp ws).Pairwise Exception.Disj) {sX tE : IsaWitness.Std.State}
    (h : ExcTakenDone (execWritesFp ws) sX tE), ExcTakenDone (ws ++ [.bInt .SEE]) sX tE :=
  IsaWitness.Cycle.Proof.S3V2Top.Leaves.excTakenDone_of_insert_see
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3PartTakenBridge:89
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.UserView.LocAlg
set_option autoImplicit false
private theorem exceptionOutcomeTaken_mono : ∀ {E E' : Footprint} (hE : E ⊆ E') {cls :
    ExceptionClass} {s t : State}, ExceptionOutcomeTaken E cls s t → ExceptionOutcomeTaken E' cls s
    t :=
  IsaWitness.Cycle.Proof.S3V2Top.Leaves.exceptionOutcomeTaken_mono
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
private theorem cycleExecReady_iff : ∀ (s : State), CycleExecReady s ↔ StepReady s ∧ NonSecureCycle
    s.regs :=
  IsaWitness.Cycle.Proof.S3V2Top.Leaves.cycleExecReady_iff
end IsaWitness.Std.UserView

-- v10 IsaWitness.Std.Cycle.Proof.S3PartTakenScopedCfgW:110
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem.Store.Atomic IsaWitness.Std.Mem.ExclusiveMonitor IsaWitness.Std.Forms.Branch
set_option autoImplicit false
variable {canon : InventoryWitnesses} [IsaWitness.Cycle.Proof.S3V2Top.Facts canon]
theorem s3_partTaken_of_gaps2_scopedCfgW {Q P S : ∀ {α : Type}, IsaWitness.Std.State → Call α →
    Prop}
    -- **Gap 1a (Census — `ct-1` `S3Census` & open census forms)**: per-form `Writes ⊆ s3DataLocs`,
    -- `WriteFpOK`/`Pairwise Disj` on `writes.insert SEE`, `ViewQuiet entryReadLocs`, `Raises`,
    -- and `CallArgs Q`.
    (census : ∀ (inv : InventoryWitnesses) (s : IsaWitness.Std.State) (c : Translate.Cfg)
      (acc : AccessDescriptor), S3HypFullG canon inv s c acc → PartTakenInventoryCensus2 Q inv)
    -- **Gap 1b (draw safety, per program: `Prog.DrawsSafe`, the corrected `prog_runOK_execInv`
    -- premise)**.
    -- **Scope link (decision 159.3)**: the census condition together with the run scope gives the
    -- gap condition.
    (hP : ∀ {α : Type} (u : IsaWitness.Std.State) (c : Call α), CfgScope u → Q u c → S u c → P u c)
    (drawsSafe : ∀ (inv : InventoryWitnesses) (s : IsaWitness.Std.State) (c : Translate.Cfg)
      (acc : AccessDescriptor), S3HypFullG canon inv s c acc → ∀ (f : Form) (w : FormWitness f), inv
          f = some w →
      ∀ (real : Type) [SailReal real] [SailReal.Laws real] (cs : Case w.spec.Fields), cs ∈
          w.spec.cases →
        ∀ fields, (cs.prog real fields).DrawsSafe)
    -- **Gap 1c (SEE-retry `ExecInvW` preservation)**: a shadowing form that raises `Error_See` from
    -- `sX`
    -- to `sExec` preserves `ExecInv` and modifies only `Register.SEE` (proved for all 3 shadowing
    -- families
    -- in `S3SeeRetry`).
    (seeRetryInv : ∀ {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
      {s0 : IsaWitness.Std.State} {c0' : Translate.Cfg} {acc0 : AccessDescriptor}
      {w : BitVec 32} {sX sExec : IsaWitness.Std.State} {d0 : DecodedForm inv}
      {c0 : Case d0.witness.spec.Fields} {e : exception},
      S3HypFullG canon inv s0 c0' acc0 → classify inv w = some d0 → c0 ∈ d0.witness.spec.cases →
          c0.ctx.Holds sX.regs →
      (c0.prog real d0.fields).run sX = .error (.User e) sExec → IsSEE e = true →
      ExecInv sX sX → ExecInvW [.bInt .SEE] sX sExec)
    -- **Gap 3 (`Exc` call arguments — Q-side `ExcArgsOK` + EL3 disjuncts; all 10 `Exc` constructors
    -- wired)**.
    (excArgs : ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (e : Exc),
      ExecInvW W sX u → P u (.exc e) → ExcCallPremise u e ∨ EL3TrapCallR u e)
    -- **Gap 3b (EL3 synchronous trap calls — `EL3TrapCallR` = `S3El3Traps.EL3TrapCall` ∨
    -- `EL3RouteTrap` (userSys FP,
    -- WFx); provable under signed `el = 3#2`; also handed to the `userSys` / `sys` terminal gaps as
    -- `EL3TrapsAt`)**.
    (el3Traps : ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (e : Exc),
      (GapCtx canon) W sX →
      WriteFpOK W → W.Pairwise Exception.Disj → sX.regs.PSTATE.nRW = 0#1 → ExecInvW W sX u →
      EL3TrapCallR u e → RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) ((Call.exc e).run u))
    -- **Gap 4 (`Mem.Call.read`/`readP` call arguments)**.
    (memReadArgs : ∀ {W : Footprint} {sX u : IsaWitness.Std.State},
      (GapCtx canon) W sX →
      DataMemoryBacked sX → ExecInvW W sX u →
      (∀ va n acc, P u (.mem (.read va n acc)) → MemReadPremise u va n acc) ∧
      (∀ va n acc pair, P u (.mem (.readP va n acc pair)) → MemReadPPremise u va n acc pair))
    -- **Gap 5 (`Mem.Call.write`/`writeP`/`writePO` call arguments & `StorePost` tags)**.
    (memStoreArgs : ∀ {W : Footprint} {sX u : IsaWitness.Std.State},
      (GapCtx canon) W sX → WriteFpOK W → sX.regs.PSTATE.nRW = 0#1 →
      DataMemoryBacked sX → ExecInvW W sX u →
      (∀ va n acc v, P u (.mem (.write va n acc v)) → RunOK2 (ExecInvW W sX) (ExecW sX)
          (ExcTakenDone W sX) (Mem_set va n acc v u)) ∧
      (∀ va n acc pair v, P u (.mem (.writeP va n acc pair v)) → MemWritePPremise u va n acc pair v)
          ∧
      (∀ va n acc pair hi v, P u (.mem (.writePO va n acc pair hi v)) → MemWritePOPremise u va n acc
          pair hi v))
    -- **Gap 6 (`Mem.Call.atomic` call arguments & tags)**.
    (memAtomicArgs : ∀ {W : Footprint} {sX u : IsaWitness.Std.State} {k : Nat}
      (va : BitVec 64) (cmp op : BitVec k) (acc : AccessDescriptor),
      (GapCtx canon) W sX →
      DataMemoryBacked sX → ExecInvW W sX u → P u (.mem (.atomic va cmp op acc)) →
        MemAtomicPremise u va cmp op acc)
    -- **Gap 7 (`Mem.Call.setExclusive`/`exclusivePass` call arguments & `__ExclusiveMonitorSet ∈
    -- W`)**.
    (memExclusiveArgs : ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (va : BitVec 64) (size :
        Int),
      (GapCtx canon) W sX →
      W.Pairwise Exception.Disj → DataMemoryBacked sX → Mem.Store.MemPremises sX → ExecInvW W sX u →
      (Loc.bBool .__ExclusiveMonitorSet ∈ W → P u (.mem (.setExclusive va size)) →
        MemSetExclusivePremise W u va size) ∧
      (P u (.mem (.exclusivePass va size)) → MemExclusivePassPremise u va size))
    -- **Gap 8 (`Mem.Call.gcsPush`/`gcsPop` guard: `gcsPushAt u.regs = true`, contradicted by
    -- `S3GcsUnreachable`)**.
    (memGcsGuard : ∀ {W : Footprint} {sX u : IsaWitness.Std.State},
      ExecInvW W sX u →
      (∀ v, P u (.mem (.gcsPush v)) → gcsPushAt u.regs = true) ∧
      (∀ v kind, P u (.mem (.gcsPop v kind)) → gcsPushAt u.regs = true))
    -- **Gap 9 (Open `Mem.Call` kinds — RCW/MTE tags vacuous via Q; LS64 unreachable via `ls64Out` +
    -- census field 7)**.
    (memOpenKinds : ∀ {W : Footprint} {sX u : IsaWitness.Std.State},
      (GapCtx canon) W sX →
      WriteFpOK W → W.Pairwise Exception.Disj → sX.regs.PSTATE.nRW = 0#1 → DataMemoryBacked sX →
      ExecInvW W sX u →
      (∀ {k : Nat} (va : BitVec 64) (cmp op : BitVec k) (acc : AccessDescriptor),
        P u (.mem (.atomicRCW va cmp op acc)) →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.mem (.atomicRCW va cmp op
            acc)).run u)) ∧
      (∀ va acc, P u (.mem (.tagRead va acc)) →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.mem (.tagRead va acc)).run u)) ∧
      (∀ va acc tag, P u (.mem (.tagWrite va acc tag)) →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.mem (.tagWrite va acc tag)).run
            u)) ∧
      (∀ va acc, featureAt u.regs .FEAT_LS64 = false → P u (.mem (.load64B va acc)) →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.mem (.load64B va acc)).run u)) ∧
      (∀ va v acc, featureAt u.regs .FEAT_LS64 = false → P u (.mem (.store64B va v acc)) →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.mem (.store64B va v acc)).run u))
            ∧
      (∀ va v acc, featureAt u.regs .FEAT_LS64_V = false ∧ featureAt u.regs .FEAT_LS64_ACCDATA =
          false →
        P u (.mem (.store64BRet va v acc)) →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.mem (.store64BRet va v acc)).run
            u)))
    -- **Gap 10 (`UserSysOp.timedWait`; decision 147: the EL3 `TWE`/`TWI` trap is an allowed outcome
    -- (`S3TimedWaitEl3`, decision 111 option B), so only `waitStateLocs ⊆ W` is left)**.
    -- **Gap 11 (non-terminal `Call.sys`: `accessCheck`, `instr`, `instrR`, `instr128`, `read128`,
    -- `write128`; strong
    -- shape)**.
    (sysCalls : ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (op : SysOp), (GapCtx canon) W sX →
        ¬ PartTakenTerm (Call.sys op) →
      WriteFpOK W → W.Pairwise Exception.Disj → sX.regs.PSTATE.nRW = 0#1 → ExecInvW W sX u →
      P u (.sys op) →
      RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.sys op).run u))
    -- **Gap 11T (`Call.sys (.writePState ..)`, the form's last call — terminal shape via
    -- `prog_runOK_execInvTS`;
    -- burn-5 `SysGen.sys_writePState_runOK2`)**: a PSTATE write changes entry reads, so only `ExecW
    -- sX` holds after it.
    (sysCallsT : ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (field : PSTATEField) (operand :
        BitVec 4),
      (GapCtx canon) W sX →
      ExecInvW W sX u → P u (.sys (.writePState field operand)) →
      RunOK2 (ExecW sX) (ExecW sX) (CallTaken W sX) ((Call.sys (.writePState field operand)).run u))
    -- **Gap 11R (generic `Call.sys (.read ..)` / `(.write ..)` as the form's last call — terminal
    -- shape; pipeline's
    -- per-register `Pt` lemmas)**.
    (sysRegCallsT : ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (op : SysOp), (GapCtx canon) W
        sX → PartTakenTerm (Call.sys op) →
      (∀ f o, op ≠ .writePState f o) →
      WriteFpOK W → W.Pairwise Exception.Disj → sX.regs.PSTATE.nRW = 0#1 → DataMemoryBacked sX →
      UserView.CycleInterruptEntryConfig u.regs → EL3TrapsAt W sX → ExecInvW W sX u → P u (.sys op)
          →
      RunOK2 (ExecW sX) (ExecW sX) (CallTaken W sX) ((Call.sys op).run u))
    -- **Gap 12 (Non-`timedWait`, non-terminal `Call.userSys`: `dcZva`; strong shape)**.
    (userSysOtherCalls : ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (op : UserSysOp),
      (GapCtx canon) W sX →
      (∀ tw, op ≠ .timedWait tw) → ¬ PartTakenTerm (Call.userSys op) →
      WriteFpOK W → W.Pairwise Exception.Disj → sX.regs.PSTATE.nRW = 0#1 → DataMemoryBacked sX →
      UserView.CycleInterruptEntryConfig u.regs →
      ExecInvW W sX u → P u (.userSys op) →
      RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.userSys op).run u))
    -- **Gap 12T (terminal `Call.userSys`: `read`, `write`, `msrImm`, `keyed`, `hint` as the form's
    -- last call;
    -- `S3UserSysReg` / `S3UserSysHint`'s `Pt` shape, boss bdbf). The interrupt-entry configuration
    -- (`S3HypFullG canon.intCfg`,
    -- features constant) is threaded in for ESB (boss c64d); a plain WFE / WFI gets its
    -- `HintWaitPremise` (boss fdef)**.
    (userSysCallsT : ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (op : UserSysOp),
      (GapCtx canon) W sX →
      PartTakenTerm (Call.userSys op) →
      WriteFpOK W → W.Pairwise Exception.Disj → sX.regs.PSTATE.nRW = 0#1 → DataMemoryBacked sX →
      UserView.CycleInterruptEntryConfig u.regs →
      EL3TrapsAt W sX → ExecInvW W sX u → (op = .hint .SystemHintOp_ESB → EsbCallFacts u.regs) → P u
          (.userSys op) →
      RunOK2 (ExecW sX) (ExecW sX) (CallTaken W sX) ((Call.userSys op).run u))
    -- **Gap 13 (`Call.debug` — rows 9–10)**.
    (debugCalls : ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (op : DebugOp),
      (GapCtx canon) W sX →
      WriteFpOK W → W.Pairwise Exception.Disj → sX.regs.PSTATE.nRW = 0#1 → ExecInvW W sX u →
      P u (.debug op) →
      RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.debug op).run u))
    -- **Gap 14 (`Call.failDsbTransaction` — rows 11–12, unreachable under `FEAT_TME = false`)**.
    (failDsbTransaction : ∀ {W : Footprint} {sX u : IsaWitness.Std.State},
      (GapCtx canon) W sX →
      ExecInvW W sX u → P u .failDsbTransaction →
      RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) (Call.failDsbTransaction.run u))
    -- **Gap 15 (Remaining non-exc call classes: `profile`, `pac`, `query`, `defect`)**.
    (otherCalls : ∀ {W : Footprint} {sX u : IsaWitness.Std.State},
      (GapCtx canon) W sX →
      WriteFpOK W → W.Pairwise Exception.Disj → sX.regs.PSTATE.nRW = 0#1 → ExecInvW W sX u →
      EL3TrapsAt W sX →
      (∀ op, P u (.profile op) → (∀ l ∈ CycleAmbient.tail, l ∈ W) →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.profile op).run u)) ∧
      (∀ op, P u (.pac op) → Loc.field .RC ∈ W →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.pac op).run u)) ∧
      (∀ {α : Type} (q : RegQuery α), P u (.query q) → LdstKit.BigEnd.bigEndPre u.regs → q.pre
          u.regs) ∧
      (∀ d, P u (.defect d) →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.defect d).run u))) :
    (PartTakenScopedByCfg canon) S := by
  intro real _ _ inv s c acc H hCfg sF sX sExec drawn w d cs hReach hExecF hScope tE hRun hNeEl0
  have hEsbR := esbRunR_callArgs H hReach hExecF
  obtain ⟨hcs, _, hExecArm⟩ := hExecF
  have hInv : inv d.form = some d.witness := d.inInv
  obtain ⟨⟨hSets, _, hDedup, hWriteDisj, hNodup⟩, hViewQuiet, hRaisesAllowed, hCallArgs, hLs64Calls⟩
      :=
    census inv s c acc H d.form d.witness hInv
  obtain ⟨hExec, hBacked, ha64, hFIX⟩ := reachExec_execInv H hReach
  -- (e1) readiness at decode (`s3_partReadyExec`) gives the memory configuration at `sX`.
  have hMemX : Mem.Store.MemPremises sX := hExecArm.elim
    (fun h => (s3_partReadyExec inv s c acc H sF sX drawn w d hReach h.1).2.2.2)
    (fun ⟨d0, _, _, hcl, _⟩ => (s3_partReadyExec inv s c acc H sF sX drawn w d0 hReach hcl).2.2.2)
  have hFeatS : ∀ f, featureAt sX.regs f = featureAt s.regs f := fun f =>
      by simp only [featureAt, hFIX]
  have hIntU : ∀ {W : Footprint} {u : IsaWitness.Std.State}, ExecInvW W sX u →
      UserView.CycleInterruptEntryConfig u.regs := fun hI =>
    ⟨hI.1.1.2.1.1.1, ((execInvW_featureAt_eq hI _).trans (hFeatS _)).trans H.intCfg.2.1,
        hI.1.1.2.1.1.2.1,
      ((execInvW_featureAt_eq hI _).trans (hFeatS _)).trans H.intCfg.2.2.2⟩
  have hLs64Off : d.form ∈ ls64Forms → featureAt sX.regs .FEAT_LS64 = false := by
    intro hMem
    cases hF : featureAt sX.regs .FEAT_LS64 with
    | false => rfl
    | true =>
      have hFs : featureAt s.regs .FEAT_LS64 = true := by
        simpa only [featureAt, hFIX] using hF
      have hNone := H.ls64Out hFs d.form hMem
      rw [hInv] at hNone
      cases hNone
  let W' : Footprint := execWritesFp (censusWritesNC d.witness ++ callWrites
      d.witness.effects.calls)
  have hWriteDisj : W'.Pairwise Exception.Disj := hWriteDisj
  have hWriteFpOK : WriteFpOK W' := ⟨hDedup, hWriteDisj, hNodup⟩
  -- l6-2's `(GapCtx canon)` at the census footprint: the run reaches `sX` from an `S3HypFullG
  -- canon` start, and `W'` has gap shape
  have hCtx : (GapCtx canon) W' sX :=
    gapCtx_of_run H hReach (censusWritesNC d.witness) d.witness.effects.calls (fun l hl =>
        censusWritesNC_gap hl)
  -- D363: the configuration at every call state, from the actual start's `CfgScope s`.
  have hCfgU : ∀ {u : IsaWitness.Std.State}, ExecInvW W' sX u → CfgScope u := fun hI =>
    cfgScope_of_gap hCtx hI (cfgScope_sX H.toS3HypG hReach hFeatS hCfg)
  have hEL3 : EL3TrapsAt W' sX := fun _ e hIt h => el3Traps e hCtx hWriteFpOK hWriteDisj ha64 hIt h
  have hStart : ExecInvW W' sX sExec := by
    rcases hExecArm with ⟨_, hEq⟩ | ⟨d0, c0, e0, hcl0, hc0, hctx0, hrun0, hsee0, _, _⟩
    · rw [hEq]; exact ⟨hExec, Exception.restore_self W' sX.regs⟩
    · have hSeeInv : ExecInvW [.bInt .SEE] sX sExec :=
        seeRetryInv H hcl0 hc0 hctx0 hrun0 hsee0 hExec
      refine ⟨hSeeInv.1, ?_⟩
      have hPerm : W'.Perm (.bInt .SEE :: W'.erase (.bInt .SEE)) :=
        List.perm_cons_erase (see_mem_execWritesFp _)
      rw [Exception.restore_perm hPerm hWriteDisj]
      change Footprint.restore ([Loc.bInt .SEE] ++ W'.erase (.bInt .SEE)) sX.regs sExec.regs =
          sX.regs
      rw [Exception.restore_append, hSeeInv.2, Exception.restore_self]
  have hRunOK : RunOK (ExecW sX) (fun t => t.regs.PSTATE.EL ≠ 0#2 → ExcTakenDone W' sX t)
      ((cs.prog real d.fields).run sExec) :=
    prog_runOK_execInvTS_sets (Term := PartTakenTerm) sX W' hWriteDisj
      (fun c u hk hI hQ hNT =>
        runOK2_weaken_taken (E2 := fun t => t.regs.PSTATE.EL ≠ 0#2 → ExcTakenDone W' sX t)
          (fun _ h hne => h.elim id fun h0 => absurd h0.2 hne) <|
        call_runOK2_of_gaps_writeV2 hWriteFpOK hWriteDisj ha64 hBacked c hk hI (hP u c (hCfgU hI)
            hQ.1.1 hQ.1.2) hNT
          (fun e h => excArgs e hI h)
          (fun e h => el3Traps e hCtx hWriteFpOK hWriteDisj ha64 hI h)
          (memReadArgs hCtx hBacked hI)
          (memStoreArgs hCtx hWriteFpOK ha64 hBacked hI)
          (fun va cmp op acc h => memAtomicArgs va cmp op acc hCtx hBacked hI h)
          (fun va sz => ⟨fun hk hq => (memExclusiveArgs va sz hCtx hWriteDisj hBacked hMemX hI).1
              (mem_execWritesFp_of_mem (List.mem_append_right _ (monitor_mem_callWrites hk))) hq,
            (memExclusiveArgs va sz hCtx hWriteDisj hBacked hMemX hI).2⟩)
          (memGcsGuard hI)
          (let hOpen := memOpenKinds hCtx hWriteFpOK hWriteDisj ha64 hBacked hI
           ⟨hOpen.1, hOpen.2.1, hOpen.2.2.1,
            fun va acc hkc => hOpen.2.2.2.1 va acc
              ((execInvW_featureAt_eq hI .FEAT_LS64).trans
                (hLs64Off (hLs64Calls .load64B (by simp) hkc))),
            fun va v acc hkc => hOpen.2.2.2.2.1 va v acc
              ((execInvW_featureAt_eq hI .FEAT_LS64).trans
                (hLs64Off (hLs64Calls .store64B (by simp) hkc))),
            fun va v acc hkc => hOpen.2.2.2.2.2 va v acc (by
              -- decision 15 (`ls64Dep`) at `s`, transported to `u`: LS64 off forces LS64_V/ACCDATA
              -- off.
              have hUS : ∀ f, featureAt _ f = featureAt s.regs f := fun f =>
                (execInvW_featureAt_eq hI f).trans (hFeatS f)
              have hs : featureAt s.regs .FEAT_LS64 = false :=
                (hFeatS _).symm.trans (hLs64Off (hLs64Calls .store64BRet (by simp) hkc))
              refine ⟨(hUS _).trans ?_, (hUS _).trans ?_⟩
              · cases h : featureAt s.regs .FEAT_LS64_V with
                | false => rfl
                | true => exact absurd (H.ls64Dep (Or.inl h)) (by rw [hs]; decide)
              · cases h : featureAt s.regs .FEAT_LS64_ACCDATA with
                | false => rfl
                | true => exact absurd (H.ls64Dep (Or.inr h)) (by rw [hs]; decide))⟩)
          (fun tw hk _ => timedWait_runOK2_el3 hWriteFpOK hWriteDisj
            (fun _ hl => mem_execWritesFp_of_mem (List.mem_append_right _ (waitState_mem_callWrites
                           hk hl))) ha64 hI hEL3 tw)
          (fun op hne h => sysCalls op hCtx hne hWriteFpOK hWriteDisj ha64 hI h)
          (fun op hne hnt h =>
              userSysOtherCalls op hCtx hne hnt hWriteFpOK hWriteDisj ha64 hBacked (hIntU hI) hI h)
          (fun op h => debugCalls op hCtx hWriteFpOK hWriteDisj ha64 hI h)
          (failDsbTransaction hCtx hI)
          (let hO := otherCalls hCtx hWriteFpOK hWriteDisj ha64 hI hEL3
           ⟨fun op hk hq => hO.1 op hq
              (fun l hl =>
                  mem_execWritesFp_of_mem (List.mem_append_right _ (profile_mem_callWrites hk hl))),
            fun op hk hq => hO.2.1 op hq
              (mem_execWritesFp_of_mem (List.mem_append_right _ (rc_mem_callWrites hk))), hO.2.2⟩))
      (fun c u _ hI hQ hT =>
        runOK2_weaken_taken (E2 := fun t => t.regs.PSTATE.EL ≠ 0#2 → ExcTakenDone W' sX t)
          (fun _ h hne => h.elim id fun h0 => absurd h0.2 hne) <|
        callT_runOK2_of_gaps c (Q := fun u c => P u c ∧ _) ⟨hP u c (hCfgU hI) hQ.1.1 hQ.1.2, hQ.2⟩
            hT (fun f o h => sysCallsT f o hCtx hI h.1)
          (fun op ht hne h =>
              sysRegCallsT op hCtx ht hne hWriteFpOK hWriteDisj ha64 hBacked (hIntU hI) hEL3 hI h.1)
          (fun op ht h => userSysCallsT op hCtx ht hWriteFpOK hWriteDisj ha64 hBacked (hIntU hI)
                            hEL3 hI (esbFacts_of_runR hI h.2) h.1))
      (fun e u hrk hI => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrk
        rcases hrk with hU | hS | hT | hP
        · exact raiseOK2_untaken (fun _ h => h.1.1) e u (by simp [hU]) hI
        · exact raiseOK2_untaken (fun _ h => h.1.1) e u (by simp [hS]) hI
        · have he : e = .Error_ExceptionTaken () := by cases e <;> simp [RaiseKind.of] at hT; rfl
          subst he
          unfold RunOK2
          refine ⟨by simp [AllowedExc, IsExceptionTaken], ?_⟩
          simp only [IsExceptionTaken, ↓reduceIte]
          exact fun hne => absurd ((cycleExecReady_iff u).1 hI.1.1.1).1.user.el0 hne
        · exact raiseOK2_untaken (fun _ h => h.1.1) e u (by simp [hP]) hI)
      (cs.prog real d.fields)
      (hViewQuiet real cs hcs d.fields)
      (hSets real cs hcs d.fields)
      (d.witness.effects.calls_ok cs hcs real d.fields)
      (hRaisesAllowed real cs hcs d.fields)
      (drawsSafe inv s c acc H d.form d.witness hInv real cs hcs d.fields)
      (Prog.CallArgs.and (Prog.CallArgs.and (hCallArgs real cs hcs d.fields) hScope) hEsbR)
      sExec hStart
  rw [hRun] at hRunOK
  have hDoneW' : ExcTakenDone W' sX tE := by
    have h := (by simpa [RunOK, IsExceptionTaken] using hRunOK.2 : tE.regs.PSTATE.EL ≠ 0#2 →
                    ExcTakenDone W' sX tE)
    exact h hNeEl0
  obtain ⟨cls, hout, t, hsync, hedscr⟩ := excTakenDone_of_insert_see hWriteDisj hDoneW'
  -- decision 112: the census footprint drops census writes that are call writes; widen back by
  -- monotonicity
  refine ⟨t, cls, exceptionOutcomeTaken_mono (fun x hx => ?_) hout, hsync, hedscr⟩
  rw [← censusWrites_eq_taken]
  simp only [List.mem_append, censusWritesNC, List.mem_filter] at hx ⊢
  rcases hx with (⟨h, -⟩ | h) | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr h
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3PartTakenScoped357CfgW:57
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
set_option autoImplicit false
variable {canon : InventoryWitnesses} [IsaWitness.Cycle.Proof.S3V2Top.Facts canon]
/-- **The land chain, D363 + B3 (conditional on census, draw safety, `DcLeavesResV2`).** -/
theorem s3_partTaken_final_scoped357CfgW
    (census : ∀ (inv : InventoryWitnesses) (s : IsaWitness.Std.State) (c : Translate.Cfg)
      (acc : AccessDescriptor), S3HypFullG canon inv s c acc → PartTakenInventoryCensus2
          @CensusEncQV2 inv)
    (drawsSafe : ∀ (inv : InventoryWitnesses) (s : IsaWitness.Std.State) (c : Translate.Cfg)
      (acc : AccessDescriptor), S3HypFullG canon inv s c acc → ∀ (f : Form) (w : FormWitness f), inv
          f = some w →
      ∀ (real : Type) [SailReal real] [SailReal.Laws real] (cs : Case w.spec.Fields), cs ∈
          w.spec.cases →
        ∀ fields, (cs.prog real fields).DrawsSafe)
    (dcRes : (DcLeavesResV2 canon)) :
    (PartTakenScopedByCfg canon) @LandScopeQ357S :=
    s3_partTaken_of_gaps2_scopedCfgW (Q := @CensusEncQV2) (S := @LandScopeQ357S)
        (P := fun u c => WithWriteV2 @PartTakenQ Mem.security0 Mem.tmeFlag u c ∧ LandScopeQImp u c ∧
                           PmxevReadQ c)
        (census := census) (drawsSafe := drawsSafe) (hP := fun u c hcfg h1 h2 =>
            ⟨h1.1 (noDefect_of_callScope u c h2.1.1), landScopeQImp_of u c (landScopeQ357_of_S hcfg
            h2).1 h1.2, h2.2⟩)
        (seeRetryInv := fun H hcl hc0 hctx hrun hsee hEI =>
          S3SeeRetryFinal.seeRetryInv_of_link H.invCanon (drawsSafe _ _ _ _ H) hcl hc0 hctx hrun
              hsee hEI)
        (excArgs := fun e hI h => excArgs_gap e hI h.1)
        (el3Traps := fun e hC hW hWd ha64 hI h => el3Traps_of_gapFp e hC.foot hW hWd ha64 hI h)
        (memReadArgs := fun hC hB hI => by
          obtain ⟨_, _, _, _, _, _, _, H, hReach⟩ := hC.reach
          have hM := memPremises_reachExec H hReach H.memCfg
          exact ⟨fun va n acc hQ =>
              memReadPremise_of_readQ_any hB hM hI (readQ_of (va := va) (n := n) (acc := acc) hQ.1),
            fun va n acc pair hQ => memReadPPremise_of_readPQ_any hB hM hI (readPQ_of (va := va) (n
                                      := n) (acc := acc) (pair := pair) hQ.1)⟩)
        (memStoreArgs := fun hC hW ha64 hB hI => by
          obtain ⟨_, _, _, _, _, _, _, H, hReach⟩ := hC.reach
          have hM := memPremises_reachExec H hReach H.memCfg
          exact ⟨fun va n acc v hQ => memWrite_runOK2_of_writeV2 (va := va) (n := n) (acc := acc) (v
                                        := v) hW ha64 hB hM hI hQ.1,
            fun va n acc pair v hQ =>
                memWritePPremise_of_writePQ_any hW ha64 hB hM hI v (writePQ_of (va := va) (n := n)
                (acc := acc) (pair := pair) (v := v) hI hQ.1),
            fun _ _ _ _ _ _ hQ => (writePO_absurdV2 hQ.1).elim⟩)
        (memAtomicArgs := fun va cmp op acc hC hB hI hQ => by
          obtain ⟨_, _, _, _, _, _, _, H, hReach⟩ := hC.reach
          exact memAtomicArgs_of_gapCtx va cmp op acc H hReach H.noMteStoreOnly hB hI hQ.1)
        (memExclusiveArgs := fun va size _ hWd hB hM hI =>
          ⟨fun hW h => (memExclusiveArgs_gap va size hWd hB hM hI).1 hW h.1,
           fun h => (memExclusiveArgs_gap va size hWd hB hM hI).2 h.1⟩)
        (memGcsGuard := fun hI =>
            ⟨fun v h => (memGcsGuard_gap hI).1 v h.1, fun v k h => (memGcsGuard_gap hI).2 v k h.1⟩)
        (memOpenKinds := fun _ hW hWd ha64 hB hI =>
          let r := memOpenKinds_gap hW hWd ha64 hB hI
          ⟨fun va cmp op acc h => r.1 va cmp op acc h.1, fun va acc h => r.2.1 va acc h.1,
           fun va acc tag h => r.2.2.1 va acc tag h.1, fun va acc hf h => r.2.2.2.1 va acc hf h.1,
           fun va v acc hf h => r.2.2.2.2.1 va v acc hf h.1, fun va v acc hf h =>
               r.2.2.2.2.2 va v acc hf h.1⟩)
        (sysCalls := fun op hC hNT hW hWd ha64 hI hQ =>
          sysCalls_gap op hC hNT hW hWd ha64 hI hQ.1 hQ.2.1.1.2
            (DcVa.dcByVa_sysLeafOK hW ha64 (dcRes hC).1) (DcVa.zva_sysLeafOK hC hW ha64 (dcRes
                hC).2.1 (dcRes hC).2.2))
        (sysCallsT := fun f o hC hI h =>
            sysCallsT_of_writePState writePStateRes_proved f o hC hI h.1)
        (sysRegCallsT := sysRegCallsT357_of_closedPt sysRegDispatchClosedPt357_proved)
        (userSysOtherCalls := fun op hC hne hnt hW _ ha64 _ _ hI _ =>
          userSysOtherCalls_gap op hne hnt hI (DcVa.zva_sysLeafOK hC hW ha64 (dcRes hC).2.1 (dcRes
              hC).2.2))
        (userSysCallsT := fun op hC hTerm hW hWd ha64 hB hCfg hT hI hEsb hQ => by
          by_cases hE : op = .hint .SystemHintOp_ESB
          · subst hE; obtain ⟨hA, hV, hInt⟩ := hEsb rfl; exact hintEsbCall_runOK2 hI hCfg hA hV hInt
          · exact userSysCallsT_gap op hC hTerm hW hWd ha64 hB hCfg hT hI hQ.1
              (fun f o hQ' => sysCallsT_of_writePState writePStateRes_proved f o hC hI hQ') (fun
                  h => absurd h hE))
        (debugCalls := fun op _ hW hWd ha64 hI h => debugCalls_gap op hW hWd ha64 hI h.1)
        (failDsbTransaction := fun hC hI hQ => failDsbTransaction_gap hC hI hQ.1)
        (otherCalls := fun hC hW hWd ha64 hI hT =>
          let r := otherCalls_gap hC hW hWd ha64 hI hT
          ⟨fun op h => r.1 op h.1, fun op h => r.2.1 op h.1, fun q h => r.2.2.1 q h.1, fun d h =>
              r.2.2.2 d h.1⟩)
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3PartTakenBoundFinalV2:15
namespace IsaWitness.Std.Cycle.Proof
variable {canon : InventoryWitnesses} [IsaWitness.Cycle.Proof.S3V2Top.Facts canon]
/-- Input-free taken bound. The configuration applies at the actual start.
The program scope carries the structural exclusions, including D357. -/
theorem s3_partTaken_bound_finalV2 : (PartTakenScopedByCfg canon) @LandScopeQ357S :=
  s3_partTaken_final_scoped357CfgW S3PartTakenCensusV2.census_enc_v2
    S3PartTakenCensusV2.drawsSafe_s3_free dcLeavesResV2_proved
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3EarlyEnd:46
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
private theorem earlyEndDone_iff : ∀ (sMid : IsaWitness.Std.State), EarlyEndDone sMid ↔
      ∃ t : IsaWitness.Std.State,
        userEnd sMid = .ok () t ∧ EndOfInstructionPost sMid t ∧ t.regs.PSTATE.EL = 0#2 ∧ EdscrOk t
            :=
  IsaWitness.Cycle.Proof.S3V2Top.Leaves.earlyEndDone_iff
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3EarlyEnd:53
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
private theorem earlyEndDone_of_execW : ∀ {sX u : IsaWitness.Std.State} (h : ExecW sX u),
    u.regs.PSTATE.EL = 0#2 ∧ EarlyEndDone u :=
  IsaWitness.Cycle.Proof.S3V2Top.Leaves.earlyEndDone_of_execW
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3PartInterrupt:86
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
set_option autoImplicit false
variable {canon : InventoryWitnesses} [IsaWitness.Cycle.Proof.S3V2Top.Facts canon]
private theorem s3_partInterrupt : (PartInterrupt canon) :=
  IsaWitness.Cycle.Proof.S3V2Top.Facts.s3_partInterrupt (canon := canon)
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3PartMidRetire:59
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
variable {canon : InventoryWitnesses} [IsaWitness.Cycle.Proof.S3V2Top.Facts canon]
private theorem s3_partMid : (PartMid canon) :=
  IsaWitness.Cycle.Proof.S3V2Top.Facts.s3_partMid (canon := canon)
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3PartPrefixFetch:22
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
variable {canon : InventoryWitnesses} [IsaWitness.Cycle.Proof.S3V2Top.Facts canon]
private theorem s3_partPrefix : (PartPrefix canon) :=
  IsaWitness.Cycle.Proof.S3V2Top.Facts.s3_partPrefix (canon := canon)
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3PartPrefixFetch:29
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
variable {canon : InventoryWitnesses} [IsaWitness.Cycle.Proof.S3V2Top.Facts canon]
private theorem s3_partFetch : (PartFetch canon) :=
  IsaWitness.Cycle.Proof.S3V2Top.Facts.s3_partFetch (canon := canon)
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3Parts:51
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
private theorem classify_of_word : ∀ (inv : InventoryWitnesses) (w : BitVec 32) (hcl : classifyForm
    w ≠ none)
    (hwit : ∀ f, classifyForm w = some f → (inv f).isSome), ∃ d, classify inv w = some d :=
  IsaWitness.Cycle.Proof.S3V2Top.Leaves.classify_of_word
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3Parts:69
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
private theorem execHandler_taken : ∀ (drawn : __InstrEnc × BitVec 32) (tE : State), execHandler
    drawn.1 drawn.2 (.Error_ExceptionTaken ()) tE = .ok () tE :=
  IsaWitness.Cycle.Proof.S3V2Top.Leaves.execHandler_taken
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3Parts:75
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
private theorem topLevel_eq : ∀ (real : Type) [SailReal real] (s : State) (hoff : Debug.Off s),
    (__TopLevel (real := real) () : SailM Unit) s =
      (do let req ← cycleDraws; interruptCatch req (do
            resetCheck; (userBody (real := real) : SailM Unit))) s :=
  IsaWitness.Cycle.Proof.S3V2Top.Leaves.topLevel_eq
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3Parts:91
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
private theorem topLevel_of_body : ∀ (real : Type) [SailReal real] (s : State) (hoff : Debug.Off s)
    {req : InterruptReq} {s0 s1 s2 t : State} (hdraws : cycleDraws s = .ok req s0)
    (htpi : TakePendingInterrupts req s0 = .ok false s1) (hreset : resetCheck s1 = .ok () s2)
    (hb : (userBody (real := real) : SailM Unit) s2 = .ok () t), (__TopLevel (real := real) () :
        SailM Unit) s = .ok () t :=
  IsaWitness.Cycle.Proof.S3V2Top.Leaves.topLevel_of_body
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3Parts:100
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
private theorem userBody_err : ∀ (real : Type) [SailReal real] {s2 s3 tE tH t : State}
    {drawn : __InstrEnc × BitVec 32} {e : exception} (hpre : userPrefix s2 = .ok drawn s3)
    (hbody : (do
        let pc ← userFetchAddr
        let fetched ← (__FetchInstr pc : SailM (__InstrEnc × BitVec 32))
        userMid fetched.1 fetched.2
        (__DecodeExecute (real := real) fetched.1 fetched.2 : SailM Unit)
        (PMUEvent PMU_EVENT_INST_RETIRED : SailM Unit)) s3 = .error (.User e) tE)
    (hh : execHandler drawn.1 drawn.2 e tE = .ok () tH) (hend : userEnd tH = .ok () t), (userBody
        (real := real) : SailM Unit) s2 = .ok () t :=
  IsaWitness.Cycle.Proof.S3V2Top.Leaves.userBody_err
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3Parts:117
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
private theorem userBody_err_err : ∀ (real : Type) [SailReal real] {s2 s3 tE t : State}
    {drawn : __InstrEnc × BitVec 32} {e : exception} (hpre : userPrefix s2 = .ok drawn s3)
    (hbody : (do
        let pc ← userFetchAddr
        let fetched ← (__FetchInstr pc : SailM (__InstrEnc × BitVec 32))
        userMid fetched.1 fetched.2
        (__DecodeExecute (real := real) fetched.1 fetched.2 : SailM Unit)
        (PMUEvent PMU_EVENT_INST_RETIRED : SailM Unit)) s3 = .error (.User e) tE)
    (hh : execHandler drawn.1 drawn.2 e tE = .error (.User (.Error_ExceptionTaken ())) t), (userBody
        (real := real) : SailM Unit) s2 = .error (.User (.Error_ExceptionTaken ())) t :=
  IsaWitness.Cycle.Proof.S3V2Top.Leaves.userBody_err_err
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3Parts:134
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
private theorem topLevel_of_body_taken : ∀ (real : Type) [SailReal real] (s : State) (hoff :
    Debug.Off s)
    {req : InterruptReq} {s0 s1 s2 t : State} (hdraws : cycleDraws s = .ok req s0)
    (htpi : TakePendingInterrupts req s0 = .ok false s1) (hreset : resetCheck s1 = .ok () s2)
    (hb : (userBody (real := real) : SailM Unit) s2 = .error (.User (.Error_ExceptionTaken ())) t),
        (__TopLevel (real := real) () : SailM Unit) s = .ok () t :=
  IsaWitness.Cycle.Proof.S3V2Top.Leaves.topLevel_of_body_taken
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3Parts:144
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
private theorem userBody_ok : ∀ (real : Type) [SailReal real] {s2 s3 sP t : State}
    {drawn : __InstrEnc × BitVec 32} (hpre : userPrefix s2 = .ok drawn s3)
    (hbody : (do
        let pc ← userFetchAddr
        let fetched ← (__FetchInstr pc : SailM (__InstrEnc × BitVec 32))
        userMid fetched.1 fetched.2
        (__DecodeExecute (real := real) fetched.1 fetched.2 : SailM Unit)
        (PMUEvent PMU_EVENT_INST_RETIRED : SailM Unit)) s3 = .ok () sP)
    (hend : userEnd sP = .ok () t), (userBody (real := real) : SailM Unit) s2 = .ok () t :=
  IsaWitness.Cycle.Proof.S3V2Top.Leaves.userBody_ok
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3Parts:159
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
private theorem decodeExecute_retry_eq : ∀ (real : Type) [SailReal real] (w : BitVec 32)
    (sX s1 : State) (e : exception)
    (hnoHalt0 : Halted () sX = .ok false sX)
    (hfirst : (__DecodeA64 (real := real) (BitVec.toNat sX.regs._PC) w : SailM Unit) sX = .error
        (.User e) s1)
    (hsee : IsSEE e = true)
    (hnoHalt1 : Halted () s1 = .ok false s1), (__DecodeExecute (real := real) .__A64 w : SailM Unit)
        sX =
      (__DecodeA64 (real := real) (BitVec.toNat s1.regs._PC) w : SailM Unit) s1 :=
  IsaWitness.Cycle.Proof.S3V2Top.Leaves.decodeExecute_retry_eq
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3Parts:174
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
private theorem taken_of_kind : ∀ (e : exception)
    (hk : (IsSEE e || IsUNDEFINED e || IsUNPREDICTABLE e || IsExceptionTaken e) = true)
    (hs : IsSEE e = false) (hu : ¬ (IsUNDEFINED e || IsUNPREDICTABLE e) = true), e =
        .Error_ExceptionTaken () :=
  IsaWitness.Cycle.Proof.S3V2Top.Leaves.taken_of_kind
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
private theorem retire_of_ready : ∀ (sR : State) (hstep : StepReady sR) (hns : NonSecureCycle
    sR.regs)
    (hel0 : sR.regs.PSTATE.EL = 0#2)
    (henc : Register.__ThisInstrEnc.get sR.regs = .__A64)
    (hIT : Register.ShouldAdvanceIT.get sR.regs = false), ∃ sP t, (PMUEvent PMU_EVENT_INST_RETIRED :
        SailM Unit) sR = .ok () sP ∧ userEnd sP = .ok () t ∧
      EndOfInstructionPost sR t ∧ t.regs.PSTATE.EL = 0#2 ∧
      (Register._EDSCR.get t.regs).extractLsb' 0 6 ∈ ([1#6, 2#6] : List (BitVec 6)) :=
  IsaWitness.Cycle.Proof.S3V2Top.Leaves.retire_of_ready
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3RetryRunV2:29
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000
private theorem retryRun : ∀ (real : Type) [SailReal real] (drawn : __InstrEnc × BitVec 32)
    {sX u : State} {w : BitVec 32} (ha64 : sX.regs.PSTATE.nRW = 0#1) (h : ExecInvW [.bInt .SEE] sX
        u)
    (tail : RetryTailV2 real w u), ∃ e tE t, (__DecodeA64 (real := real) u.regs._PC.toNat w : SailM
        Unit) u = .error (.User e) tE ∧
      RetryEndV2 w drawn e sX tE t ∧ EdscrOk t ∧ RetryHandlerV2 drawn e tE t :=
  IsaWitness.Cycle.Proof.S3V2Top.Leaves.retryRun
end IsaWitness.Std.Cycle.Proof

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
private theorem undefined_entryV2 : ∀ (s : State) (phase : CycleExecReady s)
    (controls : CycleSynchronousEntryConfig s.regs) (kernel : KernelMaintainedCfg s.regs)
    (enc : __InstrEnc) (w : BitVec 32) (ex : exception)
    (trapped : (IsUNDEFINED ex || IsUNPREDICTABLE ex) = true), ∃ t, execHandler enc w ex s = .error
        (.User (.Error_ExceptionTaken ())) t ∧
      ExceptionOutcomeFrom [] .undefined s t ∧ EdscrOk t ∧ CycleEpilogueReady t :=
  IsaWitness.Cycle.Proof.S3V2Top.Leaves.undefined_entryV2
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64:24
namespace IsaWitness.Std.UserView
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Exception IsaWitness.Std.Exception.Drive
private theorem thisInstrA64_iff : ∀ {r : Regs}, ThisInstrA64 r ↔ r.«__ThisInstrEnc» = .__A64 :=
  IsaWitness.Cycle.Proof.S3V2Top.Leaves.thisInstrA64_iff
end IsaWitness.Std.UserView

-- v10 IsaWitness.Std.Cycle.Proof.S3ScopedV2Assembly:38
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
variable {canon : InventoryWitnesses} [IsaWitness.Cycle.Proof.S3V2Top.Facts canon]
/-- Assemble the versioned whole-cycle result from the scoped form run and taken result.
A retry without a target finishes through its decoder tail instead of an executing form. -/
theorem s3ClassifiedScopedV2_of_parts {S : ∀ {α : Type}, State → Call α → Prop}
    (runAll : ∀ (real : Type) [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses) (s :
        State) (c : Translate.Cfg)
    (acc : AccessDescriptor), S3HypFullG canon inv s c acc → CfgScope s →
    ∀ sF sX sExec drawn w (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ReachExec s sF sX drawn w → ExecForm real inv w sX sExec d cs →
      (cs.prog real d.fields).CallArgs S (fun _ => True) →
    RunOK (ExecW sX) (fun t => t.regs.PSTATE.EL = 0#2 → ExecW sX t) ((cs.prog real d.fields).run
        sExec))
    (taken : (PartTakenScopedByCfg canon) S) (retry : (PartSeeRetryV2 canon)) :
    (S3ClassifiedScopedV2 canon) S := by
  intro real _ _ inv s c acc H hCfg wr hS
  unfold S3ConclusionV2
  have hoff : Debug.Off s := H.ready.cfg.debugOff
  let AllFault : Prop := ∃ k lvl, ∀ alt ∈ (Translate.translate c (Translate.memOf s)
      (Translate.accessOf acc true)
    s.regs._PC).alts, alt.outcome = .fault k lvl
  suffices hmain : ∃ t, (__TopLevel (real := real) () : SailM Unit) s = .ok () t ∧ CycleOutcomeV2
      real inv s t ∧
      (AllFault → ∃ cls, CycleExc real inv s t cls ∧
        (cls = .instrAbort ∨ cls = .alignment ∨ cls = .irq ∨ cls = .fiq ∨ cls = .serror)) ∧ EdscrOk
            t by
    obtain ⟨t, hrun, rest⟩ := hmain
    exact ⟨fun err t' h => (by rw [hrun] at h; cases h), t, hrun, rest⟩
  obtain ⟨req, s0, hdraws, hint⟩ := s3_partInterrupt inv s c acc H
  rcases hint with htaken | ⟨s1, htpi⟩
  · -- a pending interrupt is taken
    obtain ⟨t, hcatch, cls, hcls, hout, hed⟩ := htaken (do
        resetCheck; (userBody (real := real) : SailM Unit))
    have hex : CycleExc real inv s t cls := Or.inl ⟨hcls, hout⟩
    refine ⟨t, ?_, .inl (.exc cls hex), fun _ => ⟨cls, hex, ?_⟩, hed⟩
    · rw [topLevel_eq real s hoff]
      simp only [bind, EStateM.bind, hdraws]
      exact hcatch
    · rcases hcls with h | h | h <;> simp [h]
  · -- no interrupt: the user body
    obtain ⟨s2, drawn, s3, s4, hreset, hpre, hfa⟩ := s3_partPrefix inv s c acc H req s0 s1 hdraws
        htpi
    have hreach : ReachFetch s s4 drawn := ⟨req, s0, s1, s2, s3, hdraws, htpi, hreset, hpre, hfa⟩
    obtain ⟨hfetch, hnoOk⟩ := s3_partFetch inv s c acc H s4 drawn hreach
    rcases hfetch with ⟨alt, halt, pa, a, g, p, sF, sF0, hout, hF,
        hF0⟩ | ⟨tE, t, cls, hF, hexc, hend, hed, hcls⟩
    · -- the fetch returns a word
      obtain ⟨w, hw⟩ : ∃ w, w = altWord s c alt pa := ⟨_, rfl⟩
      rw [← hw] at hF hF0
      obtain ⟨d0, hclass0⟩ := classify_of_word inv w (hw ▸ H.classified alt halt pa a g p hout)
        (hw ▸ H.witnessed alt halt pa a g p hout)
      obtain ⟨sX, hmid⟩ := s3_partMid inv s c acc H s4 drawn w sF hreach hF
      have hexec : ReachExec s sF sX drawn w := ⟨s4, hreach, hF, hmid⟩
      obtain ⟨hUR0, hnoHalt0, hCER0, hMem0⟩ := s3_partReadyExec inv s c acc H sF sX drawn w d0 hexec
          hclass0
      obtain ⟨c0, hc0, hctx0, hDE0⟩ := s3_decodeExecute_of_classify real inv w d0 hclass0 sX hUR0
          hnoHalt0
      have hnoLdxp : LdxpOverlap128Word w = false := hw ▸ H.noLdxpDefect alt halt pa a g p hout
      have hnotFault : ¬ AllFault := fun hall => hnoOk hall _ _ hF
      -- Resolve direct execution vs 1-step SEE retry into a single executing form (d, cs, sExec)
      apply Classical.byContradiction
      intro hbad
      apply hbad
      have hResolved : ∃ (d : DecodedForm inv) (cs : Case d.witness.spec.Fields) (sExec : State),
          ExecForm real inv w sX sExec d cs ∧
          d.witness.spec.encode d.fields = w ∧
          UserReady d.form sExec ∧ CycleExecReady sExec ∧ Mem.Store.MemPremises sExec ∧
          (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = (cs.prog real d.fields).run
              sExec ∧
          (∀ e tE, (cs.prog real d.fields).run sExec = .error (.User e) tE → IsSEE e = false) := by
        by_cases hsee0 : ∃ e s1, (c0.prog real d0.fields).run sX = .error (.User e) s1 ∧ IsSEE e =
            true
        · obtain ⟨e, s1, hrun0, hisSee⟩ := hsee0
          have hfirst : (__DecodeA64 (real := real) (BitVec.toNat sX.regs._PC) w : SailM Unit) sX =
              .error (.User e) s1 := by
            rw [s7_classify_decode_agrees inv w d0 hclass0 c0 hc0 real (BitVec.toNat sX.regs._PC) sX
                hUR0 hctx0]
            exact hrun0
          have closeTail (hn : classifyAbove inv (Register.SEE.get s1.regs) w = none)
              (halt1 : Halted () s1 = .ok false s1) (tail : RetryTailV2 real w s1) : False := by
            obtain ⟨hExec, _, ha64, _⟩ := reachExec_execInv H hexec
            have hI := S3SeeRetryFinal.seeRetryInv_of_link H.invCanon
              (S3PartTakenCensusV2.drawsSafe_s3_free inv s c acc H) hclass0 hc0 hctx0 hrun0 hisSee
                  hExec
            obtain ⟨e', tE, t, hd, hr, hed, hh⟩ := retryRun real drawn ha64 hI tail
            have he := (decodeExecute_retry_eq real w sX s1 e hnoHalt0 hfirst hisSee halt1).trans hd
            have hbody : (do
                let pc ← userFetchAddr
                let fetched ← (__FetchInstr pc : SailM (__InstrEnc × BitVec 32))
                userMid fetched.1 fetched.2
                (__DecodeExecute (real := real) fetched.1 fetched.2 : SailM Unit)
                (PMUEvent PMU_EVENT_INST_RETIRED : SailM Unit)) s3 = .error (.User e') tE := by
              simp only [bind, EStateM.bind, hfa, hF, hmid, he]
            refine hbad ⟨t, ?_, .inr ⟨sF,sX,drawn,w,d0,c0,e,s1,e',tE,hexec,hclass0,hc0,hctx0,hrun0,
              hisSee,hn,halt1,tail,hd,he,hr⟩, fun hall => absurd hall hnotFault, hed⟩
            rcases hh with hh | ⟨rfl, hend⟩
            · exact topLevel_of_body_taken real s hoff hdraws htpi hreset (userBody_err_err real
                hpre hbody hh)
            · exact topLevel_of_body real s hoff hdraws htpi hreset
                (userBody_err real hpre hbody (execHandler_taken drawn tE) hend)
          rcases retry real inv s c acc H wr sF sX drawn w d0 hexec hclass0 c0 hc0 hctx0 e s1 hrun0
              hisSee with
            ⟨d, cs, hclAbove, hcs, hctx, hUR, hnoHalt1, hCER, hMem, hA64, hnoSee⟩ | hB | hC
          case inr.inl => exact (closeTail hB.1 hB.2.1 (.inl hB.2.2.2.2)).elim
          case inr.inr => exact (closeTail hC.2.1 hC.2.2.1 (.inr ⟨hC.1, hC.2.2.2.2.2⟩)).elim
          exact ⟨d, cs, s1,
            ⟨hcs, hctx, Or.inr ⟨d0, c0, e, hclass0, hc0, hctx0, hrun0, hisSee, hclAbove,
                hUR.seeGe⟩⟩,
            classifyAbove_sound inv (Register.SEE.get s1.regs) w d hclAbove, hUR, hCER, hMem,
            (decodeExecute_retry_eq real w sX s1 e hnoHalt0 hfirst hisSee hnoHalt1).trans hA64,
                hnoSee⟩
        · have hnoSee0 : ∀ e tE, (c0.prog real d0.fields).run sX = .error (.User e) tE → IsSEE e =
            false := by
            intro e tE hr
            cases hs : IsSEE e with
            | false => rfl
            | true => exact absurd ⟨e, tE, hr, hs⟩ hsee0
          exact ⟨d0, c0, sX, ⟨hc0, hctx0, Or.inl ⟨hclass0, rfl⟩⟩,
            s7_classify_sound inv w d0 hclass0, hUR0, hCER0, hMem0, hDE0 hnoSee0, hnoSee0⟩
      obtain ⟨d, cs, sExec, hForm, henc, hUR, hCER, hMem, hDE', hnoSeeAll⟩ := hResolved
      -- the body up to the program
      have hpreProg : ∀ r, (cs.prog real d.fields).run sExec = r →
          (do
            let pc ← userFetchAddr
            let fetched ← (__FetchInstr pc : SailM (__InstrEnc × BitVec 32))
            userMid fetched.1 fetched.2
            (__DecodeExecute (real := real) fetched.1 fetched.2 : SailM Unit)
            (PMUEvent PMU_EVENT_INST_RETIRED : SailM Unit)) s3 =
            (do (fun _ => r : SailM Unit); (PMUEvent PMU_EVENT_INST_RETIRED : SailM Unit)) sX := by
        intro r hr
        simp only [bind, EStateM.bind, hfa, hF]
        simp only [hmid, hDE', hr]
      have ho := runAll real inv s c acc H hCfg sF sX sExec drawn w d cs hexec hForm
        (hS sF sX sExec drawn w d cs hexec hForm)
      have aux : (∃ t, (cs.prog real d.fields).run sExec = .ok () t ∧ ExecW sX t) ∨
          (∃ e t, (cs.prog real d.fields).run sExec = .error (.User e) t ∧ AllowedExc e ∧
            (if IsExceptionTaken e then (t.regs.PSTATE.EL = 0#2 → ExecW sX t) else ExecW sX t)) :=
                by
        revert ho
        rcases (cs.prog real d.fields).run sExec with ⟨_, t⟩ | ⟨e,t⟩
        · exact fun h => Or.inl ⟨t,rfl,h⟩
        · cases e with
          | User e => exact fun h => Or.inr ⟨e,t,rfl,h⟩
          | _ => exact fun h => h.elim
      rcases aux with ⟨sR, hrun, hW⟩ | ⟨e, tE, hrun, hkind, hW⟩
      · obtain ⟨step, ns⟩ := (cycleExecReady_iff sR).1 hW.1
        obtain ⟨sP,t,hpmu,hend,hpost,hel,hed⟩ := retire_of_ready sR step ns step.user.el0
            (thisInstrA64_iff.1 hW.2.1.2) hW.2.2.2.1
        refine ⟨t, topLevel_of_body real s hoff hdraws htpi hreset (userBody_ok real hpre ?_ hend),
          .inl (CycleOutcome.instr w sF0 sX sExec sR d cs hForm hF0 ⟨sF, drawn, hexec⟩ (Or.inl hrun)
              hpost hel),
          fun hall => absurd hall hnotFault, hed⟩
        rw [hpreProg _ hrun]
        simp only [bind, EStateM.bind, hpmu]
      · -- the program raises
        have hnoSee := hnoSeeAll e tE hrun
        have hbody : (do
            let pc ← userFetchAddr
            let fetched ← (__FetchInstr pc : SailM (__InstrEnc × BitVec 32))
            userMid fetched.1 fetched.2
            (__DecodeExecute (real := real) fetched.1 fetched.2 : SailM Unit)
            (PMUEvent PMU_EVENT_INST_RETIRED : SailM Unit)) s3 = .error (.User e) tE := by
          rw [hpreProg _ hrun]
          simp only [bind, EStateM.bind]
        by_cases hu : (IsUNDEFINED e || IsUNPREDICTABLE e) = true
        · have nt : IsExceptionTaken e = false := by cases e <;> first | rfl | contradiction
          simp only [nt, Bool.false_eq_true, ite_false] at hW
          obtain ⟨t,hh,hexc,hed,_⟩ := undefined_entryV2 tE hW.1 hW.2.1.1 hW.2.2.1 drawn.1 drawn.2 e
              hu
          exact ⟨t, topLevel_of_body_taken real s hoff hdraws htpi hreset (userBody_err_err real
              hpre hbody hh),
            .inl (.exc .undefined (Or.inr (.undefined sF sX sExec tE drawn w d cs e hexec hForm hrun
                hu hh hexc))),
            fun hall => absurd hall hnotFault, hed⟩
        · have htk : e = .Error_ExceptionTaken () := taken_of_kind e hkind hnoSee hu
          subst htk
          by_cases hel0 : tE.regs.PSTATE.EL = 0#2
          · simp only [IsExceptionTaken, ite_true] at hW
            obtain ⟨t,hend,hpost,hel,hed⟩ := (earlyEndDone_iff tE).1 (earlyEndDone_of_execW (hW
                hel0)).2
            exact ⟨t, topLevel_of_body real s hoff hdraws htpi hreset
              (userBody_err real hpre hbody (execHandler_taken drawn tE) hend),
              .inl (CycleOutcome.instr w sF0 sX sExec tE d cs hForm hF0 ⟨sF, drawn, hexec⟩ (Or.inr
                  ⟨hrun, hel0⟩) hpost hel),
              fun hall => absurd hall hnotFault, hed⟩
          · obtain ⟨t, cls, hexc, hend, hed⟩ :=
              taken real inv s c acc H hCfg sF sX sExec drawn w d cs hexec hForm (hS sF sX sExec
                  drawn w d cs hexec hForm) tE hrun
                hel0
            exact ⟨t, topLevel_of_body real s hoff hdraws htpi hreset
              (userBody_err real hpre hbody (execHandler_taken drawn tE) hend.1),
              .inl (.exc cls (Or.inr (.taken cls sF sX sExec tE drawn w d cs hexec hForm hrun hexc
                  hend))),
              fun hall => absurd hall hnotFault, hed⟩
    · -- the fetch takes an exception
      have hbody : (do
          let pc ← userFetchAddr
          let fetched ← (__FetchInstr pc : SailM (__InstrEnc × BitVec 32))
          userMid fetched.1 fetched.2
          (__DecodeExecute (real := real) fetched.1 fetched.2 : SailM Unit)
          (PMUEvent PMU_EVENT_INST_RETIRED : SailM Unit)) s3 = .error (.User (.Error_ExceptionTaken
              ())) tE := by
        simp only [bind, EStateM.bind, hfa, hF]
      have hex : CycleExc real inv s t cls := Or.inr (.fetch cls s4 tE drawn hreach hF hexc hend)
      refine ⟨t, topLevel_of_body real s hoff hdraws htpi hreset
          (userBody_err real hpre hbody (execHandler_taken drawn tE) hend.1), .inl (.exc cls hex),
        fun hall => ⟨cls, hex, ?_⟩, hed⟩
      rcases hcls with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact absurd hall h
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness.Std.Cycle.Proof.S3SeeRetryV2F:126
namespace IsaWitness.Std.Cycle.Proof.SeeRetryV2F
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000
variable {canon : InventoryWitnesses} [IsaWitness.Cycle.Proof.S3V2Top.Facts canon]
private theorem s3_partSeeRetryV2_proved : (PartSeeRetryV2 canon) :=
  IsaWitness.Cycle.Proof.S3V2Top.Facts.s3_partSeeRetryV2_proved (canon := canon)
end IsaWitness.Std.Cycle.Proof.SeeRetryV2F

-- v10 IsaWitness.Std.Cycle.Proof.S3ClassifiedFullV2:20
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
variable {canon : InventoryWitnesses} [IsaWitness.Cycle.Proof.S3V2Top.Facts canon]
/-- Whole-cycle classification with the D363 configuration and structural program scope. -/
theorem s3ClassifiedScopedV2_proved : (S3ClassifiedScopedV2 canon) @LandScopeQ357S :=
  s3ClassifiedScopedV2_of_parts formRun_scoped_closed s3_partTaken_bound_finalV2
    SeeRetryV2F.s3_partSeeRetryV2_proved
end IsaWitness.Std.Cycle.Proof

end
