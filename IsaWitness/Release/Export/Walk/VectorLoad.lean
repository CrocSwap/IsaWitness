/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.Arch.Interface.Translate.View
public import IsaWitness.Arch.Interface.UserView
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Cycle.Export.InstructionData.Proof.InstrFrame.CfgLocs
public import IsaWitness.Cycle.Export.InstructionData.Proof.InstrFrame.Locs
public import IsaWitness.Cycle.Export.InstructionData.Proof.S3V2.Class
public import IsaWitness.Cycle.Export.InstructionData.Proof.S3V2.SeeRetryInv
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.InstrFrame.CycleFrame
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.InstrFrame.CycleFrameOk
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.InstrFrame.CycleFrameSplitPL
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.InstrFrame.Phases
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.S3V2.MemArgs
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.EntryProjection
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.FetchProjection
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.ReadableLeaf
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.SeeProjection
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.SvcClassify
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.SvcDecoded
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Syndrome.EntryCycle387
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.TakenRegsFP
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Translation.FetchReadAgree
public import IsaWitness.Cycle.Export.S3Census
public import IsaWitness.Cycle.Export.S3Fetch
public import IsaWitness.Cycle.Export.S3Interrupt
public import IsaWitness.Cycle.Export.S7
public import IsaWitness.Cycle.Export.SveV1.V
public import IsaWitness.Cycle.Export.UserCycleParts
public import IsaWitness.Cycle.Export.UserReadMap
public import IsaWitness.Cycle.Export.UserReadMapping
public import IsaWitness.Cycle.Interface.CycleStmt
public import IsaWitness.Cycle.Interface.InstrCycle
public import IsaWitness.Cycle.Interface.Kit
public import IsaWitness.Cycle.Interface.Outcome
public import IsaWitness.Cycle.Interface.S3.Hyp
public import IsaWitness.Cycle.Interface.S3.V2
public import IsaWitness.Cycle.Interface.SeeReset
public import IsaWitness.Cycle.Interface.StateFacts
public import IsaWitness.Cycle.Interface.UserCycle
public import IsaWitness.Cycle.Interface.UserCycleOk
public import IsaWitness.Cycle.Interface.UserCycleSplitP
public import IsaWitness.Cycle.Interface.UserCycleSplitPL
public import IsaWitness.Forms.Export
public import IsaWitness.Forms.Export.CallArgs
public import IsaWitness.Forms.Export.InstructionData.AddSubImm.Data
public import IsaWitness.Forms.Export.InstructionData.AddressRelative.Data
public import IsaWitness.Forms.Export.InstructionData.Bitfield.Data
public import IsaWitness.Forms.Export.InstructionData.Common.Data2
public import IsaWitness.Forms.Export.InstructionData.LoadStore.Data3
public import IsaWitness.Forms.Export.InstructionData.MoveWide.Data
public import IsaWitness.Forms.Export.InstructionData.PairAccess
public import IsaWitness.Forms.Export.Inventory
public import IsaWitness.Forms.Export.SeeClean
public import IsaWitness.Forms.Export.ViewQuiet
public import IsaWitness.ModelIface.Arch.Export.ArchFacts
public import IsaWitness.ModelIface.Arch.Export.C3
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Memory.Internal.CallFootprintOk.Ok15Debug
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Memory.Internal.StoreLocal
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Memory.Internal.StorePair
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Memory.Internal.StorePairQRegs
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Translate.Internal.PropsWalk
public import IsaWitness.ModelIface.Arch.Export.KitL1BitsM
public import IsaWitness.ModelIface.Arch.Export.QuietPoll
public import IsaWitness.ModelIface.Arch.Export.S3Fetch
public import IsaWitness.ModelIface.Arch.Export.S3ProfileOff
public import IsaWitness.ModelIface.Arch.Export.S3Straddle
public import IsaWitness.ModelIface.Arch.Export.S3TakeExcSveSme
public import IsaWitness.ModelIface.Arch.Export.SvebCardVal
public import IsaWitness.ModelIface.Arch.Export.SvebReadPlan
public import IsaWitness.ModelIface.Arch.Export.UserReadFrame
public import IsaWitness.ModelIface.Arch.Export.UserReadPlanView
public import IsaWitness.ModelIface.Arch.Export.UserReadRegs
public import IsaWitness.ModelIface.Arch.Export.WritePCallHalf
public import IsaWitness.ModelIface.Arch.Export.WritePCallPlan
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchTransport
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchWord
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.StorePair
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.StoreUnaligned
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.OpenIgp
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.V22
public import IsaWitness.ModelIface.Arch.Interface.S3Fetch
public import IsaWitness.ModelIface.Arch.Interface.S3ProfileOff
public import IsaWitness.ModelIface.Core.Export.InstrFrameFacts
public import IsaWitness.ModelIface.Core.Export.MemCallAcc
public import IsaWitness.ModelIface.Core.Export.ModelFacts
public import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
public import IsaWitness.ModelIface.Core.Interface.Model
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubShift.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.EodCases.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.LocFrame.Restore
public import IsaWitness.ModelIface.Core.Interface.ModelFactsAdd.PairReads
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Core.Interface.Vocab.Kit.AddSubExtend.Extend.Defs
public import IsaWitness.ModelIface.Decode.Export.KitExtendM
public import IsaWitness.ModelIface.Decode.Export.SveV1.P.BeforeEntry
public import IsaWitness.ModelIface.Step.Export.BranchWriteKeep
public import IsaWitness.ModelIface.Step.Export.C2
public import IsaWitness.ModelIface.Step.Export.HalfA4
public import IsaWitness.ModelIface.Step.Export.InstructionData.FlatAccess
public import IsaWitness.ModelIface.Step.Export.InstructionData.Shims
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.Internal.S3CallSub.Exc
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Proof.SveV1.C.End
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Proof.SveV1.C.Fetch
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Proof.SveV1.C.Retire
public import IsaWitness.ModelIface.Step.Export.InterruptView
public import IsaWitness.ModelIface.Step.Export.MemReadOkCall
public import IsaWitness.ModelIface.Step.Export.RetWriteKeep
public import IsaWitness.ModelIface.Step.Export.S3ExecChain
public import IsaWitness.ModelIface.Step.Export.S3Straddle
public import IsaWitness.ModelIface.Step.Export.S3SyncEnd
public import IsaWitness.ModelIface.Step.Export.SveV1.P.Handoff
public import IsaWitness.ModelIface.Step.Export.UserDebugRegisters
public import IsaWitness.ModelIface.Step.Export.UserEndFrame
public import IsaWitness.ModelIface.Step.Export.UserFetchPayload
public import IsaWitness.ModelIface.Step.Export.UserSvcObserver
public import IsaWitness.ModelIface.Step.Interface.Ready
public import IsaWitness.ModelIface.Step.Interface.S3DcKit
public import IsaWitness.ModelIface.Step.Interface.S3ExecChain
public import IsaWitness.ModelIface.Step.Interface.S3ExecSet
public import IsaWitness.ModelIface.Step.Interface.S3MemHelpers
public import IsaWitness.ModelIface.Step.Interface.S3Undef
public import IsaWitness.ModelIface.Step.Interface.UserEndFrame
public import IsaWitness.Release.Export.Assumptions.PremisesFacts
public import IsaWitness.Release.Export.CensusSteps
public import IsaWitness.Release.Export.CycleKeepsUser
public import IsaWitness.Release.Export.CycleKeepsUserDefs
public import IsaWitness.Release.Export.CycleKeepsUserOk
public import IsaWitness.Release.Export.CycleKeepsUserOkDefs
public import IsaWitness.Release.Export.CycleKeepsUserSplitPL
public import IsaWitness.Release.Export.CycleKeepsUserSplitPLDefs
public import IsaWitness.Release.Export.CycleKeepsUserSplitPT
public import IsaWitness.Release.Export.CycleKeepsUserSplitPTDefs
public import IsaWitness.Release.Export.Defs.SvcForm
public import IsaWitness.Release.Export.DrawsPure
public import IsaWitness.Release.Export.ExcCallOk
public import IsaWitness.Release.Export.ExcCallOkDefs
public import IsaWitness.Release.Export.FetchBackedDefs
public import IsaWitness.Release.Export.FormInventory
public import IsaWitness.Release.Export.GcsCallsPT
public import IsaWitness.Release.Export.InstructionFacts.FormsStepAll
public import IsaWitness.Release.Export.InstructionFacts.Instruction.Translation.Scope357.Kinds
public import IsaWitness.Release.Export.InstructionFacts.MissingSysStep
public import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
public import IsaWitness.Release.Export.KitLdpPost
public import IsaWitness.Release.Export.KitLdpPostDefs
public import IsaWitness.Release.Export.KitLoadU
public import IsaWitness.Release.Export.KitLoadUGpr
public import IsaWitness.Release.Export.KitMem
public import IsaWitness.Release.Export.KitMemDefs
public import IsaWitness.Release.Export.KitStoreVec
public import IsaWitness.Release.Export.MemReadCallOk
public import IsaWitness.Release.Export.MemWriteCallOk
public import IsaWitness.Release.Export.Memory.Translation.Scope357.Cases
public import IsaWitness.Release.Export.Memory.Translation.Scope357.Immediate
public import IsaWitness.Release.Export.ProfileCallOk
public import IsaWitness.Release.Export.Proof.Entry.ResetRunFacts
public import IsaWitness.Release.Export.Proof.Entry.SvcHost
public import IsaWitness.Release.Export.Proof.PremisesApi
public import IsaWitness.Release.Export.Proof.ProjOfExec
public import IsaWitness.Release.Export.Proof.WordFromFlat
public import IsaWitness.Release.Export.ReadCondition
public import IsaWitness.Release.Export.ReadPlan
public import IsaWitness.Release.Export.ReadReadyView
public import IsaWitness.Release.Export.ReadVisibleFacts
public import IsaWitness.Release.Export.Retry
public import IsaWitness.Release.Export.S3RebuildCfgDefs
public import IsaWitness.Release.Export.S3RebuildDefs
public import IsaWitness.Release.Export.S3RebuildMem
public import IsaWitness.Release.Export.S3RebuildStartDefs
public import IsaWitness.Release.Export.SeeResetView
public import IsaWitness.Release.Export.SingleFaultOrder
public import IsaWitness.Release.Export.SveV1.P.Outcome
public import IsaWitness.Release.Export.SveV1.P.Terminal
public import IsaWitness.Release.Export.SveV1.Step
public import IsaWitness.Release.Export.SveV1.V.Fetch
public import IsaWitness.Release.Export.SveV1Closed
public import IsaWitness.Release.Export.SveV1ClosedDefs
public import IsaWitness.Release.Export.SvebBtypeEnd
public import IsaWitness.Release.Export.SvebBtypeEndDefs
public import IsaWitness.Release.Export.SvebCanon
public import IsaWitness.Release.Export.SvebEnvRebuild
public import IsaWitness.Release.Export.SvebLdp
public import IsaWitness.Release.Export.SvebLdpReadDefs
public import IsaWitness.Release.Export.SvebLeafFlags
public import IsaWitness.Release.Export.SvebReachFrame
public import IsaWitness.Release.Export.SvebRegForm
public import IsaWitness.Release.Export.SvebRegFormDefs
public import IsaWitness.Release.Export.SvebSiteFrame
public import IsaWitness.Release.Export.SvebSiteMem
public import IsaWitness.Release.Export.TranslatePresDefs
public import IsaWitness.Release.Export.UserReadFlat
public import IsaWitness.Release.Export.UserSveMatched
public import IsaWitness.Release.Export.UserSveReached
public import IsaWitness.Release.Export.Walk.CallFrames
public import IsaWitness.Release.Export.Walk.Checks
public import IsaWitness.Release.Export.Walk.Ready
public import IsaWitness.Release.Export.Walk.Straight
public import IsaWitness.Release.Export.WordScope357
public import IsaWitness.Release.Export.WriteEntry
public import IsaWitness.Release.Interface.InstructionBytes
public import IsaWitness.Release.Interface.NormalLeaf
public import IsaWitness.UserView.Interface.AbiImageFacts

/-! Vector loads read the current byte view. A post-index address uses
the old base, then writes the signed displacement back to Xn or SP. -/
@[expose] public noncomputable section
namespace IsaWitness.Release.Export.Walk.Simd
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model
open IsaWitness.Release.Export.SvebM1b
open IsaWitness.Forms.Impl.Forms
open IsaWitness.Forms.Impl.LdstKit (VectorTransferSize VectorImmediateMode VectorPairAddressing
  signedVectorProg vectorImmediatePrefix loadVectorThen vectorPairExit)
open KitMem
open Sail ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

open SimdFpImmediate in
theorem ldrPostShape (f : LdrPost.Fields) (sz : VectorTransferSize)
    (size : SimdFpUnsigned.transferSize f.high f.size = some sz) :
    ∀ c ∈ LdrPost.data.cases, BtiShape LdrPost.form.seeIndex []
      (signedVectorProg .postIndexed sz true f.rn f.rt.toFin (sign_extend f.imm 64))
      (c.prog Rat f) := by
  have hp : immediateProg .postIndexed true f.rt f.rn f.imm
      (SimdFpUnsigned.transferSize f.high f.size) =
      signedVectorProg .postIndexed sz true f.rn f.rt.toFin (sign_extend f.imm 64) := by
    unfold immediateProg
    rw [size]
    rfl
  rw [← hp]
  intro c hc
  rcases List.mem_cons.mp hc with rfl | h
  · exact ⟨false, rfl⟩
  rcases List.mem_cons.mp h with rfl | h
  · exact ⟨true, rfl⟩
  · cases h

end IsaWitness.Release.Export.Walk.Simd
end
