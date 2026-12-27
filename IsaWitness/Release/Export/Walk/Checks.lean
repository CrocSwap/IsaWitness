/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.Arch.Interface.Translate.View
public import IsaWitness.Arch.Interface.UserView
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Form
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Cycle.Export.InstructionData.Proof.InstrFrame.Locs
public import IsaWitness.Cycle.Export.InstructionData.Proof.S3V2.Class
public import IsaWitness.Cycle.Export.InstructionData.Proof.S3V2.SeeRetryInv
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.InstrFrame.CycleFrameSplitPL
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.InstrFrame.Phases
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.S3V2.SeeRetryInv
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Effects.ErrorOrder
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Effects.ErrorQuiet
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Effects.ReturnsOfNil
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.EntryProjection
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.FetchProjection
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.ReadableLeaf
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.SeeProjection
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.SvcClassify
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.SvcDecoded
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Syndrome.EntryCycle387
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.TakenRegsFP
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Translation.FetchReadAgree
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Translation.S3WBMap
public import IsaWitness.Cycle.Export.S3Fetch
public import IsaWitness.Cycle.Export.S3Interrupt
public import IsaWitness.Cycle.Export.S3SeeRetryInv
public import IsaWitness.Cycle.Export.SveV1.V
public import IsaWitness.Cycle.Export.UserCallBacking
public import IsaWitness.Cycle.Export.UserCycleParts
public import IsaWitness.Cycle.Export.UserReadMapping
public import IsaWitness.Cycle.Export.UserSysCacheM11
public import IsaWitness.Cycle.Export.UserTranslationFacts
public import IsaWitness.Cycle.Interface.InstrCycle
public import IsaWitness.Cycle.Interface.Kit
public import IsaWitness.Cycle.Interface.Outcome
public import IsaWitness.Cycle.Interface.S3.Hyp
public import IsaWitness.Cycle.Interface.S3.V2
public import IsaWitness.Cycle.Interface.SeeReset
public import IsaWitness.Cycle.Interface.StateFacts
public import IsaWitness.Cycle.Interface.UserCycle
public import IsaWitness.Cycle.Interface.UserCycleOk
public import IsaWitness.Cycle.Interface.UserRoutes
public import IsaWitness.Forms.Export
public import IsaWitness.Forms.Export.CallArgs
public import IsaWitness.Forms.Export.InstructionData.AddSubImm.Data
public import IsaWitness.Forms.Export.InstructionData.AddressRelative.Data
public import IsaWitness.Forms.Export.InstructionData.Api
public import IsaWitness.Forms.Export.InstructionData.Common.Data2
public import IsaWitness.Forms.Export.InstructionData.MoveWide.Data
public import IsaWitness.Forms.Export.InstructionData.PairAccess
public import IsaWitness.Forms.Export.Inventory
public import IsaWitness.Forms.Export.SeeClean
public import IsaWitness.Forms.Export.ViewQuiet
public import IsaWitness.ModelIface.Arch.Export.ArchFacts
public import IsaWitness.ModelIface.Arch.Export.C3
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Memory.Internal.StoreLocal
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Memory.Internal.StorePair
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Memory.Internal.StorePairQRegs
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Memory.Internal.StoreProof
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Translate.Internal.PropsWalk
public import IsaWitness.ModelIface.Arch.Export.KitL1BitsM
public import IsaWitness.ModelIface.Arch.Export.QuietPoll
public import IsaWitness.ModelIface.Arch.Export.S3Fetch
public import IsaWitness.ModelIface.Arch.Export.S3ProfileOff
public import IsaWitness.ModelIface.Arch.Export.S3Straddle
public import IsaWitness.ModelIface.Arch.Export.SvebCardVal
public import IsaWitness.ModelIface.Arch.Export.SvebReadPlan
public import IsaWitness.ModelIface.Arch.Export.UserReadFrame
public import IsaWitness.ModelIface.Arch.Export.UserReadPlanView
public import IsaWitness.ModelIface.Arch.Export.UserReadRegs
public import IsaWitness.ModelIface.Arch.Export.UserWriteData
public import IsaWitness.ModelIface.Arch.Export.UserWritePlanMem
public import IsaWitness.ModelIface.Arch.Export.WritePCallHalf
public import IsaWitness.ModelIface.Arch.Export.WritePCallPlan
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchControl
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchTransport
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchWord
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.StorePair
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.StoreUnaligned
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.OpenIgp
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.V22
public import IsaWitness.ModelIface.Arch.Interface.S3Fetch
public import IsaWitness.ModelIface.Arch.Interface.S3ProfileOff
public import IsaWitness.ModelIface.Core.Export.MemCallAcc
public import IsaWitness.ModelIface.Core.Export.ModelFacts
public import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
public import IsaWitness.ModelIface.Core.Interface.Model
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.LocFrame.Restore
public import IsaWitness.ModelIface.Core.Interface.ModelFactsAdd.PairReads
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Export.BranchWriteKeep
public import IsaWitness.ModelIface.Step.Export.C2
public import IsaWitness.ModelIface.Step.Export.HalfA4
public import IsaWitness.ModelIface.Step.Export.InstructionData.FlatAccess
public import IsaWitness.ModelIface.Step.Export.InstructionData.Shims
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Decode.Memory.Internal.PairTerminal
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Decode.Memory.Internal.SimdHalvesTerminal
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Proof.SveV1.C.End
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Proof.SveV1.C.Fetch
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Proof.SveV1.C.Retire
public import IsaWitness.ModelIface.Step.Export.InterruptView
public import IsaWitness.ModelIface.Step.Export.RetWriteKeep
public import IsaWitness.ModelIface.Step.Export.UserFetchPayload
public import IsaWitness.ModelIface.Step.Export.UserWriteAggregateV2
public import IsaWitness.ModelIface.Step.Interface.S3ExecChain
public import IsaWitness.ModelIface.Step.Interface.S3ExecSet
public import IsaWitness.ModelIface.Step.Interface.S3MemHelpers
public import IsaWitness.ModelIface.Step.Interface.S3Undef
public import IsaWitness.ModelIface.Step.Interface.UserEndFrame
public import IsaWitness.Release.Export.Assumptions.Premises
public import IsaWitness.Release.Export.ByteProgress
public import IsaWitness.Release.Export.CensusSteps
public import IsaWitness.Release.Export.CycleKeepsUserOkDefs
public import IsaWitness.Release.Export.CycleKeepsUserSplitPL
public import IsaWitness.Release.Export.CycleKeepsUserSplitPT
public import IsaWitness.Release.Export.DrawsPure
public import IsaWitness.Release.Export.ExcCallOk
public import IsaWitness.Release.Export.FormInventory
public import IsaWitness.Release.Export.InstructionFacts.Instruction.Atomic.AtomicCasAligned
public import IsaWitness.Release.Export.InstructionFacts.Instruction.Atomic.AtomicStoreByte
public import IsaWitness.Release.Export.InstructionFacts.MissingSysStep
public import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
public import IsaWitness.Release.Export.KitLdpPost
public import IsaWitness.Release.Export.KitLdpPostDefs
public import IsaWitness.Release.Export.KitLoadU
public import IsaWitness.Release.Export.KitLoadUGpr
public import IsaWitness.Release.Export.KitMem
public import IsaWitness.Release.Export.MemModelRunB
public import IsaWitness.Release.Export.Proof.Effects.FaultRun
public import IsaWitness.Release.Export.Proof.Entry.ResetRun
public import IsaWitness.Release.Export.ReadReadyView
public import IsaWitness.Release.Export.S3RebuildCfgDefs
public import IsaWitness.Release.Export.S3RebuildDefs
public import IsaWitness.Release.Export.S3RebuildMem
public import IsaWitness.Release.Export.S3RebuildStartDefs
public import IsaWitness.Release.Export.SeeResetView
public import IsaWitness.Release.Export.SveV1.Step
public import IsaWitness.Release.Export.SveV1Closed
public import IsaWitness.Release.Export.SvebBtypeEnd
public import IsaWitness.Release.Export.SvebCanon
public import IsaWitness.Release.Export.SvebEnvRebuild
public import IsaWitness.Release.Export.SvebLdp
public import IsaWitness.Release.Export.SvebLdpReadDefs
public import IsaWitness.Release.Export.SvebLeafFlags
public import IsaWitness.Release.Export.SvebReachFrame
public import IsaWitness.Release.Export.SvebRegForm
public import IsaWitness.Release.Export.SvebSiteFrame
public import IsaWitness.Release.Export.SvebSiteMem
public import IsaWitness.Release.Export.TranslatePresDefs
public import IsaWitness.Release.Export.UserSveMatched
public import IsaWitness.Release.Export.UserWalkContract
public import IsaWitness.Release.Export.WordScope357
public import IsaWitness.Release.Interface.InstructionBytes
public import IsaWitness.Release.Interface.NormalLeaf
public import IsaWitness.UserView.Interface.AbiImage
public import IsaWitness.Release.Export.MemReadCallOk
public import IsaWitness.Release.Export.MemWriteCallOk

@[expose] public noncomputable section
namespace IsaWitness.Release.Export.Walk
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release IsaWitness.Std.Translate
open IsaWitness.Release.Export.SvebM1b
open IsaWitness.Release.Export.CycleKeepsUserSplitPT
open IsaWitness.Release.Export.CycleKeepsUserSplitPL
open IsaWitness.Release.Export.S3RebuildCfg
open Sail ArmFull ArmFull.Functions
open IsaWitness.Forms.Impl
open IsaWitness.Release.Export.FormInventory (fullInventory)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid IsaWitness.Release.Export.SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen

attribute [local instance] IsaWitness.Release.Export.SveV1Closed.s3V2Top_Facts
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Kit_Memory_Security
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_PropsWalk
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchWord
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3ExecSet
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3ExecChain
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3MemHelpers
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3Fetch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Add_PairReads
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopAddr
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFull
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFrame
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_WpDet
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Loop
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Pre
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_AFDB
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Igp
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_S1Top
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Tail
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchTransport
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchControl
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.s3V2Top_Leaves
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreCompose
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreComposeMono
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_EndOfDecode
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Debug_Off_Pmu
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_UserEndFrame
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3Undef
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3ProfileOff
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3Interrupt
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3SyncEnd
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Open_Translate_IgpCongr
/-- Share the expensive register-write and call-frame checks between
words with the same set of potential decoder matches, including retries. -/
def candidates (w : BitVec 32) := allForms.filter (matchesForm · w)

end IsaWitness.Release.Export.Walk
end
