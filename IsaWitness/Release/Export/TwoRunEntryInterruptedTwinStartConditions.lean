/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Arch.Interface.Translate.View
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.Chip.Interface.CycleData
public import IsaWitness.Chip.Interface.GB10
public import IsaWitness.Cycle.Export.InstructionData.Proof.S3V2.Class
public import IsaWitness.Cycle.Export.InstructionData.Proof.S3V2.SeeRetryInv
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Syndrome.SeeProjectionCore
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Translation.AsyncDescWrites
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Translation.AsyncReadOutside
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Translation.FlatStoreRanges
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Translation.WalkDisjoint
public import IsaWitness.Cycle.Export.UserReadMapping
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
public import IsaWitness.Cycle.Interface.UserMemFetch
public import IsaWitness.Forms.Export.CardEncode
public import IsaWitness.Forms.Export.InstructionData.PairAccess
public import IsaWitness.Forms.Export.InstructionFacts.System.Missing11Extra
public import IsaWitness.Forms.Export.InstructionFacts.TwoRun.SAluShift
public import IsaWitness.Forms.Export.InstructionFacts.TwoRun.Witness
public import IsaWitness.Forms.Export.Inventory
public import IsaWitness.ModelIface.Arch.Export.ArchFacts
public import IsaWitness.ModelIface.Arch.Export.CardArch
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.AsyncScope
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.FetchAccRegs
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Memory.Internal.StoreProof
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Translate.Internal.PropsWalk
public import IsaWitness.ModelIface.Arch.Export.QuietPoll
public import IsaWitness.ModelIface.Arch.Export.RuntimeBranch
public import IsaWitness.ModelIface.Arch.Export.S3Straddle
public import IsaWitness.ModelIface.Arch.Export.TagRead
public import IsaWitness.ModelIface.Arch.Export.UpdateResidual
public import IsaWitness.ModelIface.Arch.Export.UserAsync
public import IsaWitness.ModelIface.Arch.Export.UserAttrs
public import IsaWitness.ModelIface.Arch.Export.UserReadPlanView
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.V22
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreStmt
public import IsaWitness.ModelIface.Arch.Interface.S3Fetch
public import IsaWitness.ModelIface.Arch.Interface.S3ProfileOff
public import IsaWitness.ModelIface.Core.Export.CardProg
public import IsaWitness.ModelIface.Core.Export.ModelFacts
public import IsaWitness.ModelIface.Core.Export.TwoRunFacts
public import IsaWitness.ModelIface.Core.Interface.Model
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubShift.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.BigEndian.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.LocFrame.Restore
public import IsaWitness.ModelIface.Core.Interface.ModelFactsAdd.PairReads
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Core.Interface.Vocab.Kit.AddSubExtend.Extend.Defs
public import IsaWitness.ModelIface.Decode.Export.KitExtendM
public import IsaWitness.ModelIface.Step.Export.C2
public import IsaWitness.ModelIface.Step.Export.CardAbort
public import IsaWitness.ModelIface.Step.Export.DebugOffRegs
public import IsaWitness.ModelIface.Step.Export.Dit
public import IsaWitness.ModelIface.Step.Export.InstructionData.FlatAccess
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.Internal.Dit.Run
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.Internal.S3UserSysCallsT.SysRegNonFp
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Decode.Memory.MemoryLoadTerminal
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Frame.Internal.SeeScope
public import IsaWitness.ModelIface.Step.Export.S3Prefix
public import IsaWitness.ModelIface.Step.Export.S3Straddle
public import IsaWitness.ModelIface.Step.Export.TwoRunHaltedOff
public import IsaWitness.ModelIface.Step.Export.UserFetchPayload
public import IsaWitness.ModelIface.Step.Export.UserUserSysRegErr
public import IsaWitness.ModelIface.Step.Interface.S3ExecChain
public import IsaWitness.ModelIface.Step.Interface.S3ExecSet
public import IsaWitness.ModelIface.Step.Interface.S3MemHelpers
public import IsaWitness.ModelIface.Step.Interface.S3Undef
public import IsaWitness.ModelIface.Step.Interface.UserEndFrame
public import IsaWitness.Release.Export.AbiProjection
public import IsaWitness.Release.Export.Assumptions.Premises
public import IsaWitness.Release.Export.Assumptions.PremisesFacts
public import IsaWitness.Release.Export.BranchOk
public import IsaWitness.Release.Export.CardBlArm
public import IsaWitness.Release.Export.CardBranchArm
public import IsaWitness.Release.Export.CardCycle
public import IsaWitness.Release.Export.CardMemArm
public import IsaWitness.Release.Export.CodeFetchView
public import IsaWitness.Release.Export.CycleKeepsUserOkDefs
public import IsaWitness.Release.Export.Defs.CodeBytesKept
public import IsaWitness.Release.Export.Defs.WalkBytesKept
public import IsaWitness.Release.Export.DrawsPure
public import IsaWitness.Release.Export.EntryFetchCfg
public import IsaWitness.Release.Export.FetchBackedDefs
public import IsaWitness.Release.Export.FormInventory
public import IsaWitness.Release.Export.FormsStepBranchDirect
public import IsaWitness.Release.Export.FormsStepBranchGcs
public import IsaWitness.Release.Export.GicPendingMono
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.TablesPres
public import IsaWitness.Release.Export.KeyedSys
public import IsaWitness.Release.Export.KitBranchFrame
public import IsaWitness.Release.Export.KitBranchStep
public import IsaWitness.Release.Export.KitL1Adrp
public import IsaWitness.Release.Export.KitL1Arm
public import IsaWitness.Release.Export.KitL1Bitfield
public import IsaWitness.Release.Export.KitL1Bits
public import IsaWitness.Release.Export.KitL1Frame
public import IsaWitness.Release.Export.KitL1Sp
public import IsaWitness.Release.Export.KitL1Step
public import IsaWitness.Release.Export.KitL1Val
public import IsaWitness.Release.Export.KitLdpPostDefs
public import IsaWitness.Release.Export.KitLdpPostFacts
public import IsaWitness.Release.Export.KitLdpPostGpr
public import IsaWitness.Release.Export.KitLdpSp
public import IsaWitness.Release.Export.KitLoadFrame
public import IsaWitness.Release.Export.KitLoadPost
public import IsaWitness.Release.Export.KitLoadR
public import IsaWitness.Release.Export.KitLoadUFacts
public import IsaWitness.Release.Export.KitLoadUGprFacts
public import IsaWitness.Release.Export.KitLoadUSp
public import IsaWitness.Release.Export.KitLoadVal
public import IsaWitness.Release.Export.KitMemDefsFacts
public import IsaWitness.Release.Export.KitMemFacts
public import IsaWitness.Release.Export.KitStoreFrame
public import IsaWitness.Release.Export.KitStorePost
public import IsaWitness.Release.Export.KitStoreUGpr
public import IsaWitness.Release.Export.KitStoreUMemDefs
public import IsaWitness.Release.Export.KitStoreUSpDefs
public import IsaWitness.Release.Export.KitStpGpr
public import IsaWitness.Release.Export.KitStpHalf
public import IsaWitness.Release.Export.KitStpW
public import IsaWitness.Release.Export.Memory.Translation.AsyncMaintained
public import IsaWitness.Release.Export.Memory.Translation.AsyncRun
public import IsaWitness.Release.Export.Memory.Translation.AsyncWord
public import IsaWitness.Release.Export.OriginsTop
public import IsaWitness.Release.Export.Proof.Translation.AsyncCode
public import IsaWitness.Release.Export.Proof.Translation.FlatCodeFrame
public import IsaWitness.Release.Export.ReadReadyViewTc
public import IsaWitness.Release.Export.S3Rebuild
public import IsaWitness.Release.Export.S3RebuildCfgDefsFacts
public import IsaWitness.Release.Export.S3RebuildDefsFacts
public import IsaWitness.Release.Export.S3RebuildMemFacts
public import IsaWitness.Release.Export.S3RebuildStart
public import IsaWitness.Release.Export.S3RebuildStartDefs
public import IsaWitness.Release.Export.SeeResetViewFacts
public import IsaWitness.Release.Export.SingleFaultOrder
public import IsaWitness.Release.Export.SveV1ClosedFacts
public import IsaWitness.Release.Export.SvebBtypeEndFacts
public import IsaWitness.Release.Export.SvebCanon
public import IsaWitness.Release.Export.SvebCardKit
public import IsaWitness.Release.Export.SvebCycleFrame
public import IsaWitness.Release.Export.SvebCycleTaken
public import IsaWitness.Release.Export.SvebD2Arms
public import IsaWitness.Release.Export.SvebEnvRebuildFacts
public import IsaWitness.Release.Export.SvebLdpAgree
public import IsaWitness.Release.Export.SvebLdpAvoid
public import IsaWitness.Release.Export.SvebLdpReadDefs
public import IsaWitness.Release.Export.SvebLeafFlags
public import IsaWitness.Release.Export.SvebRetAvoid
public import IsaWitness.Release.Export.SvebSiteFrameDefs
public import IsaWitness.Release.Export.SvebSiteFrameFacts
public import IsaWitness.Release.Export.SvebSiteMemFacts
public import IsaWitness.Release.Export.SvebUserFrameV1
public import IsaWitness.Release.Export.TwoRunActionFrame
public import IsaWitness.Release.Export.TwoRunBridge
public import IsaWitness.Release.Export.TwoRunCallStart
public import IsaWitness.Release.Export.TwoRunCardJoinKit
public import IsaWitness.Release.Export.TwoRunCardNoRetryG
public import IsaWitness.Release.Export.TwoRunEntryFetch
public import IsaWitness.Release.Export.TwoRunEntryInterruptedTwinPlaces
public import IsaWitness.Release.Export.TwoRunEntryInterruptedTwinShape
public import IsaWitness.Release.Export.TwoRunEntryReplayedMemory
public import IsaWitness.Release.Export.TwoRunFetchProjection
public import IsaWitness.Release.Export.TwoRunInterruptBtypeFree
public import IsaWitness.Release.Export.TwoRunInterruptDecoderReady
public import IsaWitness.Release.Export.TwoRunInterruptEntryIndexedSites
public import IsaWitness.Release.Export.TwoRunInterruptEntryInterruptedAfterReturn
public import IsaWitness.Release.Export.TwoRunInterruptGprReplay
public import IsaWitness.Release.Export.TwoRunInterruptHalf
public import IsaWitness.Release.Export.TwoRunInterruptHostReads
public import IsaWitness.Release.Export.TwoRunInterruptMid
public import IsaWitness.Release.Export.TwoRunInterruptOriginRegs
public import IsaWitness.Release.Export.TwoRunInterruptOriginScope
public import IsaWitness.Release.Export.TwoRunInterruptRegPair
public import IsaWitness.Release.Export.TwoRunInterruptReplay
public import IsaWitness.Release.Export.TwoRunInterruptRetire
public import IsaWitness.Release.Export.TwoRunMachineTop
public import IsaWitness.Release.Export.TwoRunMemPolicy
public import IsaWitness.Release.Export.TwoRunReachExec
public import IsaWitness.Release.Export.TwoRunRegAgree
public import IsaWitness.Release.Export.TwoRunReplayReady
public import IsaWitness.Release.Export.TwoRunSimdBank
public import IsaWitness.Release.Export.TwoRunSimdSteps
public import IsaWitness.Release.Export.TwoRunWalkCalleeFrame
public import IsaWitness.Release.Export.TwoRunWalkDirectReady
public import IsaWitness.Release.Export.TwoRunWalkLoadPost
public import IsaWitness.Release.Export.TwoRunWalkOpStepSys
public import IsaWitness.Release.Export.TwoRunWalkPair32LdpW
public import IsaWitness.Release.Export.TwoRunWalkPairOff
public import IsaWitness.Release.Export.TwoRunWalkProgress
public import IsaWitness.Release.Export.TwoRunWalkReadback
public import IsaWitness.Release.Export.TwoRunWalkRegionSteps
public import IsaWitness.Release.Export.TwoRunWalkReturn
public import IsaWitness.Release.Export.TwoRunWalkStorePost
public import IsaWitness.Release.Export.TwoRunWalkUnscaled
public import IsaWitness.Release.Export.TwoRunWalkValues
public import IsaWitness.Release.Export.TwoRunWriteReadyNormal
public import IsaWitness.Release.Export.TwoRunWriteReadyViewAF
public import IsaWitness.Release.Export.UserSveReached
public import IsaWitness.Release.Export.Walk.CallFrames
public import IsaWitness.Release.Export.Walk.Checks
public import IsaWitness.Release.Export.Walk.Site.Load
public import IsaWitness.Release.Export.Walk.Site.ReadReadyN
public import IsaWitness.Release.Export.Walk.Site.Store
public import IsaWitness.Release.Export.Walk.Straight
public import IsaWitness.Release.Interface.InstructionBytes
public import IsaWitness.Release.Interface.NormalLeaf
public import IsaWitness.Std.MemModel.Bridge.Export.EL0
public import IsaWitness.Std.MemModel.Bridge.Export.WalkDisj
public import IsaWitness.UserView.Interface.Abi
public import IsaWitness.Release.Export.TwoRunEntryInterruptedTwinJoin

/-! The conditions on a real start in which declared pages may be absent, without any word about tables, places or
marks. The rights of the pages of the twin are read off from what Linux allows. -/
@[expose] public noncomputable section
namespace IsaWitness.Release.Export.Entry.CallSafety.Claim
open IsaWitness.Release.Export.Walk IsaWitness.Release.Export.Walk.Region
open IsaWitness.Release.Export.Interrupt IsaWitness.Release.Export.Interrupt.Entry IsaWitness.Release.Export.Entry.Interrupted.TwinPlan
open IsaWitness.Release.Export.Entry.Interrupted.TwinKeys
open IsaWitness.Release.Export.CodeFetchView (codeWord)
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
set_option autoImplicit false
variable {c : Cfg}

/-- An address without a top byte that lies in the input range is in range for every access. -/
theorem plainRange {v : BitVec 64} (short : c.iaBits ≤ 55) (h : v.toNat < 2 ^ c.iaBits) (a : Translate.Access) :
    c.vaOutOfRange a v = false := by
  have up : upperHalf v = false := by
    change v.toNat.testBit 55 = false
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) short))
  unfold Cfg.vaOutOfRange
  simp only [up, Bool.false_eq_true, ite_false, field, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h, Nat.zero_mod]
  split <;> rfl

variable {t : State} {v : BitVec 64}

end IsaWitness.Release.Export.Entry.CallSafety.Claim
end
