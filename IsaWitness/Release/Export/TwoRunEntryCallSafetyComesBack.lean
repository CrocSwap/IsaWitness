/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Arch.Interface.Translate.View
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.Cycle.Export.InstructionData.Proof.S3V2.Class
public import IsaWitness.Cycle.Export.InstructionData.Proof.S3V2.SeeRetryInv
public import IsaWitness.Cycle.Export.UserReadMapping
public import IsaWitness.Cycle.Interface.InstrCycle
public import IsaWitness.Cycle.Interface.Kit
public import IsaWitness.Cycle.Interface.Outcome
public import IsaWitness.Cycle.Interface.S3.Hyp
public import IsaWitness.Cycle.Interface.S3.V2
public import IsaWitness.Cycle.Interface.SeeReset
public import IsaWitness.Cycle.Interface.StateFacts
public import IsaWitness.Cycle.Interface.UserCycle
public import IsaWitness.Cycle.Interface.UserCycleOk
public import IsaWitness.Forms.Export.CardEncode
public import IsaWitness.Forms.Export.InstructionData.PairAccess
public import IsaWitness.Forms.Export.InstructionFacts.System.Missing11Extra
public import IsaWitness.Forms.Export.InstructionFacts.TwoRun.SAluShift
public import IsaWitness.Forms.Export.InstructionFacts.TwoRun.Witness
public import IsaWitness.Forms.Export.Inventory
public import IsaWitness.ModelIface.Arch.Export.S3Straddle
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.V22
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreStmt
public import IsaWitness.ModelIface.Arch.Interface.S3Fetch
public import IsaWitness.ModelIface.Arch.Interface.S3ProfileOff
public import IsaWitness.ModelIface.Core.Export.CardProg
public import IsaWitness.ModelIface.Core.Export.ModelFacts
public import IsaWitness.ModelIface.Core.Export.TwoRunFacts
public import IsaWitness.ModelIface.Core.Interface.Model
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubShift.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.LocFrame.Restore
public import IsaWitness.ModelIface.Core.Interface.ModelFactsAdd.PairReads
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Core.Interface.Vocab.Kit.AddSubExtend.Extend.Defs
public import IsaWitness.ModelIface.Decode.Export.KitExtendM
public import IsaWitness.ModelIface.Step.Export.Dit
public import IsaWitness.ModelIface.Step.Export.InstructionData.FlatAccess
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.Internal.Dit.Run
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.Internal.S3UserSysCallsT.SysRegNonFp
public import IsaWitness.ModelIface.Step.Export.UserFetchPayload
public import IsaWitness.ModelIface.Step.Export.UserUserSysRegErr
public import IsaWitness.ModelIface.Step.Interface.S3ExecChain
public import IsaWitness.ModelIface.Step.Interface.S3ExecSet
public import IsaWitness.ModelIface.Step.Interface.S3MemHelpers
public import IsaWitness.ModelIface.Step.Interface.S3Undef
public import IsaWitness.ModelIface.Step.Interface.UserEndFrame
public import IsaWitness.Release.Export.BranchOk
public import IsaWitness.Release.Export.CardBlArm
public import IsaWitness.Release.Export.CardBranchArm
public import IsaWitness.Release.Export.CardCycle
public import IsaWitness.Release.Export.CardMemArm
public import IsaWitness.Release.Export.CodeFetchView
public import IsaWitness.Release.Export.CycleKeepsUserOkDefs
public import IsaWitness.Release.Export.DrawsPure
public import IsaWitness.Release.Export.EntryFetchCfg
public import IsaWitness.Release.Export.FetchBackedDefs
public import IsaWitness.Release.Export.FormInventory
public import IsaWitness.Release.Export.FormsStepBranchDirect
public import IsaWitness.Release.Export.FormsStepBranchGcs
public import IsaWitness.Release.Export.GicPendingMono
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
public import IsaWitness.Release.Export.KitLoadR
public import IsaWitness.Release.Export.KitLoadUFacts
public import IsaWitness.Release.Export.KitLoadUGprFacts
public import IsaWitness.Release.Export.KitLoadVal
public import IsaWitness.Release.Export.KitMemFacts
public import IsaWitness.Release.Export.KitStoreFrame
public import IsaWitness.Release.Export.KitStoreUGpr
public import IsaWitness.Release.Export.KitStoreUMemDefs
public import IsaWitness.Release.Export.KitStoreUSpDefs
public import IsaWitness.Release.Export.KitStpGpr
public import IsaWitness.Release.Export.KitStpHalf
public import IsaWitness.Release.Export.KitStpW
public import IsaWitness.Release.Export.ReadReadyViewTc
public import IsaWitness.Release.Export.S3Rebuild
public import IsaWitness.Release.Export.S3RebuildMemFacts
public import IsaWitness.Release.Export.S3RebuildStart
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
public import IsaWitness.Release.Export.TwoRunBridge
public import IsaWitness.Release.Export.TwoRunCardJoinKit
public import IsaWitness.Release.Export.TwoRunCardNoRetryG
public import IsaWitness.Release.Export.TwoRunInterruptBtypeFree
public import IsaWitness.Release.Export.TwoRunInterruptGprReplay
public import IsaWitness.Release.Export.TwoRunInterruptRegPair
public import IsaWitness.Release.Export.TwoRunInterruptReplay
public import IsaWitness.Release.Export.TwoRunMemPolicy
public import IsaWitness.Release.Export.TwoRunRegAgree
public import IsaWitness.Release.Export.TwoRunSimdBank
public import IsaWitness.Release.Export.TwoRunSimdSteps
public import IsaWitness.Release.Export.TwoRunWalkCalleeFrame
public import IsaWitness.Release.Export.TwoRunWalkLoadPost
public import IsaWitness.Release.Export.TwoRunWalkPair32LdpW
public import IsaWitness.Release.Export.TwoRunWalkPairOff
public import IsaWitness.Release.Export.TwoRunWalkProgress
public import IsaWitness.Release.Export.TwoRunWalkReadback
public import IsaWitness.Release.Export.TwoRunWalkRegionSteps
public import IsaWitness.Release.Export.TwoRunWalkStorePost
public import IsaWitness.Release.Export.TwoRunWalkUnscaled
public import IsaWitness.Release.Export.TwoRunWriteReadyNormal
public import IsaWitness.Release.Export.TwoRunWriteReadyViewAF
public import IsaWitness.Release.Export.UserSveReached
public import IsaWitness.Release.Export.Walk.CallFrames
public import IsaWitness.Release.Export.Walk.Checks
public import IsaWitness.Release.Export.Walk.Site.Load
public import IsaWitness.Release.Export.Walk.Site.ReadReadyN
public import IsaWitness.Release.Export.Walk.Site.Store
public import IsaWitness.Release.Export.Walk.Straight
public import IsaWitness.Release.Interface.NormalLeaf
public import IsaWitness.Release.Export.TwoRunWalkOpStepSys
public import IsaWitness.Release.Export.TwoRunWalkReturn

/-! A certified function comes back to its caller. A certificate speaks of a function that returns to an address outside
the program (`E.ret`). `comesBack` uses it for a call inside a program: `only` hides all code but that of the callee, so pc + 4
is outside. The theorem then says that the caller's next instruction is ready to run. It works for every
certificate that says `Returns`, `comesBackSome` for one that says `Stops`. The function may loop. Not for recursion: there pc + 4 lies inside the function, and `Code.returnsTo` is false. -/
open IsaWitness.Release.Export.Walk (Ready)
@[expose] public noncomputable section
/-! ## 0. A bare step is a user step
Copied from Walk/Inverted.lean: its `open` lines, its limits and instances, and the proof of `Ready.invertedWith`.
Only the end is new. Its own namespace keeps these instances away from the rest, and avoids a second name for the last instance.
Do NOT add it to Inverted.lean: NopRetry, RecordedLift and so nearly all of CallSafety would be built again. -/
namespace IsaWitness.Release.Export.Walk.Bare
open IsaWitness.Release.Export.CodeFetchView (codeWord)
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release IsaWitness.Std.Translate
open IsaWitness.Release.Export.CardCycle IsaWitness.Release.Export.CardCore
open IsaWitness.Release.Export.CardProgress
open IsaWitness.Release.Export.CardNoRetry IsaWitness.Release.Export.Retry
open IsaWitness.Release.Export.S3Rebuild
open Sail ArmFull ArmFull.Functions
open IsaWitness.Forms.Impl
open IsaWitness.Release.Export.FormInventory (fullInventory)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2500000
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
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.s3V2Top_Leaves
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
attribute [local instance]
  IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreCompose
attribute [local instance]
  IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreComposeMono
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3Interrupt
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3SyncEnd
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

local instance bareFacts : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  IsaWitness.Release.s3V2Facts_of_remaining IsaWitness.Release.Export.FormInventory.fullInstance rfl

end IsaWitness.Release.Export.Walk.Bare

namespace IsaWitness.Release.Export.Entry.CallSafety.Claim
open IsaWitness.Release.Export.Walk IsaWitness.Release.Export.Walk.Region IsaWitness.Release.Export.Walk.OpStep IsaWitness.Release.Export.Walk.CalleeFrame
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Translate (el0ReadByte?)                       -- carryFetch
open IsaWitness.Release.Export.FormInventory (fullInventory)       -- land
open KitMem S3Rebuild S3RebuildCfg SvebM1b                         -- land: `OwnWritesView`, `TagClosed`; proof: `rebuildAvoid`
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts              -- for `el0ReadByte_seeReset`
set_option autoImplicit false

/-! ## 1. Statements -/

/-! ## 2. The small view -/

-- Two lists: induction on `fs` alone fails, because `fs` also stands in `only E fs next`.

/-! ## 3. Two facts about one state -/

/-! `Bare.userCycle` (section 0) is the second one. -/

/-! ## 4. The last step -/

/-! ## 5. The theorem: four small lemmas and one assembly -/

end IsaWitness.Release.Export.Entry.CallSafety.Claim
end
