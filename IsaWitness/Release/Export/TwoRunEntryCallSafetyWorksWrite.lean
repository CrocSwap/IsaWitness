/- SPDX-License-Identifier: Apache-2.0 -/
module
public meta import Lean.Elab.Tactic
public import IsaWitness.Release.Export.TwoRunEntryCallSafetyWorksRules
public import IsaWitness.Arch.Interface.Translate.View
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Cycle.Export.InstructionData.Proof.S3V2.Class
public import IsaWitness.Cycle.Export.InstructionData.Proof.S3V2.SeeRetryInv
public import IsaWitness.Cycle.Export.UserReadMapping
public import IsaWitness.Cycle.Interface.Kit
public import IsaWitness.Cycle.Interface.Outcome
public import IsaWitness.Cycle.Interface.S3.Hyp
public import IsaWitness.Cycle.Interface.S3.V2
public import IsaWitness.Cycle.Interface.SeeReset
public import IsaWitness.Cycle.Interface.StateFacts
public import IsaWitness.Cycle.Interface.UserCycleOk
public import IsaWitness.Forms.Export.InstructionData.PairAccess
public import IsaWitness.Forms.Export.Inventory
public import IsaWitness.ModelIface.Arch.Export.KitBitfieldM
public import IsaWitness.ModelIface.Arch.Export.S3Straddle
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.V22
public import IsaWitness.ModelIface.Arch.Interface.S3Fetch
public import IsaWitness.ModelIface.Arch.Interface.S3ProfileOff
public import IsaWitness.ModelIface.Core.Interface.Model
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.LocFrame.Restore
public import IsaWitness.ModelIface.Core.Interface.ModelFactsAdd.PairReads
public import IsaWitness.ModelIface.Step.Export.InstructionData.FlatAccess
public import IsaWitness.ModelIface.Step.Export.UserFetchPayload
public import IsaWitness.ModelIface.Step.Interface.S3ExecChain
public import IsaWitness.ModelIface.Step.Interface.S3ExecSet
public import IsaWitness.ModelIface.Step.Interface.S3MemHelpers
public import IsaWitness.ModelIface.Step.Interface.S3Undef
public import IsaWitness.ModelIface.Step.Interface.UserEndFrame
public import IsaWitness.Release.Export.CardMemArm
public import IsaWitness.Release.Export.CodeFetchView
public import IsaWitness.Release.Export.CycleKeepsUserOkDefs
public import IsaWitness.Release.Export.DrawsPure
public import IsaWitness.Release.Export.EntryFetchCfg
public import IsaWitness.Release.Export.FetchBackedDefs
public import IsaWitness.Release.Export.FormInventory
public import IsaWitness.Release.Export.GicPendingMono
public import IsaWitness.Release.Export.KitBranchFrame
public import IsaWitness.Release.Export.KitBranchStep
public import IsaWitness.Release.Export.KitL1Bitfield
public import IsaWitness.Release.Export.KitL1Frame
public import IsaWitness.Release.Export.KitL1Step
public import IsaWitness.Release.Export.KitL1Val
public import IsaWitness.Release.Export.KitLdpPostDefs
public import IsaWitness.Release.Export.KitLdpPostGpr
public import IsaWitness.Release.Export.KitLdpSp
public import IsaWitness.Release.Export.KitMemFacts
public import IsaWitness.Release.Export.KitStoreUGpr
public import IsaWitness.Release.Export.KitStoreUSpDefs
public import IsaWitness.Release.Export.KitStpGpr
public import IsaWitness.Release.Export.ReadReadyViewTc
public import IsaWitness.Release.Export.S3Rebuild
public import IsaWitness.Release.Export.S3RebuildMemFacts
public import IsaWitness.Release.Export.S3RebuildStart
public import IsaWitness.Release.Export.SeeResetViewFacts
public import IsaWitness.Release.Export.SvebBtypeEndFacts
public import IsaWitness.Release.Export.SvebCanon
public import IsaWitness.Release.Export.SvebCardKit
public import IsaWitness.Release.Export.SvebCycleFrame
public import IsaWitness.Release.Export.SvebCycleTaken
public import IsaWitness.Release.Export.SvebD2Arms
public import IsaWitness.Release.Export.SvebEnvRebuildFacts
public import IsaWitness.Release.Export.SvebLdpReadDefs
public import IsaWitness.Release.Export.SvebLeafFlags
public import IsaWitness.Release.Export.SvebSiteFrameDefs
public import IsaWitness.Release.Export.SvebSiteFrameFacts
public import IsaWitness.Release.Export.SvebSiteMemFacts
public import IsaWitness.Release.Export.SvebUserFrameV1
public import IsaWitness.Release.Export.TwoRunCardJoinKit
public import IsaWitness.Release.Export.TwoRunEntryCallSafetyStoreMapValue
public import IsaWitness.Release.Export.TwoRunEntryCallSafetyTransferOps
public import IsaWitness.Release.Export.TwoRunWalkProgress
public import IsaWitness.Release.Export.TwoRunWriteReadyViewAF
public import IsaWitness.Release.Export.Walk.Site.Load
public import IsaWitness.Release.Export.Walk.Site.ReadReadyN
public import IsaWitness.Release.Export.Walk.Site.Store
public import IsaWitness.Release.Interface.NormalLeaf
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.Cycle.Interface.InstrCycle
public import IsaWitness.Cycle.Interface.UserCycle
public import IsaWitness.Forms.Export.CardEncode
public import IsaWitness.Forms.Export.InstructionFacts.System.Missing11Extra
public import IsaWitness.Forms.Export.InstructionFacts.TwoRun.SAluShift
public import IsaWitness.Forms.Export.InstructionFacts.TwoRun.Witness
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreStmt
public import IsaWitness.ModelIface.Core.Export.CardProg
public import IsaWitness.ModelIface.Core.Export.ModelFacts
public import IsaWitness.ModelIface.Core.Export.TwoRunFacts
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubShift.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Core.Interface.Vocab.Kit.AddSubExtend.Extend.Defs
public import IsaWitness.ModelIface.Decode.Export.KitExtendM
public import IsaWitness.ModelIface.Step.Export.Dit
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.Internal.Dit.Run
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.Internal.S3UserSysCallsT.SysRegNonFp
public import IsaWitness.ModelIface.Step.Export.UserUserSysRegErr
public import IsaWitness.Release.Export.BranchOk
public import IsaWitness.Release.Export.CardBlArm
public import IsaWitness.Release.Export.CardBranchArm
public import IsaWitness.Release.Export.CardCycle
public import IsaWitness.Release.Export.FormsStepBranchDirect
public import IsaWitness.Release.Export.FormsStepBranchGcs
public import IsaWitness.Release.Export.KeyedSys
public import IsaWitness.Release.Export.KitL1Adrp
public import IsaWitness.Release.Export.KitL1Arm
public import IsaWitness.Release.Export.KitL1Bits
public import IsaWitness.Release.Export.KitL1Sp
public import IsaWitness.Release.Export.KitLdpPostFacts
public import IsaWitness.Release.Export.KitLoadFrame
public import IsaWitness.Release.Export.KitLoadR
public import IsaWitness.Release.Export.KitLoadUFacts
public import IsaWitness.Release.Export.KitLoadUGprFacts
public import IsaWitness.Release.Export.KitLoadVal
public import IsaWitness.Release.Export.KitStoreFrame
public import IsaWitness.Release.Export.KitStoreUMemDefs
public import IsaWitness.Release.Export.KitStpHalf
public import IsaWitness.Release.Export.KitStpW
public import IsaWitness.Release.Export.SingleFaultOrder
public import IsaWitness.Release.Export.SveV1ClosedFacts
public import IsaWitness.Release.Export.SvebLdpAgree
public import IsaWitness.Release.Export.SvebLdpAvoid
public import IsaWitness.Release.Export.SvebRetAvoid
public import IsaWitness.Release.Export.TwoRunBridge
public import IsaWitness.Release.Export.TwoRunCardNoRetryG
public import IsaWitness.Release.Export.TwoRunEntryCallSafetyCompareValue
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
public import IsaWitness.Release.Export.TwoRunWalkOpStepSys
public import IsaWitness.Release.Export.TwoRunWalkPair32LdpW
public import IsaWitness.Release.Export.TwoRunWalkPairOff
public import IsaWitness.Release.Export.TwoRunWalkReadback
public import IsaWitness.Release.Export.TwoRunWalkRegionSteps
public import IsaWitness.Release.Export.TwoRunWalkStorePost
public import IsaWitness.Release.Export.TwoRunWalkUnscaled
public import IsaWitness.Release.Export.TwoRunWriteReadyNormal
public import IsaWitness.Release.Export.UserSveReached
public import IsaWitness.Release.Export.Walk.CallFrames
public import IsaWitness.Release.Export.Walk.Checks
public import IsaWitness.Release.Export.Walk.Straight
public import IsaWitness.Chip.Interface.CycleData
public import IsaWitness.Cycle.Interface.S3.Scope
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.Internal.L3A.ChainWalk
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.Internal.L3A.TreeBacked
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.ChainReadOnly
public import IsaWitness.ModelIface.Arch.Export.UserChainWalk
public import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
public import IsaWitness.ModelIface.Step.Export.MappedWitness
public import IsaWitness.ModelIface.Step.Export.UserDebugRegisters
public import IsaWitness.ModelIface.Step.Export.UserMappedPage
public import IsaWitness.Release.Export.Assumptions.Premises
public import IsaWitness.Release.Export.Assumptions.PremisesFacts
public import IsaWitness.Release.Export.InstructionFacts.Instruction.Translation.TreeDisjoint

/-! What every generated proof of a function that writes one struct uses: checks that are made once, the value of a field, one lemma for each kind
of store, and the tactics for "the code computes what the model says". After a store the memory is again just "a memory that holds these contents". -/
@[expose] public noncomputable section
open IsaWitness.Release.Export.Walk IsaWitness.Release.Export.Walk.Region IsaWitness.Release.Export.Walk.OpStep
open IsaWitness.Release.Export.Walk.CalleeFrame
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
namespace IsaWitness.Release.Export.Entry.CallSafety.Claim.Memory.WriteGen

/-! ## Checks that are made once
The kernel needs about 12 s for the first word, or the first byte, of such a check and very little for each further one. So one check for all. -/

/-! ## The value of one field -/
/-! ## Bit by bit -/

/-! `min` and `max` as decisions; a division by a power of two as a shift. -/

/-! ## One store -/
open IsaWitness.Forms.Impl.LdstKit in
theorem data_b (g : Vector (BitVec 64) 31) (r : BitVec 5) (h : r.toNat < 31) {v : BitVec 64} (e : g[r.toNat] = v) :
    Sail.BitVec.castWidth (m := 1 * 8) (storeData 8 r (IsaWitness.Release.Export.KitL1.onGpr g)) = v.extractLsb' 0 8 :=
  (Sail.BitVec.castWidth_eq _).trans ((stored_byte g r h).trans (congrArg (fun z : BitVec 64 => z.extractLsb' 0 8) e))

/-! ### Two registers at once (`stp`): one store of both halves -/
open IsaWitness.Forms.Impl.LdstKit in
theorem half_x (g : Vector (BitVec 64) 31) (r : BitVec 5) (h : r.toNat < 31) {v : BitVec 64} (e : g[r.toNat] = v) :
    storeData 64 r (IsaWitness.Release.Export.KitL1.onGpr g) = v := (stored_x g r h).trans e
theorem two_x {a b x y : BitVec 64} (hx : a = x) (hy : b = y) : (IsaWitness.Release.Export.KitStp.stpLE a b : BitVec (16 * 8)) = IsaWitness.Release.Export.SvebM1b.pair16 x y := by
  subst hx hy
  exact stp_pair a b

/-! ## A struct and an array whose pointer and length are fields of the struct -/

end IsaWitness.Release.Export.Entry.CallSafety.Claim.Memory.WriteGen
end
