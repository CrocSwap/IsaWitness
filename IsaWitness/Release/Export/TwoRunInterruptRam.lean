/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.UserView.Interface.Abi
public import IsaWitness.Arch.Interface.Translate.View
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Cycle.Export.InstructionData.Proof.S3V2.Class
public import IsaWitness.Cycle.Export.InstructionData.Proof.S3V2.SeeRetryInv
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Syndrome.SeeProjectionCore
public import IsaWitness.Cycle.Export.UserReadMapping
public import IsaWitness.Cycle.Interface.Kit
public import IsaWitness.Cycle.Interface.Outcome
public import IsaWitness.Cycle.Interface.S3.Hyp
public import IsaWitness.Cycle.Interface.S3.V2
public import IsaWitness.Cycle.Interface.SeeReset
public import IsaWitness.Cycle.Interface.StateFacts
public import IsaWitness.Cycle.Interface.UserCycleOk
public import IsaWitness.Cycle.Interface.UserMemFetch
public import IsaWitness.Forms.Export.InstructionData.PairAccess
public import IsaWitness.Forms.Export.Inventory
public import IsaWitness.ModelIface.Arch.Export.ArchFacts
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Memory.Internal.StorePair
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Translate.Internal.PropsWalk
public import IsaWitness.ModelIface.Arch.Export.S3Straddle
public import IsaWitness.ModelIface.Arch.Export.UpdateResidual
public import IsaWitness.ModelIface.Arch.Export.UserAttrs
public import IsaWitness.ModelIface.Arch.Export.UserReadPlanView
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.V22
public import IsaWitness.ModelIface.Arch.Interface.S3Fetch
public import IsaWitness.ModelIface.Arch.Interface.S3ProfileOff
public import IsaWitness.ModelIface.Core.Interface.Model
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.LocFrame.Restore
public import IsaWitness.ModelIface.Core.Interface.ModelFactsAdd.PairReads
public import IsaWitness.ModelIface.Step.Export.CardAbort
public import IsaWitness.ModelIface.Step.Export.InstructionData.FlatAccess
public import IsaWitness.ModelIface.Step.Export.S3Prefix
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
public import IsaWitness.Release.Export.KitL1Frame
public import IsaWitness.Release.Export.KitL1Sp
public import IsaWitness.Release.Export.KitL1Step
public import IsaWitness.Release.Export.KitL1Val
public import IsaWitness.Release.Export.KitLdpPostDefs
public import IsaWitness.Release.Export.KitLdpPostGpr
public import IsaWitness.Release.Export.KitLdpSp
public import IsaWitness.Release.Export.KitMemDefsFacts
public import IsaWitness.Release.Export.KitMemFacts
public import IsaWitness.Release.Export.KitStoreUGpr
public import IsaWitness.Release.Export.KitStoreUSpDefs
public import IsaWitness.Release.Export.KitStpGpr
public import IsaWitness.Release.Export.ReadReadyViewTc
public import IsaWitness.Release.Export.S3Rebuild
public import IsaWitness.Release.Export.S3RebuildMemFacts
public import IsaWitness.Release.Export.S3RebuildStart
public import IsaWitness.Release.Export.SeeResetViewFacts
public import IsaWitness.Release.Export.SveV1ClosedFacts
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
public import IsaWitness.Release.Export.TwoRunActionFrame
public import IsaWitness.Release.Export.TwoRunCardJoinKit
public import IsaWitness.Release.Export.TwoRunFetchProjection
public import IsaWitness.Release.Export.TwoRunMachineTop
public import IsaWitness.Release.Export.TwoRunReachExec
public import IsaWitness.Release.Export.TwoRunRegAgree
public import IsaWitness.Release.Export.TwoRunWalkProgress
public import IsaWitness.Release.Export.TwoRunWalkReadback
public import IsaWitness.Release.Export.TwoRunWriteReadyViewAF
public import IsaWitness.Release.Export.Walk.Site.Load
public import IsaWitness.Release.Export.Walk.Site.ReadReadyN
public import IsaWitness.Release.Export.Walk.Site.Store
public import IsaWitness.Release.Interface.NormalLeaf
public import IsaWitness.Release.Export.TwoRunInterruptPaired
public import IsaWitness.ModelIface.Arch.Export.AddressBound
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Decode.Memory.Internal.LoadData
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Translation.FetchReadAgree

/-! The RAM premises of the memory call nodes, from backing of the translated bytes. A successful
aligned translation inside one quantity reaches its bytes lane by lane, so byte facts about
translated user addresses give the facts the nodes ask of the whole access. -/
@[expose] public noncomputable section
open IsaWitness.Cycle.Proof.User.Translation (okResult_some)
namespace IsaWitness.Release.Export.Interrupt
open IsaWitness.Std (State)
open IsaWitness.Std.Translate IsaWitness.Std.Mem.Store
open IsaWitness.Std.Cycle (BackedRam)
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)
open IsaWitness.Cycle.Proof.User.Translation (okResult_some)
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
open IsaWitness.Std.UserView.Abi (VA)
set_option autoImplicit false
set_option maxRecDepth 20000

variable {s : State} {v : VA} {c : Cfg} {acc : ArmFull.AccessDescriptor} {n : Nat}

/-- A leaf update removes no byte. -/
theorem applyUpdate_isSome (ee : Bool) (m : Std.ExtHashMap Nat (BitVec 8))
    (u : Option LeafUpdate) {x : Nat} (h : (m.get? x).isSome = true) :
    ((applyUpdate ee m u).get? x).isSome = true := by
  cases u with
  | none => exact h
  | some u =>
    unfold applyUpdate
    generalize List.range 8 = l
    induction l generalizing m with
    | nil => exact h
    | cons i l ih =>
      apply ih
      rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
      split
      · rfl
      · rw [← Std.ExtHashMap.get?_eq_getElem?]; exact h

/-! The premises in the form the paired nodes take them. -/

end IsaWitness.Release.Export.Interrupt
end
