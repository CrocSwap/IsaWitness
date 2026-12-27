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
public import IsaWitness.Release.Export.TwoRunInterruptRegPair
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
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Memory.Internal.StorePair

/-! One quantity of a store installs its bytes through its own mapping.
For crossing pairs this applies independently to the two halves. -/
@[expose] public noncomputable section
namespace IsaWitness.Release.Export.Interrupt
open IsaWitness.Std (State)
open IsaWitness.Std.Translate IsaWitness.Std.Mem.Store
open IsaWitness.Std.Leak (el0WritePA?)
open IsaWitness.Release.Export.TwoRunActionFrame
open IsaWitness.ModelIface.Step.Export.PairRetrySupply
open IsaWitness.Std.UserView.Abi (VA)
set_option autoImplicit false
set_option maxRecDepth 20000

variable {s t r : State} {c : Cfg} {n al : Nat} {v : VA} {P : VA → Prop}

theorem pairOfScalar {x : BitVec (8 * n)} {res : Result} {ee : Bool}
    (h : StorePost s res ee n x t) : PairPost s res ee n x t := by
  obtain ⟨alt,mem,p,a,g,b,ok,regs,bytes,_,_,tail⟩ := h
  exact ⟨alt,mem,p,a,g,b,ok,regs,bytes,tail⟩

end IsaWitness.Release.Export.Interrupt
end
