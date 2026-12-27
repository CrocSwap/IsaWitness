/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunOSStandardObserverControls
public import IsaWitness.Arch.Interface.Translate.View
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.FormValid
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
public import IsaWitness.Forms.Export.CardEncode
public import IsaWitness.Forms.Export.InstructionData.PairAccess
public import IsaWitness.Forms.Export.InstructionFacts.TwoRun.SAluShift
public import IsaWitness.Forms.Export.InstructionFacts.TwoRun.Witness
public import IsaWitness.Forms.Export.Inventory
public import IsaWitness.ModelIface.Arch.Export.ArchFacts
public import IsaWitness.ModelIface.Arch.Export.CardArch
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Memory.Internal.StoreProof
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Translate.Internal.PropsWalk
public import IsaWitness.ModelIface.Arch.Export.S3Straddle
public import IsaWitness.ModelIface.Arch.Export.TagRead
public import IsaWitness.ModelIface.Arch.Export.UpdateResidual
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
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.LocFrame.Restore
public import IsaWitness.ModelIface.Core.Interface.ModelFactsAdd.PairReads
public import IsaWitness.ModelIface.Step.Export.C2
public import IsaWitness.ModelIface.Step.Export.CardAbort
public import IsaWitness.ModelIface.Step.Export.InstructionData.FlatAccess
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Decode.Memory.MemoryLoadTerminal
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Frame.Internal.SeeScope
public import IsaWitness.ModelIface.Step.Export.S3Prefix
public import IsaWitness.ModelIface.Step.Export.S3Straddle
public import IsaWitness.ModelIface.Step.Export.UserFetchPayload
public import IsaWitness.ModelIface.Step.Interface.S3ExecChain
public import IsaWitness.ModelIface.Step.Interface.S3ExecSet
public import IsaWitness.ModelIface.Step.Interface.S3MemHelpers
public import IsaWitness.ModelIface.Step.Interface.S3Undef
public import IsaWitness.ModelIface.Step.Interface.UserEndFrame
public import IsaWitness.Release.Export.BranchOk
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
public import IsaWitness.Release.Export.TwoRunBridge
public import IsaWitness.Release.Export.TwoRunCallStart
public import IsaWitness.Release.Export.TwoRunCardJoinKit
public import IsaWitness.Release.Export.TwoRunFetchProjection
public import IsaWitness.Release.Export.TwoRunInterruptBtypeFree
public import IsaWitness.Release.Export.TwoRunInterruptGprReplay
public import IsaWitness.Release.Export.TwoRunInterruptHalf
public import IsaWitness.Release.Export.TwoRunInterruptHostReads
public import IsaWitness.Release.Export.TwoRunInterruptMid
public import IsaWitness.Release.Export.TwoRunInterruptRegPair
public import IsaWitness.Release.Export.TwoRunInterruptReplay
public import IsaWitness.Release.Export.TwoRunInterruptRetire
public import IsaWitness.Release.Export.TwoRunMachineTop
public import IsaWitness.Release.Export.TwoRunMemPolicy
public import IsaWitness.Release.Export.TwoRunReachExec
public import IsaWitness.Release.Export.TwoRunRegAgree
public import IsaWitness.Release.Export.TwoRunReplayReady
public import IsaWitness.Release.Export.TwoRunWalkProgress
public import IsaWitness.Release.Export.TwoRunWalkReadback
public import IsaWitness.Release.Export.TwoRunWriteReadyViewAF
public import IsaWitness.Release.Export.Walk.Site.Load
public import IsaWitness.Release.Export.Walk.Site.ReadReadyN
public import IsaWitness.Release.Export.Walk.Site.Store
public import IsaWitness.Release.Interface.NormalLeaf
public import IsaWitness.Std.MemModel.Bridge.Export.EL0
public import IsaWitness.Std.MemModel.Bridge.Export.WalkDisj
import IsaWitness.ModelIface.Step.Export.TwoRunMidSubclass
import IsaWitness.ModelIface.Step.Export.UserEndFrame
import IsaWitness.ModelIface.Step.Export.S3SyncEnd
import IsaWitness.Forms.Export.InstructionFacts.Common.Data0

/-! The maintained control atoms, the EL0 ID view, and `Bridge.EL0.EL0` survive an ordinary cycle.
Register frames only: the cycle writes none of the eleven registers under the atoms other than
EDSCR (whose PipeAdv update preserves HDE and TDA), writes none of the ID view registers or
feature table, and preserves `PSTATE.nRW`. -/
@[expose] public noncomputable section
namespace IsaWitness.Release.Export.OS.Standard
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Cycle (kernelMaintainedCfgAtoms)
open IsaWitness.Release.Export.TwoRunReachExec
open IsaWitness.Release.Export.TwoRunReplayReady
open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts (agree_trans agree_of_frames)
open IsaWitness.Release.Export.Interrupt
open Sail ArmFull ArmFull.Functions
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

/-- The registers under the maintained atoms, other than EDSCR. -/
def quietRegs : List Loc :=
  [.bBitVec_32 .EDESR, .bBitVec_32 ._EDECCR, .bBitVec_64 .OSECCR_EL1, .bBitVec_32 .EDECR,
   .bBitVec_64 .MDSCR_EL1, .bBitVec_64 .PMBLIMITR_EL1, .bBitVec_64 .PMSCR_EL1,
   .bBitVec_64 .PMSCR_EL2, .bBool .SPESampleInFlight, .bBitVec_64 .BRBCR_EL1,
   .bBitVec_64 .BRBCR_EL2]

variable {s a t : State} {c : IsaWitness.Std.Translate.Cfg} {r q : Regs}

private theorem w64 (h : Agree quietRegs r q) (x : Bank_BitVec_64)
    (m : Loc.bBitVec_64 x ∈ quietRegs) : q.bank_BitVec_64 x = r.bank_BitVec_64 x := by
  have e := congrArg (fun z : Regs => z.bank_BitVec_64 x) (h _ m)
  simpa [Loc.copy] using! e.symm

private theorem w32 (h : Agree quietRegs r q) (x : Bank_BitVec_32)
    (m : Loc.bBitVec_32 x ∈ quietRegs) : q.bank_BitVec_32 x = r.bank_BitVec_32 x := by
  have e := congrArg (fun z : Regs => z.bank_BitVec_32 x) (h _ m)
  simpa [Loc.copy] using! e.symm

private theorem wBool (h : Agree quietRegs r q) (x : Bank_Bool)
    (m : Loc.bBool x ∈ quietRegs) : q.bank_Bool x = r.bank_Bool x := by
  have e := congrArg (fun z : Regs => z.bank_Bool x) (h _ m)
  simpa [Loc.copy] using! e.symm

/-- The atoms move along agreement of their registers and of the two
EDSCR halt fields. -/
theorem Soft.after (h : Soft s) (f : Agree quietRegs s.regs t.regs)
    (hde : _get_EDSCR_Type_HDE (Register._EDSCR.get t.regs) =
      _get_EDSCR_Type_HDE (Register._EDSCR.get s.regs))
    (tda : _get_EDSCR_Type_TDA (Register._EDSCR.get t.regs) =
      _get_EDSCR_Type_TDA (Register._EDSCR.get s.regs)) : Soft t := by
  have hde' : (t.regs.bank_BitVec_32 ._EDSCR).extractLsb' 14 1 =
      (s.regs.bank_BitVec_32 ._EDSCR).extractLsb' 14 1 := hde
  have tda' : (t.regs.bank_BitVec_32 ._EDSCR).extractLsb' 21 1 =
      (s.regs.bank_BitVec_32 ._EDSCR).extractLsb' 21 1 := tda
  intro x hx
  have old := h x hx
  simp only [kernelMaintainedCfgAtoms, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [Atom.holds] at old ⊢
  · rw [hde']; exact old
  · rw [tda']; exact old
  · rw [w32 f _ (by decide)]; exact old
  · rw [w32 f _ (by decide)]; exact old
  · rw [w64 f _ (by decide)]; exact old
  · rw [w32 f _ (by decide)]; exact old
  · rw [w32 f _ (by decide)]; exact old
  · rw [w32 f _ (by decide)]; exact old
  · rw [w32 f _ (by decide)]; exact old
  · rw [w64 f _ (by decide)]; exact old
  · rw [w64 f _ (by decide)]; exact old
  · rw [w64 f _ (by decide)]; exact old
  · rw [w64 f _ (by decide)]; exact old
  · rw [w64 f _ (by decide)]; exact old
  · rw [wBool f _ (by decide)]; exact old
  · rw [w64 f _ (by decide)]; exact old
  · rw [w64 f _ (by decide)]; exact old

/-- The registers under the EL0 ID view. -/
def idRegs : List Loc :=
  [.bBitVec_64 .CTR_EL0, .bBitVec_64 .DCZID_EL0, .bBitVec_64 .CNTFRQ_EL0, .field .FeatureImpl]

end IsaWitness.Release.Export.OS.Standard
end
