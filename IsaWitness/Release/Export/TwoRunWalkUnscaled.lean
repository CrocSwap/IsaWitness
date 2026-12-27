/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.KitBranchFrame
import IsaWitness.Release.Export.UserSveReached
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
public import IsaWitness.Release.Export.KitBranchStep
public import IsaWitness.Release.Export.KitL1Frame
public import IsaWitness.Release.Export.KitL1Step
public import IsaWitness.Release.Export.KitL1Val
public import IsaWitness.Release.Export.KitLdpPostDefs
public import IsaWitness.Release.Export.KitLdpPostGpr
public import IsaWitness.Release.Export.KitLdpSp
public import IsaWitness.Release.Export.KitLoadVal
public import IsaWitness.Release.Export.KitMemFacts
public import IsaWitness.Release.Export.KitStoreUGpr
public import IsaWitness.Release.Export.KitStoreUMemDefs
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
public import IsaWitness.Release.Export.TwoRunWalkProgress
public import IsaWitness.Release.Export.TwoRunWriteReadyViewAF
public import IsaWitness.Release.Export.Walk.Site.Load
public import IsaWitness.Release.Export.Walk.Site.ReadReadyN
public import IsaWitness.Release.Export.Walk.Site.Store
public import IsaWitness.Release.Export.Walk.Straight
public import IsaWitness.Release.Interface.NormalLeaf

open IsaWitness.Release.Export.SvebM1b (BtiShape)
open IsaWitness.Release.Export.Walk (Ready)
open IsaWitness.Release.Export.KitLdpPost (baseVal)
open IsaWitness.Release.Export.KitLoad (plannedReadU_run)
open IsaWitness.Release.Export.SvebM1b (PlannedReadPost reachFetchHyp run_bump run_choose run_peek run_setRegs run_skip run_test site_view)
open IsaWitness.Release.Export.Walk (AtExec)
@[expose] public noncomputable section
namespace IsaWitness.Release.Export.Walk
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release IsaWitness.Std.Translate
open IsaWitness.Release.Export.SvebM1b
open IsaWitness.Release.Export.CycleKeepsUserSplitPT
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
open Forms.LoadStore KitLoad KitLdpPost
open IsaWitness.Forms.Impl.LdstKit (dbytes loadVal)
open IsaWitness.Std.Mem.Store
open IsaWitness.Release.Export.Walk.Site

theorem loadRunWithTag (site₁ site₂ : Nat) (tc : Bool) (dsz regsz : Nat) (sg : Bool) (Rn Rt : BitVec 5) (off : BitVec 64)
    (s : State) (hsp : Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad s.regs = false)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (P : BitVec (IsaWitness.Forms.Impl.LdstKit.dbytes dsz * 8) → State → State → Prop)
    (hcall : ∀ (st : State) (Dc : AccessDescriptor), st.regs = s.regs → st.mem = s.mem →
      ∃ v t, (Call.mem (Mem.Call.read (IsaWitness.Release.Export.KitLdpPost.baseVal Rn s.regs +
          off) (IsaWitness.Forms.Impl.LdstKit.dbytes dsz)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false tc Dc
              s.regs))).run st =
          .ok v t ∧ P v st t) :
    ∃ st v t1 t, st.regs = s.regs ∧ st.mem = s.mem ∧ P v st t1 ∧
      (IsaWitness.Forms.Impl.LdstKit.loadProg site₁ site₂ dsz regsz sg Rn Rt off false false false tc).run s = .ok () t ∧
      t.mem = t1.mem ∧
      t.regs = loadRegs Rt (IsaWitness.Forms.Impl.LdstKit.loadVal dsz regsz sg
        (Sail.BitVec.castWidth v)) t1.regs := by
  obtain ⟨s1, h1, r1, m1⟩ := run_bump site₁ s
  obtain ⟨s2, h2, r2, m2⟩ := run_bump site₂ s1
  obtain ⟨D, s3, h3, r3, m3⟩ := run_choose 769 _ hpure s2
  obtain ⟨s4, h4, r4, m4⟩ := run_skip IsaWitness.Forms.Impl.Mem.accSites s3
  have e4 : s4.regs = s.regs := by rw [r4, r3, r2, r1]
  have f4 : s4.mem = s.mem := by rw [m4, m3, m2, m1]
  obtain ⟨s5, h5, r5, m5⟩ := IsaWitness.Release.Export.KitLdpPost.run_baseProg Rn s4 (fun h => by rw [e4]; exact hsp h)
  obtain ⟨v, t1, hc, hP⟩ := hcall s5 D (r5.trans e4) (m5.trans f4)
  refine ⟨s5, v, t1, { t1 with regs := loadRegs Rt (IsaWitness.Forms.Impl.LdstKit.loadVal dsz
    regsz sg (Sail.BitVec.castWidth v)) t1.regs }, r5.trans e4, m5.trans f4, hP, ?_, rfl, rfl⟩
  unfold IsaWitness.Forms.Impl.LdstKit.loadProg
  rw [h1, h2]
  unfold IsaWitness.Forms.Impl.Mem.accGPRProg
  rw [h3, h4, run_peek]
  rw [h5]
  rw [run_call _ _ _ v t1 (by rw [e4]; exact hc)]
  simp only [IsaWitness.Forms.Impl.LdstKit.wbTail, Bool.false_eq_true, ↓reduceIte]
  unfold IsaWitness.Forms.Impl.LdstKit.setX IsaWitness.Forms.Impl.LdstKit.speTail
  rw [run_setRegs, run_test]
  split
  · rename_i hs
    rw [run_setRegs]
    simp only [loadRegs] at hs ⊢
    simp only [hs, ↓reduceIte]
    rfl
  · rename_i hs
    simp only [loadRegs] at hs ⊢
    simp only [Bool.not_eq_true] at hs
    simp only [hs, Bool.false_eq_true, ↓reduceIte]
    rfl

theorem unscaledRun (dsz regsz : Nat) (sg : Bool) (Rn Rt : BitVec 5) (off : BitVec 64)
    (s : State) (hsp : Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad s.regs = false)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (P : BitVec (IsaWitness.Forms.Impl.LdstKit.dbytes dsz * 8) → State → State → Prop)
    (hcall : ∀ (st : State) (Dc : AccessDescriptor), st.regs = s.regs → st.mem = s.mem →
      ∃ v t, (Call.mem (Mem.Call.read (IsaWitness.Release.Export.KitLdpPost.baseVal Rn s.regs +
          off) (IsaWitness.Forms.Impl.LdstKit.dbytes dsz)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false (Rn.toNat != 31) Dc
              s.regs))).run st =
          .ok v t ∧ P v st t) :
    ∃ st v t1 t, st.regs = s.regs ∧ st.mem = s.mem ∧ P v st t1 ∧
      (IsaWitness.Forms.Impl.LdstKit.loadProg 4614 4615 dsz regsz sg Rn Rt off false false false (Rn.toNat != 31)).run s = .ok () t ∧
      t.mem = t1.mem ∧
      t.regs = loadRegs Rt (IsaWitness.Forms.Impl.LdstKit.loadVal dsz regsz sg
        (Sail.BitVec.castWidth v)) t1.regs :=
  loadRunWithTag 4614 4615 (Rn.toNat != 31) dsz regsz sg Rn Rt off s hsp hpure P hcall

theorem loadRegs_all (rt : BitVec 5) (v : BitVec 64) (r : Regs) :
    (loadRegs rt v r).gpr = r.gpr.setIfInBounds rt.toNat v := by
  by_cases h : rt.toNat = 31
  · have hw : (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 rt v r).gpr = r.gpr := by
      simp [IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64, h]
    have hs : ∀ q : Regs, (IsaWitness.Forms.Impl.LdstKit.speGPR q).gpr = q.gpr := fun _ => rfl
    unfold loadRegs
    dsimp only
    split <;> simp [hs, hw, h, Vector.setIfInBounds, Array.setIfInBounds]
  · exact loadRegs_gpr rt v r h

end IsaWitness.Release.Export.Walk
end
