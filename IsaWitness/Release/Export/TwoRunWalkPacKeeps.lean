/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.Internal.S3Pac.Body
public import IsaWitness.ModelIface.Step.Export.C2
public import IsaWitness.Release.Export.InstructionFacts.Instruction.Translation.TreeDisjoint
public import IsaWitness.Chip.Interface.CycleData
public import IsaWitness.Cycle.Interface.StateFacts
public import IsaWitness.Release.Export.Assumptions.Premises
public import IsaWitness.Release.Export.Assumptions.PremisesFacts
public import IsaWitness.Release.Export.SveV1ClosedFacts
public import IsaWitness.Base.Tools.InputDecide
public import IsaWitness.ModelIface.Core.Export.ModelFacts
public import IsaWitness.Release.Export.SveV1.Step
public import IsaWitness.Release.Export.WalkCongr
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.Internal.S3Pac.Prefix
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Internal.Trace.Leak.Walk.Regime
public import IsaWitness.Arch.Interface.Translate.View
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Cycle.Export.InstructionData.Proof.S3V2.Class
public import IsaWitness.Cycle.Export.InstructionData.Proof.S3V2.SeeRetryInv
public import IsaWitness.Cycle.Export.UserReadMapping
public import IsaWitness.Cycle.Interface.InstrCycle
public import IsaWitness.Cycle.Interface.Kit
public import IsaWitness.Cycle.Interface.Outcome
public import IsaWitness.Cycle.Interface.S3.Hyp
public import IsaWitness.Cycle.Interface.S3.V2
public import IsaWitness.Cycle.Interface.SeeReset
public import IsaWitness.Cycle.Interface.UserCycle
public import IsaWitness.Cycle.Interface.UserCycleOk
public import IsaWitness.Forms.Export.InstructionData.PairAccess
public import IsaWitness.Forms.Export.InstructionFacts.System.Missing11Extra
public import IsaWitness.Forms.Export.Inventory
public import IsaWitness.ModelIface.Arch.Export.S3Straddle
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.V22
public import IsaWitness.ModelIface.Arch.Interface.S3Fetch
public import IsaWitness.ModelIface.Arch.Interface.S3ProfileOff
public import IsaWitness.ModelIface.Core.Interface.Model
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.LocFrame.Restore
public import IsaWitness.ModelIface.Core.Interface.ModelFactsAdd.PairReads
public import IsaWitness.ModelIface.Core.Interface.Vocab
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
public import IsaWitness.Release.Export.SvebLdpAgree
public import IsaWitness.Release.Export.SvebLdpAvoid
public import IsaWitness.Release.Export.SvebLdpReadDefs
public import IsaWitness.Release.Export.SvebLeafFlags
public import IsaWitness.Release.Export.SvebRetAvoid
public import IsaWitness.Release.Export.SvebSiteFrameDefs
public import IsaWitness.Release.Export.SvebSiteFrameFacts
public import IsaWitness.Release.Export.SvebSiteMemFacts
public import IsaWitness.Release.Export.SvebUserFrameV1
public import IsaWitness.Release.Export.TwoRunCardJoinKit
public import IsaWitness.Release.Export.TwoRunCardNoRetryG
public import IsaWitness.Release.Export.TwoRunRegAgree
public import IsaWitness.Release.Export.TwoRunWalkProgress
public import IsaWitness.Release.Export.TwoRunWalkReadback
public import IsaWitness.Release.Export.TwoRunWalkRegionSteps
public import IsaWitness.Release.Export.TwoRunWalkUnscaled
public import IsaWitness.Release.Export.TwoRunWriteReadyViewAF
public import IsaWitness.Release.Export.UserSveReached
public import IsaWitness.Release.Export.Walk.CallFrames
public import IsaWitness.Release.Export.Walk.Checks
public import IsaWitness.Release.Export.Walk.Site.Load
public import IsaWitness.Release.Export.Walk.Site.ReadReadyN
public import IsaWitness.Release.Export.Walk.Site.Store
public import IsaWitness.Release.Interface.NormalLeaf
public import IsaWitness.ModelIface.Step.Export.UserPacFail
public import IsaWitness.ModelIface.Arch.Export.S3PacWpDet
public import IsaWitness.Release.Export.TwoRunWalkPacSteps
public import IsaWitness.ModelIface.Step.Export.RetWriteKeep
public import IsaWitness.Release.Export.HostRegime
public import IsaWitness.Release.Export.TwoRunNop

/-! Every step keeps the signing key and the settings. NOP and BTI as steps that say so. -/
open IsaWitness.Release.Export.Walk (Ready)
open IsaWitness.ModelIface.Step.Pac (Ends NotTrapped ends_bind same_rc tail_off)
open IsaWitness.Release.Export.CycleKeepsUser (agree_comp agree_seeReset)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall userPcall_at_exec userPcall_det)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (callOkUnder_scallPT hk_exc retryScopePT runScopePT scallPT)
open IsaWitness.Release.Export.MemReadCallOk (memReadP_callOkUnder_userPcall memRead_callOkUnder_userPcall)
open IsaWitness.Release.Export.ProfileCallOk (profileWs)
open IsaWitness.Release.Export.S3Rebuild (Start)
open IsaWitness.Release.Export.SvebM1b (formAvoidsOkPL_of_checkL form_mem_filter reachFetchHyp writesOkL)
open IsaWitness.Release.Export.Walk (candidates pathCalls)
@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-! ## PACIASP and AUTIASP with any value in X30 -/
namespace IsaWitness.Release.Export.Walk.Pac
set_option autoImplicit false
set_option maxHeartbeats 3500000
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.ModelIface.Step.S3Pac
variable [IsaWitness.ModelIface.Step.StepFacts] [hWpDet : IsaWitness.ModelIface.Arch.S3PacWpDet.Facts]

end IsaWitness.Release.Export.Walk.Pac

/-! ## The key stays the same across other instructions -/
section
namespace IsaWitness.Release.Export.Walk.Pac
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release IsaWitness.Std.Translate
open IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Std.Cycle.InstrFrame
open IsaWitness.Cycle.Proof.S3V2
open IsaWitness.Std.TwoRun
open IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Release.Export.CodeFetchView
open IsaWitness.Release.Export.Assumptions
open IsaWitness.Forms.System.Missing11
open IsaWitness.Release.Export.FormInventory (fullInventory)
open IsaWitness.Release.Export.SvebM1b
open IsaWitness.Release.Export.CycleKeepsUser
open IsaWitness.Release.Export.CycleKeepsUserOk
open IsaWitness.Release.Export.CycleKeepsUserSplitPT
open IsaWitness.Release.Export.S3Rebuild
open IsaWitness.Release.Export.S3RebuildCfg
open IsaWitness.Release.Export.S3RebuildMem
open IsaWitness.Release.Export.KitMem
open IsaWitness.Release.Export.CardCycle
open IsaWitness.Release.Export.CardProgress
open IsaWitness.Release.Export.CardNoRetryG
open IsaWitness.Release.Export.Walk.Region
open Sail ArmFull ArmFull.Functions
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

open IsaWitness.Release.Export.MemReadCallOk IsaWitness.Release.Export.ProfileCallOk


/-! ### One cycle of PACIASP or AUTIASP, whatever X30 holds -/
theorem frames_pre (k : Int) (b : Bool) (a : Vector (BitVec 64) 5) :
    Footprint.Frames [.bInt .SEE, .field .BTypeCompatible, .field .RC]
      (fun q => Register.RC.set a (Register.BTypeCompatible.set b (Register.SEE.set k q))) := by
  intro r
  simp only [Footprint.restore, List.foldl, Loc.copy, Register.SEE, Regs.ref_Int, Register.RC, Register.BTypeCompatible]
  congr 1
  funext x
  by_cases h : x = .SEE <;> simp [h, RegMap.set]

/-- What the kernel must keep does not speak about these three registers. -/
theorem kmc_scratch {r : Regs} (k : Int) (b : Bool) (v : Vector (BitVec 64) 5) (h : KernelMaintainedCfg r) :
    KernelMaintainedCfg (Register.RC.set v (Register.BTypeCompatible.set b (Register.SEE.set k r))) := by
  obtain ⟨atoms, ed, mair, e0⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ha
    have was := atoms a ha
    simp only [kernelMaintainedCfgAtoms, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact was
  · exact ed
  · exact IsaWitness.Release.Export.HostRegime.mair_congr mair rfl rfl rfl rfl rfl rfl
  · unfold EL0E0pd1 at e0 ⊢
    exact e0

/-- The scratch registers that the decoder and the signing unit use do not matter for the state in which an instruction runs. -/
theorem execW_scratch {sX t : State} (hW : ExecW sX sX) (k : Int) (b : Bool) (a : Vector (BitVec 64) 5)
    (hr : t.regs = Register.RC.set a (Register.BTypeCompatible.set b (Register.SEE.set k sX.regs)))
    (hm : t.mem = sX.mem) (htg : t.tags = sX.tags) : ExecW sX t := by
  let F : Footprint := [.bInt .SEE, .field .BTypeCompatible, .field .RC]
  let g : Regs → Regs := fun q => Register.RC.set a (Register.BTypeCompatible.set b (Register.SEE.set k q))
  have hfr : Footprint.Frames F g := frames_pre k b a
  have hgu : g sX.regs = t.regs := hr.symm
  have dis : ∀ {ls : List Loc}, (∀ k ∈ ls, ∀ l ∈ F, LocAlg.overlap k l = false) → Agree ls sX.regs t.regs := fun hd k hk => by
    rw [← hgu]
    exact LocAlg.agreeAt_symm (LocAlg.frames_unchanged hfr (hd k hk) sX.regs)
  have hBtt : BttNotReset (g sX.regs) := hW.1.1.btt
  have hCER : CycleExecReady { sX with regs := g sX.regs } :=
    IsaWitness.Release.Export.SveV1Closed.step_S3ExecSet.cycleExecReady_frames_value F g hfr sX (by decide +kernel) hBtt hW.1
  refine ⟨?_, ?_, ?_, ?_, fun va => ?_, ?_⟩
  · rw [hgu] at hCER
    exact ⟨IsaWitness.Export.RetWriteKeep.stepReady_same_regs (s := { sX with regs := t.regs }) rfl hCER.1, hCER.2⟩
  · rw [hr]; exact hW.2.1
  · rw [hr]; exact kmc_scratch k b a hW.2.2.1
  · rw [hr]; exact hW.2.2.2.1
  · exact IsaWitness.Export.C2.cfgAtControlLocal sX t va (dis (by decide +kernel))
  · have hmo : Translate.memOf t = Translate.memOf sX := by unfold Translate.memOf; rw [hm]
    obtain ⟨htag, hloc, hflag, hdom⟩ := hW.2.2.2.2.2
    exact ⟨htg.trans htag, fun a ha => hloc a (hm ▸ ha),
      fun va c acc hc d hd => (by rw [hmo]; exact hflag va c acc hc d hd), fun a ha => hm ▸ hdom a ha⟩

theorem see_self (r : Regs) : Register.SEE.set (Register.SEE.get r) r = r := by
  show ({ r with bank_Int := r.bank_Int.set .SEE (r.bank_Int .SEE) } : Regs) = r
  have : r.bank_Int.set .SEE (r.bank_Int .SEE) = r.bank_Int := by
    funext x; by_cases h : x = .SEE <;> simp [RegMap.set, h]
  rw [this]

/-! ### BTI -/

theorem next_zero {q : Regs} (h : Register.BTypeNext.get q = 0#2) : Register.BTypeNext.set 0#2 q = q := by
  cases q; simp only [Register.BTypeNext] at h ⊢; rw [← h]

/-! ### Any run -/

end IsaWitness.Release.Export.Walk.Pac
end
end
