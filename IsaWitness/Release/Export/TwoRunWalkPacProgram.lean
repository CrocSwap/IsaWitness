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
public import IsaWitness.Release.Export.TwoRunWalkPacCycle

/-! The decoder programs of PACIASP and AUTIASP. -/
open IsaWitness.Release.Export.Walk (Ready)
open IsaWitness.Release.Export.CycleKeepsUser (agree_comp)
open IsaWitness.Release.Export.SvebM1b (reachFetchHyp reach_regs)
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-! ## PACIASP, AUTIASP, and the empty function between them -/
@[expose] public noncomputable section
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

set_option quotPrecheck false
local notation "Prepare" => IsaWitness.Forms.Impl.Forms.System.PacAddHint.prepareSP
local notation "SignProg" => IsaWitness.Forms.Impl.Forms.System.PacAddHint.executeProg IsaWitness.Forms.Impl.Forms.IntegerPac.Pacia.operation IsaWitness.Forms.Impl.Forms.System.PacHint.Mode.sp
local notation "CheckProg" => IsaWitness.Forms.Impl.Forms.System.PacHint.program true IsaWitness.Forms.Impl.Forms.System.PacHint.Mode.sp
local notation "Pad" => IsaWitness.Forms.Impl.EodCases.eodW
local notation "Lead" => IsaWitness.Forms.Impl.BtiStep.decodePrefix

theorem link_read (r : Regs) : IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 30#5 r = r.gpr[30] := by
  simp [IsaWitness.Forms.Impl.Forms.AddSubShift.rd64]
theorem test_true {c : State → Bool} {P Q : Prog} {z : State} (h : c z = true) : (Prog.test c P Q).run z = P.run z := by
  show (if c z = true then P.run else Q.run) z = _
  rw [ite_eq_left h]
theorem test_false {c : State → Bool} {P Q : Prog} {z : State} (h : c z = false) : (Prog.test c P Q).run z = Q.run z := by
  show (if c z = true then P.run else Q.run) z = _
  rw [ite_eq_right (by rw [h]; decide)]
theorem pad_run {b : Bool} {P : Prog} {z : State} (h : b = true → btiFault z = false) : (Pad b P).run z = P.run z := by
  cases b
  · rfl
  · exact test_false (h rfl)

theorem sign_run {z : State} (on : featureAt z.regs .FEAT_PAuth = true) {v : BitVec 64}
    (h : IsaWitness.ModelIface.Step.Pac.Ends z (PacOp.add .ia z.regs.gpr[30] z.regs.SP_EL0).run z v) :
    ∃ u a, (SignProg).run z = .ok () u ∧ u.mem = z.mem ∧
      u.regs = IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 30#5 v (Register.RC.set a z.regs) := by
  obtain ⟨u, a, r, m, e⟩ := link_run h
  refine ⟨u, a, ?_, m, e⟩
  rw [← r, ← link_read]
  refine (show (SignProg).run z = (Prog.test (fun s => featureAt s.regs .FEAT_PAuth)
    (IsaWitness.Forms.Impl.Forms.IntegerPac.RegisterPac.output 30#5 30#5 0#5 true IsaWitness.Forms.Impl.Forms.IntegerPac.Pacia.operation) .done).run z from rfl).trans ?_
  rw [test_true (c := fun s => featureAt s.regs .FEAT_PAuth) on]
  simp only [IsaWitness.Forms.Impl.Forms.IntegerPac.RegisterPac.output, IsaWitness.Forms.Impl.Forms.System.PacHint.enabled, Prog.run, ↓reduceIte,
    Bind.bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get]
  rfl
theorem check_run {z : State} (on : featureAt z.regs .FEAT_PAuth = true) {v : BitVec 64}
    (h : IsaWitness.ModelIface.Step.Pac.Ends z (PacOp.auth .ia z.regs.gpr[30] z.regs.SP_EL0 false).run z v) :
    ∃ u a, (CheckProg).run z = .ok () u ∧ u.mem = z.mem ∧
      u.regs = IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 30#5 v (Register.RC.set a z.regs) := by
  obtain ⟨u, a, r, m, e⟩ := link_run h
  refine ⟨u, a, ?_, m, e⟩
  rw [← r, ← link_read]
  refine (show (CheckProg).run z = (Prog.test (fun s => featureAt s.regs .FEAT_PAuth)
    (IsaWitness.Forms.Impl.Forms.System.PacHint.enabled true IsaWitness.Forms.Impl.Forms.System.PacHint.Mode.sp) .done).run z from rfl).trans ?_
  rw [test_true (c := fun s => featureAt s.regs .FEAT_PAuth) on]
  simp only [IsaWitness.Forms.Impl.Forms.IntegerPac.RegisterPac.output, IsaWitness.Forms.Impl.Forms.System.PacHint.enabled, Prog.run, ↓reduceIte,
    Bind.bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get]
  rfl

theorem skip_run (ks : List Nat) (z : State) : skipSites ks z = .ok () (skipState ks z) := by
  induction ks generalizing z with
  | nil => rfl
  | cons k ks ih => exact ih (bumpState k z)

/-- The rules for indirect jumps raise nothing where `BranchOk` holds. -/
theorem no_bti {s : State} {pc : BitVec 64} {w : BitVec 32} (r : Ready s pc w) (bt : BranchOk s)
    {sF sX : State} {drawn : __InstrEnc × BitVec 32} (hre : ReachExec (seeReset s) sF sX drawn w) (k : Int) (b : Bool) {y : State}
    (hy : y.regs = Register.BTypeCompatible.set b (Register.SEE.set k sX.regs)) : btiFault y = false := by
  haveI := IsaWitness.Export.S3Fetch.facts
  obtain ⟨_, _, _, B⟩ := r.start
  have hS4 := IsaWitness.Export.S4.s4_fetchInstr
  unfold btiFault
  have flags : y.regs.PSTATE = (seeReset s).regs.PSTATE := by
    rw [hy]; show sX.regs.PSTATE = _; exact (reach_regs hS4 B.H hre).2.2
  by_cases nz : (seeReset s).regs.PSTATE.BTYPE = 0#2
  · rw [flags, nz]; simp
  · have page := IsaWitness.Release.Export.PrefixGuarded.prefixGuarded hS4 (reachFetchHyp B.H) hre
    have open_ : Register.InGuardedPage.get y.regs = false := by
      rw [hy]; show Register.InGuardedPage.get sX.regs = false
      refine page.trans ?_
      have h' : el0FetchGuarded? (seeReset s) (seeReset s).regs._PC = some false :=
        (IsaWitness.Release.Export.Walk.BranchOk.reset bt).elim (fun z => absurd z nz) id
      simp [IsaWitness.Std.UserView.fetchGuarded, h']
    rw [open_]; simp

theorem btc_self (r : Regs) : Register.BTypeCompatible.set (Register.BTypeCompatible.get r) r = r := by cases r; rfl

end IsaWitness.Release.Export.Walk.Pac
end
