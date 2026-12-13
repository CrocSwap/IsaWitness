/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.BtiNoSError
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.BranchTargetNoME
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.Outcome
import IsaWitness.ModelIface.Step.Agreement.Internal.ConcreteBranchAgreement
import IsaWitness.ModelIface.Step.Agreement.Internal.CycleReads
import IsaWitness.ModelIface.Step.ProjStep
public import IsaWitness.ModelIface.Arch.Interface.Defs.Debug.Defs.OffStmt
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.OffStmt
public import IsaWitness.Arch.Interface.Exception.Drive
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Drive
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Tools.Pilot.BitFieldSummary
public import IsaWitness.ModelIface.Core.Tools.Pilot.DemandedProjection
public import IsaWitness.ModelIface.Core.Tools.Pilot.Driver
public import IsaWitness.ModelIface.Core.Tools.Pilot.Driver.Defs
public import IsaWitness.ModelIface.Core.Tools.Pilot.ExceptLoop
public import IsaWitness.ModelIface.Core.Tools.Pilot.FiniteControl
public import IsaWitness.ModelIface.Core.Tools.Pilot.InvariantLoop
public import IsaWitness.ModelIface.Core.Tools.Pilot.Log
public import IsaWitness.ModelIface.Core.Tools.Pilot.LoopFrame
public import IsaWitness.ModelIface.Core.Tools.Pilot.ModelInterfaceGenerator
public import IsaWitness.ModelIface.Core.Tools.Pilot.PureInterface
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepCert
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepRuntime
public import IsaWitness.ModelIface.Core.Tools.Pilot.StructuredFacts
public import IsaWitness.ModelIface.Core.Tools.FootprintFrame
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Closure.CS
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Closure.CSKeep
public import IsaWitness.ModelIface.Core.Interface.S1
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Tactic
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.UserView.LocAlg.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Comm
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Copy
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Comm.Field
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Draw
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.Base.Interface.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.ReadyBtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.ReadyBtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.GPR
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.SP
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubImm.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Branch.GcsPlan.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Branch.GcsPlan.Hcrx
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.ObservationFrame.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.ObservationFrame
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.ObservationFrame.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.RmwFrame
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.SourceLoopFrames.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SourceLoopFrames
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SourceLoopFrames.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.SuccessFrame.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SuccessFrame
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SuccessFrame.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.GcsPush
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.GcsPush
public import IsaWitness.ModelIface.Core.Tools.NoReturn
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrameLeaves
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubShift.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.AddSubShift.Core.Lemmas
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Draws
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Draws
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Internal.Props





public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.UserView
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.WKeep
open IsaWitness.Std.Forms.Branch
open IsaWitness.Std.SimdAccess

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private def branchWrites : Footprint :=
  [.bInt .SEE, .field .Branchtypetaken, .bBool .__last_branch_valid, .gpr 30, .field .BTypeNext]

private def branchWrite : RegisterRef Regs Regs where
  get := id
  set := Footprint.restore branchWrites

private theorem branchWrite_agree (s r : Regs) :
    Agree UserView.branchReads s (branchWrite.set r s) := by
  have disjoint : UserView.branchReads.all
      (fun readLoc => branchWrites.all (fun writeLoc => !LocAlg.overlap readLoc writeLoc)) = true :=
        by
    decide +kernel
  intro l member
  have separate : ∀ w ∈ branchWrites, LocAlg.overlap l w = false := by
    intro w h
    have checked := List.all_eq_true.mp (List.all_eq_true.mp disjoint l member) w h
    cases known : LocAlg.overlap l w <;> simp_all
  change l.copy s (Footprint.restore branchWrites r s) = Footprint.restore branchWrites r s
  rw [LocAlg.copy_restore_comm separate, LocAlg.copy_self]

theorem answers_of_readAgreement {α : Type} {p : SailM α} {s t : State} {a : α}
    (action : ActionAgreement UserView.branchReads SameNonRegs p)
    (query : CycleReads.RegisterQuery p)
    (frame : Kit.Core.ObservationFrame.Preserves IsaWitness.Std.Exception.rmte p)
    (agree : Agree UserView.branchReads s.regs t.regs) (answer : Debug.Answers p s a) :
    Debug.Answers p t a := by
  intro u same
  let origin : State := {u with regs := s.regs}
  have originAnswer : Debug.Answers p origin a :=
    CycleReads.answers_same_regs (s := s) (t := origin) query frame rfl answer
  obtain ⟨v, actual, _⟩ := originAnswer origin ⟨rfl, rfl, rfl, rfl⟩
  have related : Agree UserView.branchReads origin.regs u.regs := by
    rw [same.1]
    exact agree
  have outcome := action origin u related rfl
  rw [actual] at outcome
  cases h : p u with
  | error e failed =>
      rw [h] at outcome
      exact False.elim outcome
  | ok value finish =>
      rw [h] at outcome
      have observed := Kit.Core.ObservationFrame.success_projection
        IsaWitness.Std.Exception.rmte p frame u finish value h
      have kept : IsaWitness.Std.Exception.Drive.Same u finish := by
        simpa only [IsaWitness.Std.Exception.Drive.Same, IsaWitness.Std.Exception.rmte,
                    Prod.mk.injEq] using observed
      exact ⟨finish, outcome.1 ▸ h, kept⟩

private structure BranchProfileReady (s : State) : Prop where
  spe : Debug.Answers (StatisticalProfilingEnabled ()) s false
  brbe : Debug.Answers (BranchRecordAllowed s.regs.PSTATE.EL) s false

private theorem BranchProfileReady.write (s : State) (r : Regs) (h : BranchProfileReady s) :
    BranchProfileReady (W branchWrite r s) := by
  have agree := branchWrite_agree s.regs r
  refine ⟨answers_of_readAgreement
    (actionRequires_run (statisticalProfilingQuery ()) (fun _ hl => hl))
    (CycleReads.QueryAuto.ArmFull.Functions.StatisticalProfilingEnabled _)
    (CycleReads.sp_keep ()) agree h.spe, ?_⟩
  change Debug.Answers (BranchRecordAllowed s.regs.PSTATE.EL) (W branchWrite r s) false
  exact answers_of_readAgreement (branchRecordAllowed_agreement (fun _ hl => hl) _)
    (CycleReads.QueryAuto.ArmFull.Functions.BranchRecordAllowed _)
    (CycleReads.br_keep _) agree h.brbe

private theorem BranchProfileReady.sameRegs {s t : State} (regs : t.regs = s.regs)
    (ready : BranchProfileReady s) : BranchProfileReady t := by
  refine ⟨CycleReads.answers_same_regs
    (CycleReads.QueryAuto.ArmFull.Functions.StatisticalProfilingEnabled _)
    (CycleReads.sp_keep ()) regs ready.spe, ?_⟩
  rw [regs]
  exact CycleReads.answers_same_regs (CycleReads.QueryAuto.ArmFull.Functions.BranchRecordAllowed _)
    (CycleReads.br_keep _) regs ready.brbe

private theorem BranchProfileReady.of_off {s : State} (off : Debug.Off s) :
    BranchProfileReady s :=
  ⟨off.speOff, off.brbeOff⟩

private theorem takenTail_returns (s : State) (target address : BitVec 64)
    (kind : BranchType) (conditional : Bool) (ready : BranchProfileReady s) :
    ∃ t, takenTail target address kind conditional s = .ok () t := by
  let finish : SailM Unit := do
    writeReg Register._PC address
    writeReg Register.__BranchTaken true
  have finishReturns (t : State) : ∃ u, finish t = .ok () u := ⟨_, rfl⟩
  let speTail : SailM Unit := do
    let t ← get
    if featureAt t.regs .FEAT_SPE then SPEBranch target kind conditional true
    finish
  have speReturns (t : State) (spe : Debug.Answers (StatisticalProfilingEnabled ()) t false) :
      ∃ u, speTail t = .ok () u := by
    by_cases h : featureAt t.regs .FEAT_SPE = true
    · simp only [speTail, bind, EStateM.bind, get, getThe, MonadStateOf.get,
        EStateM.get, h, ↓reduceIte, Debug.Off.speBranch_spec t spe, finish]
      exact ⟨_, rfl⟩
    · simpa only [speTail, bind, EStateM.bind, get, getThe, MonadStateOf.get,
        EStateM.get, h, Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure] using finishReturns t
  change ∃ t, (do
    let u ← get
    if featureAt u.regs .FEAT_BRBE && recordsBranch kind then BRBEBranch kind conditional address
    speTail : SailM Unit) s = .ok () t
  by_cases h : (featureAt s.regs .FEAT_BRBE && recordsBranch kind) = true
  · let r := Register.__last_branch_valid.set false s.regs
    let after := Kit.Pilot.Contract.resultState (BRBEBranch kind conditional address s)
    have actual := Debug.Off.brbe_spec s ready.brbe kind conditional address
    have regs : after.regs = (W branchWrite r s).regs := by
      simp only [after, actual, Kit.Pilot.Contract.resultState]
      simp [r, W, branchWrite, branchWrites, Footprint.restore, Loc.copy,
            Register.__last_branch_valid,
        Regs.ref_Bool, LocAlg.regmap_set_self]
    obtain ⟨u, result⟩ := speReturns after ((ready.write s r).sameRegs regs).spe
    refine ⟨u, ?_⟩
    simp only [bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, h, ↓reduceIte,
      actual]
    simpa only [after, actual, Kit.Pilot.Contract.resultState] using result
  · simpa only [bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, h,
      Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure] using speReturns s ready.spe

private theorem branchTo_returns (s : State) (target : BitVec 64) (kind : BranchType)
    (conditional : Bool) (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (ready : BranchProfileReady s) :
    ∃ t, BranchTo target kind conditional s = .ok () t := by
  rw [branchTo_run target kind conditional s cfg]
  let hint : State := {s with regs := Register.Branchtypetaken.set kind s.regs}
  let addressed := Regime.branchAddr0 target hint
  have hinted : BranchProfileReady hint := by
    apply (ready.write s hint.regs).sameRegs
    simp [hint, W, branchWrite, branchWrites, Footprint.restore, Loc.copy,
          Register.Branchtypetaken, LocAlg.regmap_set_self]
  change ∃ t, takenTail target addressed.1 kind conditional addressed.2 = .ok () t
  exact takenTail_returns _ _ _ _ _ (hinted.sameRegs (Regime.branchAddr0_regs _ _))

private theorem b_returns (imm : BitVec 26) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (ready : BranchProfileReady s) :
    ∃ t, B.body imm s = .ok () t := by
  rw [B.exec_eq imm s cfg]
  change ∃ t, (B.program imm).run s = .ok () t
  rw [B.program, Prog.run_peek, branchProg_run _ _ _ _ cfg]
  exact branchTo_returns s _ _ _ cfg ready

private theorem BranchProfileReady.decodePrefix {f : Form} (sites : List Nat)
    (s : State) (profile : BranchProfileReady s) :
    BranchProfileReady
        (BtiStep.bumpsState sites {s with regs := Register.SEE.set f.seeIndex s.regs}) := by
  let after : State := {s with regs := Register.SEE.set f.seeIndex s.regs}
  have prepared : BranchProfileReady after :=
    (profile.write s after.regs).sameRegs (by
      simp [after, W, branchWrite, branchWrites, Footprint.restore, Loc.copy, Register.SEE,
            Regs.ref_Int, LocAlg.regmap_set_self])
  exact prepared.sameRegs (BtiStep.bumpsState_regs _ _)

private theorem notTaken_returns (s : State) (ready : BranchProfileReady s) :
    ∃ t, Cond.notTaken.run s = .ok () t := by
  by_cases spe : featureAt s.regs .FEAT_SPE = true
  · let after := bumpState 6 s
    obtain ⟨target, draw⟩ := Translate.Proof.Quiet.bv (nextLabel 6 s) 64 after
    have profile : BranchProfileReady after := ready.sameRegs (s := s) (t := after) (by rfl)
    have sampled := Debug.Off.speBranch_spec after profile.spe target .BranchType_DIR true false
    simp only [Cond.notTaken, testRegs, Prog.run_test, spe, ↓reduceIte, Prog.run_choose,
      Undef.run, Prog.run_call, Call.run, ProfOp.run, Prog.run_done]
    dsimp only [after] at draw sampled
    simp only [draw, sampled]
    exact ⟨_, rfl⟩
  · simp only [Cond.notTaken, testRegs, Prog.run_test, spe, Bool.false_eq_true, ↓reduceIte,
      Prog.run_done]
    exact ⟨_, rfl⟩

private theorem bcond_returns (x : BCond.Fields) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (ready : BranchProfileReady s) :
    ∃ t, BCond.body x s = .ok () t := by
  rw [BCond.exec_eq x s cfg]
  change ∃ t, (Cond.program x.cond x.imm19).run s = .ok () t
  let after := bumpState 669 s
  have profile : BranchProfileReady after := ready.sameRegs (s := s) (t := after) (by rfl)
  simp only [Cond.program, Prog.run_bump, testRegs, Prog.run_test, Prog.run_peek]
  split
  · rw [branchProg_run _ _ _ after cfg]
    exact branchTo_returns after _ _ _ cfg profile
  · exact notTaken_returns after profile

private theorem cbz_returns (x : CBZ.Fields) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (ready : BranchProfileReady s) :
    ∃ t, CBZ.body x s = .ok () t := by
  rw [CBZ.exec_eq x s cfg]
  change ∃ t, (Compare.program true x.sf x.Rt x.imm19).run s = .ok () t
  simp only [Compare.program, testRegs, Prog.run_test, Prog.run_peek]
  split
  · rw [branchProg_run _ _ _ s cfg]
    exact branchTo_returns s _ _ _ cfg ready
  · exact notTaken_returns s ready

theorem gcsGate_off (r : Regs) (gcs : featureAt r .FEAT_GCS = false) :
    gcsPushAt r = false := by
  simp [gcsPushAt, gcsSelected, gcs]

private theorem bl_returns (imm : BitVec 26) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (ready : BranchProfileReady s)
    (gcs : featureAt s.regs .FEAT_GCS = false) :
    ∃ t, BL.body imm s = .ok () t := by
  rw [BL.exec_eq imm s cfg]
  change ∃ t, (BL.program imm).run s = .ok () t
  let after := skipState (gcsPushSites s.regs) s
  have regs : after.regs = s.regs := skipState_regs _ _
  have afterCfg : ReadyBtiStep.ExecutionConfig after.regs := regs.symm ▸ cfg
  have hGate : gcsPushAt after.regs = false := regs.symm ▸ gcsGate_off s.regs gcs
  let linked : State :=
      {after with regs := Register.R30.set (BL.returnAddress after.regs) after.regs}
  have linkedCfg : ReadyBtiStep.ExecutionConfig linked.regs :=
    ⟨afterCfg.el0, afterCfg.aarch64, afterCfg.aa64el0, afterCfg.noAArch32Above,
      afterCfg.implementationParameters⟩
  have linkedReady : BranchProfileReady linked :=
    ((ready.sameRegs regs).write after linked.regs).sameRegs (by
      simp [linked, W, branchWrite, branchWrites, Footprint.restore, Loc.copy, Register.R30,
        Regs.ref_gpr, LocAlg.regmap_set_self, Fin.getElem_fin,
        show (30 : Fin 31).val = 30 from rfl])
  simp only [BL.program, Prog.run_skip, testRegs, Prog.run_test]
  change ∃ t, (if gcsPushAt after.regs then (BL.pushRecord (BL.linkAndBranch imm)).run after
    else (BL.linkAndBranch imm).run after) = .ok () t
  rw [hGate]
  simp only [Bool.false_eq_true, ↓reduceIte, BL.linkAndBranch, Prog.run_peek, Prog.run_setRegs]
  rw [branchProg_run _ _ _ linked linkedCfg]
  exact branchTo_returns linked _ _ _ linkedCfg linkedReady

private theorem ret_returns (x : RET.Fields) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (ready : BranchProfileReady s)
    (gcs : featureAt s.regs .FEAT_GCS = false) :
    ∃ t, RET.body x s = .ok () t := by
  rw [RET.exec_eq x s cfg]
  change ∃ t, (Return.program x.Rn).run s = .ok () t
  let before := bumpState 4004 s
  let target := Compare.gprValue x.Rn.toNat before.regs
  have regs : before.regs = s.regs := rfl
  have beforeCfg : ReadyBtiStep.ExecutionConfig before.regs := regs.symm ▸ cfg
  have noSites : gcsPushSites before.regs = [] := by
    rw [regs]
    simp [gcsPushSites, gcsSelected, gcs]
  have hGate : gcsPushAt before.regs = false := regs.symm ▸ gcsGate_off s.regs gcs
  let returned : State := {before with regs := Register.BTypeNext.set 0#2 before.regs}
  have returnedCfg : ReadyBtiStep.ExecutionConfig returned.regs :=
    ⟨beforeCfg.el0, beforeCfg.aarch64, beforeCfg.aa64el0, beforeCfg.noAArch32Above,
      beforeCfg.implementationParameters⟩
  have returnedReady : BranchProfileReady returned :=
    ((ready.sameRegs regs).write before returned.regs).sameRegs (by
      simp [returned, W, branchWrite, branchWrites, Footprint.restore, Loc.copy,
            Register.BTypeNext, LocAlg.regmap_set_self])
  change ∃ t, (Return.targetCheck target).run before = .ok () t
  simp only [Return.targetCheck, Prog.run_skip, noSites, skipState, List.foldl_nil,
    testRegs, Prog.run_test, hGate, Bool.false_eq_true, ↓reduceIte, Return.tail, Prog.run_setRegs]
  change ∃ t, (branchProg target .BranchType_RET false).run returned = .ok () t
  rw [branchProg_run _ _ _ returned returnedCfg]
  exact branchTo_returns returned target _ _ returnedCfg returnedReady


/-- Use the actual routed P1 entry at a selected BTI edge. -/
theorem takenBtiEdge_of_entryNoME (s : State) (user : Debug.UserCtx s)
    (nonReset : BttNotReset s.regs)
    (entry : featureAt s.regs .FEAT_BTI = true → btiFault s = true →
      ∀ before, IsaWitness.Std.Exception.Drive.Same s before → ∀ record : ExceptionRecord,
        record.exceptype = .Exception_BranchTarget →
        NoME (AArch64_TakeException (IsaWitness.Std.Exception.undefTarget (Regime.el2Enabled s).1
          ((Register.HCR_EL2.get s.regs).getLsbD 27)) record s.regs._PC 0) before) :
    TakenBtiEdge s := by
  apply (takenBtiEdge_iff s).2
  intro enabled fault
  obtain ⟨after, outcome⟩ := branchTargetException_taken_of_entryNoME
    (pcBits s) s user nonReset (entry enabled fault)
  exact ⟨.Error_ExceptionTaken (), after, outcome, rfl⟩

private theorem noME_of_branch_route {F real : Type} [SailReal real] {f : Form}
    {encode : F → BitVec 32} {body : F → SailM Unit} {sites : List Nat}
    (dispatch : RangedBtiStep.DecodeEq encode body f sites) (x : F) (s : State)
    (ready : UserReady f s) (off : Debug.Off s)
    (ordinary : ∃ t, body x (BtiStep.bumpsState sites {s with regs := Register.SEE.set f.seeIndex s.regs}) = .ok () t)
    (taken : TakenBtiEdge (BtiStep.bumpsState sites {s with regs := Register.SEE.set f.seeIndex s.regs})) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  obtain ⟨t, success⟩ := ordinary
  exact noME_a64_bti_at x s ready off (dispatch real x _ s ready)
    ⟨noME_of_ok success, by rw [success]; trivial⟩ ((takenBtiEdge_iff _).1 taken)

theorem b_noME {real : Type} [SailReal real] (imm : BitVec 26) (s : State)
    (ready : UserReady B.form s) (off : Debug.Off s)
    (taken : TakenBtiEdge (BtiStep.bumpsState [] {s with regs := Register.SEE.set B.form.seeIndex s.regs})) :
    NoME (__DecodeExecute (real := real) .__A64 (B.encode imm)) s := by
  apply noME_of_branch_route B.decode_eq imm s ready off ?_ taken
  exact b_returns imm _ (ReadyBtiStep.preparedConfig ready _ _)
    ((BranchProfileReady.of_off off).decodePrefix (f := B.form) [] s)

theorem bl_noME {real : Type} [SailReal real] (imm : BitVec 26) (s : State)
    (ready : UserReady BL.form s) (off : Debug.Off s)
    (gcs : featureAt s.regs .FEAT_GCS = false)
    (taken : TakenBtiEdge (BtiStep.bumpsState [] {s with regs := Register.SEE.set BL.form.seeIndex s.regs})) :
    NoME (__DecodeExecute (real := real) .__A64 (BL.encode imm)) s := by
  apply noME_of_branch_route BL.decode_eq imm s ready off ?_ taken
  exact bl_returns imm _ (ReadyBtiStep.preparedConfig ready _ _)
    ((BranchProfileReady.of_off off).decodePrefix (f := BL.form) [] s) gcs

theorem bcond_noME {real : Type} [SailReal real] (x : BCond.Fields) (s : State)
    (ready : UserReady BCond.form s) (off : Debug.Off s)
    (taken : TakenBtiEdge (BtiStep.bumpsState [] {s with regs := Register.SEE.set BCond.form.seeIndex s.regs})) :
    NoME (__DecodeExecute (real := real) .__A64 (BCond.encode x)) s := by
  apply noME_of_branch_route BCond.decode_eq x s ready off ?_ taken
  exact bcond_returns x _ (ReadyBtiStep.preparedConfig ready _ _)
    ((BranchProfileReady.of_off off).decodePrefix (f := BCond.form) [] s)

theorem cbz_noME {real : Type} [SailReal real] (x : CBZ.Fields) (s : State)
    (ready : UserReady CBZ.form s) (off : Debug.Off s)
    (taken : TakenBtiEdge (BtiStep.bumpsState [] {s with regs := Register.SEE.set CBZ.form.seeIndex s.regs})) :
    NoME (__DecodeExecute (real := real) .__A64 (CBZ.encode x)) s := by
  apply noME_of_branch_route CBZ.decode_eq x s ready off ?_ taken
  exact cbz_returns x _ (ReadyBtiStep.preparedConfig ready _ _)
    ((BranchProfileReady.of_off off).decodePrefix (f := CBZ.form) [] s)

theorem ret_noME {real : Type} [SailReal real] (x : RET.Fields) (s : State)
    (ready : UserReady RET.form s) (off : Debug.Off s)
    (gcs : featureAt s.regs .FEAT_GCS = false)
    (taken : TakenBtiEdge (BtiStep.bumpsState [4009] {s with regs := Register.SEE.set RET.form.seeIndex s.regs})) :
    NoME (__DecodeExecute (real := real) .__A64 (RET.encode x)) s := by
  apply noME_of_branch_route RET.decode_eq x s ready off ?_ taken
  exact ret_returns x _ (ReadyBtiStep.preparedConfig ready _ _)
    ((BranchProfileReady.of_off off).decodePrefix (f := RET.form) [4009] s) gcs

private theorem cbnz_returns (x : CBNZ.Fields) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (ready : BranchProfileReady s) :
    ∃ t, CBNZ.body x s = .ok () t := by
  rw [CBNZ.exec_eq x s cfg]
  change ∃ t, (Compare.program false x.sf x.Rt x.imm19).run s = .ok () t
  simp only [Compare.program, testRegs, Prog.run_test, Prog.run_peek]
  split
  · rw [branchProg_run _ _ _ s cfg]
    exact branchTo_returns s _ _ _ cfg ready
  · exact notTaken_returns s ready

private theorem bitTest_returns (value b5 : BitVec 1) (b40 rt : BitVec 5) (imm : BitVec 14)
    (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (ready : BranchProfileReady s) :
    ∃ t, (BitTest.program value b5 b40 rt imm).run s = .ok () t := by
  simp only [BitTest.program, testRegs, Prog.run_test, Prog.run_peek]
  split
  · rw [branchProg_run _ _ _ s cfg]
    exact branchTo_returns s _ _ _ cfg ready
  · exact notTaken_returns s ready

private theorem branch_route_outcomes {F real : Type} [SailReal real] {f : Form}
    {encode : F → BitVec 32} {body : F → SailM Unit} {sites : List Nat}
    (dispatch : RangedBtiStep.DecodeEq encode body f sites) (x : F) (s : State)
    (ready : UserReady f s) (off : Debug.Off s)
    (ordinary : ∃ t, body x (BtiStep.bumpsState sites {s with regs := Register.SEE.set f.seeIndex s.regs}) = .ok () t) :
    let after := BtiStep.bumpsState sites {s with regs := Register.SEE.set f.seeIndex s.regs}
    let action := (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit)
    (TakenBtiEdge after → NoME action s) ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  obtain ⟨_, normal⟩ := ordinary
  have decoded := dispatch real x (BitVec.toNat s.regs._PC) s ready
  refine ⟨fun taken => noME_of_branch_route dispatch x s ready off ⟨_, normal⟩ taken, ?_⟩
  intro btt
  exact noSError_a64_bti_at x s ready off btt decoded
      (fun _ => ⟨avoidsSErrorOfOk normal, by rw [normal]; trivial⟩)

theorem cbnz_decodeOutcomes {real : Type} [SailReal real] (x : CBNZ.Fields) (s : State)
    (ready : UserReady CBNZ.form s) (off : Debug.Off s) :
    let after := BtiStep.bumpsState [] {s with regs := Register.SEE.set CBNZ.form.seeIndex s.regs}
    let action := (__DecodeExecute (real := real) .__A64 (CBNZ.encode x) : SailM Unit)
    (TakenBtiEdge after → NoME action s) ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  let after := BtiStep.bumpsState [] {s with regs := Register.SEE.set CBNZ.form.seeIndex s.regs}
  have cfg : ReadyBtiStep.ExecutionConfig after.regs := ReadyBtiStep.preparedConfig ready _ _
  have prof : BranchProfileReady after :=
    (BranchProfileReady.of_off off).decodePrefix (f := CBNZ.form) [] s
  apply branch_route_outcomes CBNZ.decode_eq x s ready off
  change ∃ t, CBNZ.body x after = .ok () t
  exact cbnz_returns x after cfg prof


theorem tbz_decodeOutcomes {real : Type} [SailReal real] (x : TBZ.Fields) (s : State)
    (ready : UserReady TBZ.form s) (off : Debug.Off s) :
    let after := BtiStep.bumpsState [] {s with regs := Register.SEE.set TBZ.form.seeIndex s.regs}
    let action := (__DecodeExecute (real := real) .__A64 (TBZ.encode x) : SailM Unit)
    (TakenBtiEdge after → NoME action s) ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  let after := BtiStep.bumpsState [] {s with regs := Register.SEE.set TBZ.form.seeIndex s.regs}
  have cfg : ReadyBtiStep.ExecutionConfig after.regs := ReadyBtiStep.preparedConfig ready _ _
  have prof : BranchProfileReady after :=
    (BranchProfileReady.of_off off).decodePrefix (f := TBZ.form) [] s
  apply branch_route_outcomes TBZ.decode_eq x s ready off
  change ∃ t, TBZ.body x after = .ok () t
  rw [TBZ.exec_eq x after cfg]
  exact bitTest_returns 0#1 x.b5 x.b40 x.Rt x.imm14 after cfg prof


theorem tbnz_decodeOutcomes {real : Type} [SailReal real] (x : TBNZ.Fields) (s : State)
    (ready : UserReady TBNZ.form s) (off : Debug.Off s) :
    let after := BtiStep.bumpsState [] {s with regs := Register.SEE.set TBNZ.form.seeIndex s.regs}
    let action := (__DecodeExecute (real := real) .__A64 (TBNZ.encode x) : SailM Unit)
    (TakenBtiEdge after → NoME action s) ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  let after := BtiStep.bumpsState [] {s with regs := Register.SEE.set TBNZ.form.seeIndex s.regs}
  have cfg : ReadyBtiStep.ExecutionConfig after.regs := ReadyBtiStep.preparedConfig ready _ _
  have prof : BranchProfileReady after :=
    (BranchProfileReady.of_off off).decodePrefix (f := TBNZ.form) [] s
  apply branch_route_outcomes TBNZ.decode_eq x s ready off
  change ∃ t, TBNZ.body x after = .ok () t
  rw [TBNZ.exec_eq x after cfg]
  exact bitTest_returns 1#1 x.b5 x.b40 x.Rt x.imm14 after cfg prof


private theorem setNext_profile (s : State) (bits : BitVec 2) (ready : BranchProfileReady s) :
    BranchProfileReady {s with regs := Register.BTypeNext.set bits s.regs} := by
  let next : State := {s with regs := Register.BTypeNext.set bits s.regs}
  have regs : next.regs = branchWrite.set next.regs s.regs := by
    simp [next, branchWrite, branchWrites, Footprint.restore, Loc.copy, Register.BTypeNext,
          LocAlg.regmap_set_self]
  exact (ready.write s next.regs).sameRegs regs

private theorem setLink_profile (s : State) (lr : BitVec 64) (ready : BranchProfileReady s) :
    BranchProfileReady {s with regs := Register.R30.set lr s.regs} := by
  let next : State := {s with regs := Register.R30.set lr s.regs}
  have regs : next.regs = branchWrite.set next.regs s.regs := by
    simp [next, branchWrite, branchWrites, Footprint.restore, Loc.copy, Register.R30, Regs.ref_gpr,
      LocAlg.regmap_set_self, Fin.getElem_fin, show (30 : Fin 31).val = 30 from rfl]
  exact (ready.write s next.regs).sameRegs regs

private theorem br_returns (x : BR.Fields) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (ready : BranchProfileReady s) :
    ∃ t, BR.body x s = .ok () t := by
  have modeled : BR.body x s = (Indirect.program x.Rn).run s := BR.exec_eq x s cfg
  rw [modeled]
  let before := bumpState 4004 s
  let bits := Indirect.jumpType x.Rn before.regs
  let address := Indirect.target x.Rn before.regs
  let next : State := {before with regs := Register.BTypeNext.set bits before.regs}
  have cfgNext : ReadyBtiStep.ExecutionConfig next.regs :=
    ⟨cfg.el0, cfg.aarch64, cfg.aa64el0, cfg.noAArch32Above, cfg.implementationParameters⟩
  have readyNext : BranchProfileReady next :=
    setNext_profile before bits (ready.sameRegs (s := s) (t := before) rfl)
  have exactRun : (Indirect.program x.Rn).run s =
      (branchProg address .BranchType_INDIR false).run next := rfl
  rw [exactRun, branchProg_run _ _ _ next cfgNext]
  exact branchTo_returns next address .BranchType_INDIR false cfgNext readyNext

private theorem blr_returns (x : BLR.Fields) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (ready : BranchProfileReady s)
    (gcs : featureAt s.regs .FEAT_GCS = false) :
    ∃ t, BLR.body x s = .ok () t := by
  have modeled : BLR.body x s = (Indirect.callProgram x.Rn).run s := BLR.exec_eq x s cfg
  let before := bumpState 4004 s
  let address := Indirect.target x.Rn before.regs
  have sites : gcsPushSites before.regs = [] := by
    change gcsPushSites s.regs = []
    simp [gcsPushSites, gcsSelected, gcs]
  have gate : gcsPushAt before.regs = false := gcsGate_off _ gcs
  let lr := BL.returnAddress before.regs
  let linked : State := {before with regs := Register.R30.set lr before.regs}
  let next : State := {linked with regs := Register.BTypeNext.set 2#2 linked.regs}
  have exactRun : (Indirect.callProgram x.Rn).run s = (Indirect.linkTarget address).run before := by
    have beginRun := Prog.run_bump 4004 (.peek (Indirect.target x.Rn) Indirect.pushThenLink) s
    refine beginRun.trans
        ((Prog.run_peek (Indirect.target x.Rn) Indirect.pushThenLink before).trans ?_)
    unfold Indirect.pushThenLink
    rw [Prog.run_skip, sites]
    change (testRegs gcsPushAt (BL.pushRecord (Indirect.linkTarget address))
      (Indirect.linkTarget address)).run before = _
    simp only [testRegs, Prog.run_test, gate, Bool.false_eq_true, ↓reduceIte]
  have linkRun : (Indirect.linkTarget address).run before =
      (branchProg address .BranchType_INDCALL false).run next := by
    simp only [Indirect.linkTarget, Prog.run_peek, Prog.run_setRegs, Indirect.setNext]
    rfl
  have cfgNext : ReadyBtiStep.ExecutionConfig next.regs :=
    ⟨cfg.el0, cfg.aarch64, cfg.aa64el0, cfg.noAArch32Above, cfg.implementationParameters⟩
  have readyLink : BranchProfileReady linked :=
    setLink_profile before lr (ready.sameRegs (s := s) (t := before) rfl)
  have readyNext : BranchProfileReady next := setNext_profile linked 2#2 readyLink
  rw [modeled, exactRun, linkRun, branchProg_run _ _ _ next cfgNext]
  exact branchTo_returns next address .BranchType_INDCALL false cfgNext readyNext

theorem br_decodeOutcomes {real : Type} [SailReal real] (x : BR.Fields) (s : State)
    (ready : UserReady BR.form s) (off : Debug.Off s) :
    let after := BtiStep.bumpsState [4007] {s with regs := Register.SEE.set BR.form.seeIndex s.regs}
    let action := (__DecodeExecute (real := real) .__A64 (BR.encode x) : SailM Unit)
    (TakenBtiEdge after → NoME action s) ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  let after := BtiStep.bumpsState [4007] {s with regs := Register.SEE.set BR.form.seeIndex s.regs}
  have cfg : ReadyBtiStep.ExecutionConfig after.regs := ReadyBtiStep.preparedConfig ready _ _
  have prof : BranchProfileReady after :=
    (BranchProfileReady.of_off off).decodePrefix (f := BR.form) [4007] s
  apply branch_route_outcomes BR.decode_eq x s ready off
  change ∃ t, BR.body x after = .ok () t
  exact br_returns x after cfg prof


theorem blr_decodeOutcomes {real : Type} [SailReal real] (x : BLR.Fields) (s : State)
    (ready : UserReady BLR.form s) (off : Debug.Off s) (gcs : featureAt s.regs .FEAT_GCS = false) :
    let after := BtiStep.bumpsState [4005]
        {s with regs := Register.SEE.set BLR.form.seeIndex s.regs}
    let action := (__DecodeExecute (real := real) .__A64 (BLR.encode x) : SailM Unit)
    (TakenBtiEdge after → NoME action s) ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  let after := BtiStep.bumpsState [4005] {s with regs := Register.SEE.set BLR.form.seeIndex s.regs}
  have cfg : ReadyBtiStep.ExecutionConfig after.regs := ReadyBtiStep.preparedConfig ready _ _
  have prof : BranchProfileReady after :=
    (BranchProfileReady.of_off off).decodePrefix (f := BLR.form) [4005] s
  apply branch_route_outcomes BLR.decode_eq x s ready off
  change ∃ t, BLR.body x after = .ok () t
  exact blr_returns x after cfg prof gcs


end IsaWitness.Std.UserView.Decode
end
