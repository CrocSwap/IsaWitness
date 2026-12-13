/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.BranchCycleReady
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.BranchNoME
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Draw
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.GPR
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.SP
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubImm.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubShift.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.AddSubShift.Core.Lemmas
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
public import IsaWitness.ModelIface.Core.Tools.Pilot.BitFieldSummary
public import IsaWitness.ModelIface.Core.Tools.Pilot.DemandedProjection
public import IsaWitness.ModelIface.Core.Tools.Pilot.Driver
public import IsaWitness.ModelIface.Core.Tools.Pilot.Driver.Defs
public import IsaWitness.ModelIface.Core.Tools.Pilot.ExceptLoop
public import IsaWitness.ModelIface.Core.Tools.Pilot.FiniteControl
public import IsaWitness.ModelIface.Core.Tools.Pilot.InvariantLoop
public import IsaWitness.ModelIface.Core.Tools.Pilot.Log
public import IsaWitness.ModelIface.Core.Tools.Pilot.LoopFrame
public import IsaWitness.ModelIface.Core.Tools.Pilot.PureInterface
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepCert
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepRuntime
public import IsaWitness.ModelIface.Core.Tools.Pilot.StructuredFacts
public import IsaWitness.ModelIface.Core.Tools.NoReturn
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrameLeaves
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.BranchNoME
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Forms.Branch IsaWitness.Std.SimdAccess
namespace IsaWitness.Std.UserView.Decode

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000

theorem b_body_ready (x : BitVec 26) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (phase : CycleExecReady s) :
    ∃ t, B.body x s = .ok () t ∧ CycleExecReady t := by
  rw [B.exec_eq x s cfg]
  change ∃ t, (B.program x).run s = .ok () t ∧ CycleExecReady t
  rw [B.program, Prog.run_peek, branchProg_run _ _ _ _ cfg]
  exact branchTo_cycleReady s _ _ _ cfg phase (by intro h; cases h)

theorem cond_body_ready (x : BCond.Fields) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (phase : CycleExecReady s) :
    ∃ t, BCond.body x s = .ok () t ∧ CycleExecReady t := by
  rw [BCond.exec_eq x s cfg]
  change ∃ t, (Cond.program x.cond x.imm19).run s = .ok () t ∧ CycleExecReady t
  let after := bumpState 669 s
  have afterReady := cycleExecReady_sameRegs (s := s) (t := after) rfl phase
  simp only [Cond.program, Prog.run_bump, testRegs, Prog.run_test, Prog.run_peek]
  split
  · rw [branchProg_run _ _ _ after cfg]
    exact branchTo_cycleReady after _ _ _ cfg afterReady (by intro h; cases h)
  · exact notTaken_cycleReady after afterReady

theorem compare_body_ready (zero : Bool) (sf : BitVec 1) (rt : BitVec 5) (imm : BitVec 19)
    (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (phase : CycleExecReady s) :
    ∃ t, (Compare.program zero sf rt imm).run s = .ok () t ∧ CycleExecReady t := by
  simp only [Compare.program, testRegs, Prog.run_test, Prog.run_peek]
  split
  · rw [branchProg_run _ _ _ s cfg]
    exact branchTo_cycleReady s _ _ _ cfg phase (by intro h; cases h)
  · exact notTaken_cycleReady s phase

theorem bitTest_body_ready (value b5 : BitVec 1) (b40 rt : BitVec 5) (imm : BitVec 14) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (phase : CycleExecReady s) :
    ∃ t, (BitTest.program value b5 b40 rt imm).run s = .ok () t ∧ CycleExecReady t := by
  simp only [BitTest.program, testRegs, Prog.run_test, Prog.run_peek]
  split
  · rw [branchProg_run _ _ _ s cfg]
    exact branchTo_cycleReady s _ _ _ cfg phase (by intro h; cases h)
  · exact notTaken_cycleReady s phase

theorem bl_body_ready (imm : BitVec 26) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (phase : CycleExecReady s)
    (gcs : featureAt s.regs .FEAT_GCS = false) :
    ∃ t, BL.body imm s = .ok () t ∧ CycleExecReady t := by
  rw [BL.exec_eq imm s cfg]
  change ∃ t, (BL.program imm).run s = .ok () t ∧ CycleExecReady t
  let after := skipState (gcsPushSites s.regs) s
  have regs : after.regs = s.regs := skipState_regs _ _
  have afterCfg : ReadyBtiStep.ExecutionConfig after.regs := regs.symm ▸ cfg
  have hGate : gcsPushAt after.regs = false := regs.symm ▸ gcsGate_off s.regs gcs
  let linked : State :=
      {after with regs := Register.R30.set (BL.returnAddress after.regs) after.regs}
  have linkedCfg : ReadyBtiStep.ExecutionConfig linked.regs :=
    ⟨afterCfg.el0, afterCfg.aarch64, afterCfg.aa64el0, afterCfg.noAArch32Above,
      afterCfg.implementationParameters⟩
  have linkedReady : CycleExecReady linked :=
    cycleExecReady_writeR30 after (BL.returnAddress after.regs) (cycleExecReady_sameRegs regs phase)
  simp only [BL.program, Prog.run_skip, testRegs, Prog.run_test]
  change ∃ t, (if gcsPushAt after.regs then (BL.pushRecord (BL.linkAndBranch imm)).run after
    else (BL.linkAndBranch imm).run after) = .ok () t ∧ CycleExecReady t
  rw [hGate]
  simp only [Bool.false_eq_true, ↓reduceIte, BL.linkAndBranch, Prog.run_peek, Prog.run_setRegs]
  rw [branchProg_run _ _ _ linked linkedCfg]
  exact branchTo_cycleReady linked _ _ _ linkedCfg linkedReady (by intro h; cases h)

theorem ret_body_ready (x : RET.Fields) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (phase : CycleExecReady s)
    (gcs : featureAt s.regs .FEAT_GCS = false) :
    ∃ t, RET.body x s = .ok () t ∧ CycleExecReady t := by
  rw [RET.exec_eq x s cfg]
  change ∃ t, (Return.program x.Rn).run s = .ok () t ∧ CycleExecReady t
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
  have returnedReady : CycleExecReady returned :=
    cycleExecReady_branchTypeNext before 0#2 (cycleExecReady_sameRegs regs phase)
  change ∃ t, (Return.targetCheck target).run before = .ok () t ∧ CycleExecReady t
  simp only [Return.targetCheck, Prog.run_skip, noSites, skipState, List.foldl_nil,
    testRegs, Prog.run_test, hGate, Bool.false_eq_true, ↓reduceIte, Return.tail, Prog.run_setRegs]
  change ∃ t, (branchProg target .BranchType_RET false).run returned = .ok () t ∧ CycleExecReady t
  rw [branchProg_run _ _ _ returned returnedCfg]
  exact branchTo_cycleReady returned target _ _ returnedCfg returnedReady (by intro h; cases h)

theorem br_body_ready (x : BR.Fields) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (phase : CycleExecReady s) :
    ∃ t, BR.body x s = .ok () t ∧ CycleExecReady t := by
  have modeled : BR.body x s = (Indirect.program x.Rn).run s := BR.exec_eq x s cfg
  rw [modeled]
  let before := bumpState 4004 s
  let bits := Indirect.jumpType x.Rn before.regs
  let address := Indirect.target x.Rn before.regs
  let next : State := {before with regs := Register.BTypeNext.set bits before.regs}
  have cfgNext : ReadyBtiStep.ExecutionConfig next.regs :=
    ⟨cfg.el0, cfg.aarch64, cfg.aa64el0, cfg.noAArch32Above, cfg.implementationParameters⟩
  have readyNext : CycleExecReady next :=
    cycleExecReady_branchTypeNext before bits
        (cycleExecReady_sameRegs (s := s) (t := before) rfl phase)
  have exactRun : (Indirect.program x.Rn).run s =
      (branchProg address .BranchType_INDIR false).run next := rfl
  rw [exactRun, branchProg_run _ _ _ next cfgNext]
  exact branchTo_cycleReady next address .BranchType_INDIR false cfgNext readyNext
      (by intro h; cases h)

theorem blr_body_ready (x : BLR.Fields) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (phase : CycleExecReady s)
    (gcs : featureAt s.regs .FEAT_GCS = false) :
    ∃ t, BLR.body x s = .ok () t ∧ CycleExecReady t := by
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
  have readyLink : CycleExecReady linked :=
    cycleExecReady_writeR30 before lr (cycleExecReady_sameRegs (s := s) (t := before) rfl phase)
  have readyNext : CycleExecReady next := cycleExecReady_branchTypeNext linked 2#2 readyLink
  rw [modeled, exactRun, linkRun, branchProg_run _ _ _ next cfgNext]
  exact branchTo_cycleReady next address .BranchType_INDCALL false cfgNext readyNext
      (by intro h; cases h)

end IsaWitness.Std.UserView.Decode
end
