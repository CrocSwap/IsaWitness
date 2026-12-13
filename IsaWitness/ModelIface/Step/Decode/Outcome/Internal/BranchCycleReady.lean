/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.ScalarCycleReady
public import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.CycleOutcome
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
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
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Draw
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.GPR
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.SP
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubImm.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubShift.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.AddSubShift.Core.Lemmas
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Draws
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Draws
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Internal.Props

import IsaWitness.ModelIface.Step.Cycle.Internal.CycleAssembly
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleExecuteFrames
public import IsaWitness.ModelIface.Arch.Interface.Defs.Debug.Defs.OffStmt
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.OffStmt
public import IsaWitness.Arch.Interface.Exception.Drive
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Drive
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
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Forms.Branch
open IsaWitness.Std.SimdAccess
open IsaWitness.Std.Kit.Core.ObservationFrame
open IsaWitness.Std.Kit.Closure.WKeep

namespace IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1500000

private theorem speBranch_taken_ready (s : State) (target : BitVec 64) (kind : BranchType)
    (conditional : Bool) (phase : CycleExecReady s) :
    ∃ t, SPEBranch target kind conditional true s = .ok () t ∧ CycleExecReady t := by
  obtain ⟨step, security⟩ := (cycleExecReady_iff s).1 phase
  have spec := Debug.Off.speBranch_spec s step.off.speOff target kind conditional true
  let after := stateOf (Debug.Off.speBranch_native s target kind conditional true)
  have actual : SPEBranch target kind conditional true s = .ok () after := spec
  let patch := Register.SPESamplePreviousBranchAddressValid.set false s.regs
  have regs : after.regs = patch := by
    dsimp only [after, Debug.Off.speBranch_native, stateOf]
    split <;> simp_all [patch]
  have destination : (W CycleExecuteFrames.bookkeepingReg patch s).regs = patch := by
    simp [W, CycleExecuteFrames.bookkeepingReg, patch, LocAlg.regmap_set_self]
    have already (key : Bank_Bool) (different : key ≠ .SPESamplePreviousBranchAddressValid) :
        ((s.regs.bank_Bool.set .SPESamplePreviousBranchAddressValid false).set key
         (s.regs.bank_Bool key)) =
          s.regs.bank_Bool.set .SPESamplePreviousBranchAddressValid false := by
      have lookup : (s.regs.bank_Bool.set .SPESamplePreviousBranchAddressValid false) key =
          s.regs.bank_Bool key := by simp [RegMap.set, different]
      rw [← lookup, LocAlg.regmap_set_self]
    rw [already _ (by decide), already _ (by decide), already _ (by decide)]
  have afterSecurity : NonSecureCycle (W CycleExecuteFrames.bookkeepingReg patch s).regs := by
    rw [destination]
    exact security
  have phasePatch : CycleExecReady (W CycleExecuteFrames.bookkeepingReg patch s) :=
    (cycleExecReady_iff _).2
    ⟨CycleExecuteFrames.stepReady_bookkeeping s patch step, afterSecurity⟩
  exact ⟨after, actual, cycleExecReady_sameRegs (regs.trans destination.symm) phasePatch⟩

private theorem branchFinish_ready (s : State) (address : BitVec 64) (phase : CycleExecReady s) :
    CycleExecReady
      { s with regs := Register.__BranchTaken.set true (Register._PC.set address s.regs) } :=
  cycleExecReady_branchTaken _ true (cycleExecReady_branchPC s address phase)

private theorem takenTail_ready (s : State) (target address : BitVec 64) (kind : BranchType)
    (conditional : Bool) (phase : CycleExecReady s) :
    ∃ t, takenTail target address kind conditional s = .ok () t ∧ CycleExecReady t := by
  let finish : SailM Unit := do
    writeReg Register._PC address
    writeReg Register.__BranchTaken true
  have finishOK (t : State) (before : CycleExecReady t) :
      ∃ u, finish t = .ok () u ∧ CycleExecReady u :=
    ⟨_, rfl, branchFinish_ready t address before⟩
  let speTail : SailM Unit := do
    let t ← get
    if featureAt t.regs .FEAT_SPE then SPEBranch target kind conditional true
    finish
  have speReturns (t : State) (before : CycleExecReady t) :
      ∃ u, speTail t = .ok () u ∧ CycleExecReady u := by
    by_cases h : featureAt t.regs .FEAT_SPE = true
    · obtain ⟨sampled, actual, sampledReady⟩ :=
      speBranch_taken_ready t target kind conditional before
      obtain ⟨u, result, endPhase⟩ := finishOK sampled sampledReady
      refine ⟨u, ?_, endPhase⟩
      simpa only [speTail, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
        h, ↓reduceIte, actual] using result
    · simpa only [speTail, bind, EStateM.bind, get, getThe, MonadStateOf.get,
        EStateM.get, h, Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure] using finishOK t before
  change ∃ t, (do
    let u ← get
    if featureAt u.regs .FEAT_BRBE && recordsBranch kind then BRBEBranch kind conditional address
    speTail : SailM Unit) s = .ok () t ∧ CycleExecReady t
  by_cases h : (featureAt s.regs .FEAT_BRBE && recordsBranch kind) = true
  · let recorded := stateOf (Debug.Off.brbe_native s kind conditional address)
    have step := ((cycleExecReady_iff s).1 phase).1
    have actual : BRBEBranch kind conditional address s = .ok () recorded :=
      Debug.Off.brbe_spec s step.off.brbeOff kind conditional address
    have regs : recorded.regs = Register.__last_branch_valid.set false s.regs := rfl
    have recordedPhase : CycleExecReady recorded :=
      cycleExecReady_sameRegs regs (cycleExecReady_lastBranchValid s false phase)
    obtain ⟨u, result, endPhase⟩ := speReturns recorded recordedPhase
    refine ⟨u, ?_, endPhase⟩
    simpa only [bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
      h, ↓reduceIte, actual] using result
  · simpa only [bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
      h, Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure] using speReturns s phase

/-- The EL0 branch runs through address normalization and the quiet profiling hooks.
Its actual normal result retains execution readiness, including non-reset branch state. -/
theorem branchTo_cycleReady (s : State) (target : BitVec 64) (kind : BranchType)
    (conditional : Bool) (cfg : ReadyBtiStep.ExecutionConfig s.regs) (phase : CycleExecReady s)
    (nonReset : kind ≠ .BranchType_RESET) :
    ∃ t, BranchTo target kind conditional s = .ok () t ∧ CycleExecReady t := by
  rw [branchTo_run target kind conditional s cfg]
  let hinted : State := {s with regs := Register.Branchtypetaken.set kind s.regs}
  let addressed := Regime.branchAddr0 target hinted
  have hintPhase : CycleExecReady hinted := cycleExecReady_branchRegister s kind phase nonReset
  have addressPhase := cycleExecReady_sameRegs (Regime.branchAddr0_regs target hinted) hintPhase
  change ∃ t, takenTail target addressed.1 kind conditional addressed.2 = .ok () t ∧ CycleExecReady
      t
  exact takenTail_ready _ _ _ _ _ addressPhase

/-- The non-taken branch hook retains readiness, including when the SPE code draws an address. -/
theorem notTaken_cycleReady (s : State) (phase : CycleExecReady s) :
    ∃ t, Cond.notTaken.run s = .ok () t ∧ CycleExecReady t := by
  by_cases spe : featureAt s.regs .FEAT_SPE = true
  · let after := bumpState 6 s
    obtain ⟨target, draw⟩ := Translate.Proof.Quiet.bv (nextLabel 6 s) 64 after
    have afterPhase := cycleExecReady_sameRegs (s := s) (t := after) rfl phase
    have off := ((cycleExecReady_iff after).1 afterPhase).1.off
    have sampled := Debug.Off.speBranch_spec after off.speOff target .BranchType_DIR true false
    let t := stateOf (Debug.Off.speBranch_native after target .BranchType_DIR true false)
    have regs : t.regs = s.regs := rfl
    refine ⟨t, ?_, cycleExecReady_sameRegs regs phase⟩
    simp only [Cond.notTaken, testRegs, Prog.run_test, spe, ↓reduceIte, Prog.run_choose,
      Undef.run, Prog.run_call, Call.run, ProfOp.run, Prog.run_done]
    dsimp only [after] at draw sampled
    simp only [draw, sampled]
    rfl
  · refine ⟨s, ?_, phase⟩
    simp only [Cond.notTaken, testRegs, Prog.run_test, spe, Bool.false_eq_true, ↓reduceIte,
      Prog.run_done]

end IsaWitness.Std.UserView
end
