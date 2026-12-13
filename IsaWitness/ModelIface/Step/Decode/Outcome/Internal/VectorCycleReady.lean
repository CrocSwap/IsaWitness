/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.ScalarCycleReady
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.ScalarCycleReady
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.BranchNoME
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleAssembly
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorResult
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorResult.Defs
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
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureGate.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureProgram
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureProgram.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.ReadyBtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.ReadyBtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdLength
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdLength
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdLengthQuery
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdLengthQuery.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdReg
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdReg
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdReg.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdVectorStore
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdVectorStore.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorEnable
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorEnable.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorEnableModel
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorEnableModel.Defs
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
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

/-! Projection facts for live vector-register and FPSR writes. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.SimdAccess IsaWitness.Std.SimdReg IsaWitness.Std.SimdLength
    IsaWitness.Std.VectorEnable

namespace IsaWitness.Std.UserView

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

private theorem vectorReadAgreement (l : Loc)
    (allowed : (∃ d, l = .z d) ∨ l = .field .FPSR) (r before : Regs) :
    Agree branchReads before (l.copy r before) := by
  intro read member
  have disjoint : LocAlg.overlap read l = false := by
    have checked : (∀ d : Fin 32, branchReads.all (fun k => !LocAlg.overlap k (.z d)) = true) ∧
        branchReads.all (fun k => !LocAlg.overlap k (.field .FPSR)) = true := by decide +kernel
    have disjoint : !LocAlg.overlap read l = true := by
      rcases allowed with ⟨d, rfl⟩ | rfl
      · exact List.all_eq_true.mp (checked.1 d) _ member
      · exact List.all_eq_true.mp checked.2 _ member
    cases h : LocAlg.overlap read l <;> simp_all
  rw [LocAlg.copy_comm _ _ disjoint, LocAlg.copy_self]

private theorem cycleExecReady_vectorCopy (s : State) (r : Regs) (l : Loc)
    (allowed : (∃ d, l = .z d) ∨ l = .field .FPSR) (phase : CycleExecReady s) :
    CycleExecReady {s with regs := l.copy r s.regs} := by
  let t := {s with regs := l.copy r s.regs}
  obtain ⟨h, security⟩ := (cycleExecReady_iff s).1 phase
  obtain ⟨word, edscr, hde, tda, status⟩ := h.off.noHalt.edscr
  obtain ⟨u, before, _⟩ := edscr s ⟨rfl, rfl, rfl, rfl⟩
  rw [IsaWitness.Std.Exception.edscr_read_run] at before
  have decoded := (EStateM.Result.ok.inj before).1
  have agree := vectorReadAgreement l allowed r s.regs
  have spe : Debug.Answers (StatisticalProfilingEnabled ()) t false :=
    answers_of_readAgreement
      (actionRequires_run (statisticalProfilingQuery ()) (fun _ hl => hl))
      (CycleReads.QueryAuto.ArmFull.Functions.StatisticalProfilingEnabled _)
      (CycleReads.sp_keep ()) agree h.off.speOff
  have brbe : Debug.Answers (BranchRecordAllowed s.regs.PSTATE.EL) t false :=
    answers_of_readAgreement (branchRecordAllowed_agreement (fun _ hl => hl) _)
      (CycleReads.QueryAuto.ArmFull.Functions.BranchRecordAllowed _)
      (CycleReads.br_keep _) agree h.off.brbeOff
  obtain ⟨u', raw, _⟩ := Debug.edeccr_answers s s ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨v, zero, _⟩ := h.off.noHalt.edeccr s ⟨rfl, rfl, rfl, rfl⟩
  have sameValue := (EStateM.Result.ok.inj (raw.symm.trans zero)).1
  have edscrT : Debug.Answers (EDSCR_read ()) t word := by
    have eq : IsaWitness.Std.Exception.edscrB t.regs = IsaWitness.Std.Exception.edscrB s.regs := by
      rcases allowed with ⟨_, rfl⟩ | rfl <;> rfl
    rw [← decoded, ← eq]
    exact Debug.edscr_answers t
  have edeccrT : Debug.Answers (EDECCR_read ()) t 0#32 := by
    have eq : Register.OSECCR_EL1.get t.regs = Register.OSECCR_EL1.get s.regs := by
      rcases allowed with ⟨_, rfl⟩ | rfl <;> rfl
    rw [← sameValue, ← eq]
    exact Debug.edeccr_answers t
  apply (cycleExecReady_iff t).2
  rcases allowed with ⟨_, rfl⟩ | rfl <;>
    exact ⟨⟨⟨h.off.mdscr, ⟨⟨word, edscrT, hde, tda, status⟩, edeccrT, h.off.noHalt.edecr⟩,
      spe, h.off.speIdle, brbe⟩,
      ⟨h.user.el0, h.user.aarch64, h.user.noAArch32Above, h.user.securityEncoding, h.user.aa64el0,
        h.user.pmuCounters⟩, ⟨h.cycle.emulatorOff, h.cycle.edesrZero⟩, h.btt⟩, security⟩


theorem cycleExecReady_sameRegs {s t : State} (same : t.regs = s.regs) (phase : CycleExecReady s) :
    CycleExecReady t := by
  obtain ⟨step, security⟩ := (cycleExecReady_iff s).1 phase
  exact (cycleExecReady_iff t).2 ⟨CycleReads.stepReady_same_regs same step, same.symm ▸ security⟩

theorem cycleExecReady_updateZ (s : State) (phase : CycleExecReady s) (d : Fin 32) (v : BitVec 2048)
    :
    CycleExecReady {s with regs := updateZ d v s.regs} := by
  have eq : (Loc.z d).copy (updateZ d v s.regs) s.regs = updateZ d v s.regs := by
    simp [Loc.copy, updateZ]
  have stable := cycleExecReady_vectorCopy s (updateZ d v s.regs) (.z d) (Or.inl ⟨d,rfl⟩) phase
  rwa [eq] at stable

theorem cycleExecReady_fpsr (s : State) (phase : CycleExecReady s) (v : BitVec 64) :
    CycleExecReady {s with regs := {s.regs with FPSR := v}} :=
  cycleExecReady_vectorCopy s {s.regs with FPSR := v} (.field .FPSR) (Or.inr rfl) phase

theorem cycleExecReady_writeV {n : Nat} (dst : Fin 32) (value : Regs → BitVec n) (s : State)
    (phase : CycleExecReady s) :
    ∃ t, (writeV dst value).run s = .ok () t ∧ CycleExecReady t := by
  have storeReady (t : State) (valid : CycleExecReady t) (vlen : Regs → Int) :
      ∃ u, (storeWith dst (fun q => value q.regs) vlen).run t = .ok () u ∧ CycleExecReady u := by
    obtain ⟨z, took⟩ := undef_pure .bool trivial (nextLabel 514 t) (bumpState 514 t)
    simp only [storeWith, Prog.run_choose, took]
    exact ⟨_, rfl,
           cycleExecReady_updateZ (bumpState 514 t)
               (cycleExecReady_sameRegs (s := t) (t := bumpState 514 t) rfl valid) _ _⟩
  simp only [writeV, testRegs, Prog.run_test]
  split
  · rw [lengthSetup_run, askEnabled_run]
    exact storeReady _ (cycleExecReady_sameRegs
      ((BtiStep.bumpsState_regs _ _).trans (BtiStep.bumpsState_regs _ _)) phase) _
  · rw [lengthSetup_run, askEnabled_run]
    exact storeReady _ (cycleExecReady_sameRegs
      ((BtiStep.bumpsState_regs _ _).trans (BtiStep.bumpsState_regs _ _)) phase) _


end IsaWitness.Std.UserView
end
