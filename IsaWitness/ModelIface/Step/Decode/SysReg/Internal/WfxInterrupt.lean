/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.ReadyBtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.ReadyBtiStep.Defs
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
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Draw
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section

/-! The actual interrupt-pending query returns without modifying architectural registers. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SimdAccess IsaWitness.Std.Regime

namespace IsaWitness.Std.UserView.Decode

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

theorem interruptPending_runs (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    ∃ value t, InterruptPending () s = .ok value t ∧ t.regs = s.regs := by
  let a := bumpState 735 s
  let b := bumpState 736 a
  obtain ⟨v, hv⟩ := undef_pure .bool trivial (nextLabel 735 s) a
  obtain ⟨w, hw⟩ := undef_pure .bool trivial (nextLabel 736 a) b
  have vRun : undefined_bool_at (nextLabel 735 s) () a = .ok v a := hv
  have wRun : undefined_bool_at (nextLabel 736 a) () b = .ok w b := hw
  have aDef : bumpState 735 s = a := rfl
  have bDef : bumpState 736 a = b := rfl
  let u := BtiStep.bumpsState (el2Sites b.regs) b
  have uRegs : u.regs = s.regs := BtiStep.bumpsState_regs _ _
  have bRegs : b.regs = s.regs := rfl
  have el2 : EL2Enabled () b = .ok (el2At s.regs) u := el2Query_run b cfg.noAArch32Above cfg.aa64el0
  have el0 : (Register.PSTATE.get u.regs).EL = EL0 := uRegs.symm ▸ cfg.el0
  have uTune : (_get_HCR_EL2_Type_TGE (Register.HCR_EL2.get u.regs) == 0#1) =
      !hcrTge s.regs := by
    rw [uRegs]
    rcases BitVec.eq_zero_or_eq_one (_get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs)) with zero
        | one
    <;> change (_ == 0#1) = !(_ == 1#1)
    · rw [zero]; rfl
    · rw [one]; rfl
  change ∃ value t, (InterruptPending () : SailM _) s = .ok value t ∧ t.regs = s.regs
  unfold InterruptPending
  simp only [Bind.bind, EStateM.bind, occLabel_run, aDef, bDef, vRun, wRun, IRQPending,
    __GIC_InterruptPending, FIQPending, IsPhysicalSErrorPending, PreSail.readReg_apply,
    pure, EStateM.pure, el2, el0, beq_self_eq_true, ↓reduceIte, uTune]
  cases enabled : el2At s.regs <;> cases tge : hcrTge s.regs <;>
    simp only [enabled, tge, Bool.false_eq_true, Bool.not_true, Bool.not_false, ↓reduceIte,
      Bool.or_false, Bool.false_or, Bind.bind, EStateM.bind, PreSail.readReg_apply,
      el0, beq_self_eq_true, EStateM.pure, uTune]
  all_goals try exact ⟨_, _, rfl, uRegs⟩
  let sites := if hasEL3 s.regs then [490, 487, 488] else [487, 488]
  have sErr (q : State) (same : q.regs = s.regs) :
      IsVirtualSErrorPending () q =
        .ok (_get_HCR_EL2_Type_VSE (Register.HCR_EL2.get s.regs) == 1#1)
          (BtiStep.bumpsState sites q) := by
    have qEL := elUsingSites EL2 q (same.symm ▸ cfg.noAArch32Above) el2_ne
    rw [same] at qEL
    have qRun := elUsing_run EL2 q el2_ne
    rw [qEL] at qRun
    unfold IsVirtualSErrorPending
    simp only [Bind.bind, EStateM.bind, qRun, Bool.false_eq_true, ↓reduceIte,
               BtiStep.bumpsState_regs,
      PreSail.readReg_apply, pure, EStateM.pure, same, sites]
  have irqDraw (q : State) : ∃ output, VirtualIRQPending () q = .ok output (bumpState 8 q) :=
    ⟨_, rfl⟩
  have fiqDraw (q : State) : ∃ output, VirtualFIQPending () q = .ok output (bumpState 8 q) :=
    ⟨_, rfl⟩
  have regsStable (q : State) : (bumpState 8 q).regs = q.regs := rfl
  obtain ⟨irq, irqRun⟩ := irqDraw u
  obtain ⟨fiq, fiqRun⟩ := fiqDraw u
  obtain ⟨afterFiq, afterFiqRun⟩ := fiqDraw (bumpState 8 u)
  cases imo : (_get_HCR_EL2_Type_IMO (Register.HCR_EL2.get s.regs) == 1#1) <;>
    cases fmo : (_get_HCR_EL2_Type_FMO (Register.HCR_EL2.get s.regs) == 1#1) <;>
    cases amo : (_get_HCR_EL2_Type_AMO (Register.HCR_EL2.get s.regs) == 1#1) <;>
    cases irq <;> cases fiq <;> cases afterFiq <;>
    simp only [enabled, uTune, tge, Bool.not_false, ↓reduceIte, Bind.bind, EStateM.bind,
      PreSail.readReg_apply, regsStable, uRegs, imo, fmo, amo, Bool.false_eq_true, EStateM.pure,
      irqRun, fiqRun, afterFiqRun]
  all_goals
    have e0 := sErr u uRegs
    have e1 := sErr (bumpState 8 u) uRegs
    have e2 := sErr (bumpState 8 (bumpState 8 u)) uRegs
    cases pending : (_get_HCR_EL2_Type_VSE (Register.HCR_EL2.get s.regs) == 1#1) <;>
      try simp only [e0, e1, e2, pending, ↓reduceIte, Bool.false_eq_true, EStateM.bind,
                     EStateM.pure,
        PreSail.readReg_apply, BtiStep.bumpsState_regs, regsStable, uRegs]
  all_goals exact ⟨_, _, rfl, by simp only [BtiStep.bumpsState_regs, regsStable, uRegs]⟩


end IsaWitness.Std.UserView.Decode
end
