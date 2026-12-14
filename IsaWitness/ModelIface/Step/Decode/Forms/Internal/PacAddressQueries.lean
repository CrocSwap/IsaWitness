/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Handoff.Internal.TakeException
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Exception.Drive IsaWitness.Std.Regime

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

theorem effectiveTBI_el0_returns (address : BitVec 64) (s : State)
    (no32 : noAArch32Above s.regs) :
    ∃ value t, EffectiveTBI address true EL0 s = .ok value t ∧ t.regs = s.regs :=
  ⟨_, _, effTbi0_run address true s (Regime.effTbiOk_of s no32), effTbi0_regs address true s⟩

/-- Instruction address authentication neither uses the data tag bit nor
takes an AArch32 assertion from the active EL0 stage-one regime. -/
theorem effectiveMTX_instr_el0 (address : BitVec 64) (s : State)
    (no32 : noAArch32Above s.regs) :
    ∃ t, EffectiveMTX address true EL0 s = .ok 0#1 t ∧ t.regs = s.regs := by
  let drawn := bumpState 741 s
  let stage := s1Regime0 drawn
  let a64 := elUsing stage.1 stage.2
  have drawnRegs : stage.2.regs = s.regs := s1Regime0_regs drawn
  have none : a64.1 = false := elUsing_false _ _ (drawnRegs.symm ▸ no32) (s1Regime0_ne drawn)
  have frame : a64.2.regs = s.regs := (elUsing_regs stage.1 stage.2).trans drawnRegs
  refine ⟨a64.2, ?_, frame⟩
  unfold EffectiveMTX
  simp only [bind, EStateM.bind, occLabel_run, PreSail.undefined_bitvector_at, PreSail.chooseAt,
             get, getThe,
    MonadStateOf.get, EStateM.get, pure, EStateM.pure, IsaWitness.Std.Regime.haveEL_run, haveEL,
        beq_self_eq_true, Bool.true_or,
    ↓reduceIte, ArmFull.assert, PreSail.assert, sail_ite_apply]
  have rule : S1TranslationRegime EL0 drawn = .ok stage.1 stage.2 := s1Regime0_run drawn
  have executionMode : ELUsingAArch32 stage.1 stage.2 = .ok false a64.2 := by
    rw [elUsing_run _ _ (s1Regime0_ne drawn)]
    exact congrArg (fun result => EStateM.Result.ok result a64.2) none
  have mte : HaveMTE4Ext () a64.2 = .ok (featureAt a64.2.regs .FEAT_MTE4) a64.2 := by
    simp only [HaveMTE4Ext, feature_run]
  simp only [show bumpState 741 s = drawn from rfl, ↓reduceIte, rule, executionMode,
    mte, Bool.not_false, Bool.or_true]

end IsaWitness.Std.UserView.Decode
end
