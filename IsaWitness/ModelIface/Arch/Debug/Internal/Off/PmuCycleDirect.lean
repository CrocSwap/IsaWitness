/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Debug.Defs.Off.PmuCycleDirect
import IsaWitness.ModelIface.Arch.Debug.Defs.Off.PmuCycleDirect
public import IsaWitness.ModelIface.Arch.Debug.Internal.Off.PmuCycle

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.StepRuntime

namespace IsaWitness.Std.Debug.Off

set_option autoImplicit false
set_option maxRecDepth 100000

theorem getEventCounters_run (s : State) :
    GetNumEventCounters () s = .ok (s.regs.bank_Int .NUM_PMU_COUNTERS) s := rfl

theorem pmuPendingLow_run (s : State) :
    SetInterruptRequestLevel .InterruptID_PMUIRQ .Signal_Low s = .ok () s := rfl

set_option pilot.evalCompositionalNative false in
drive_interface pending_native, pending_eq, pending_spec : fun (s : State) =>
  SetInterruptRequestLevel .InterruptID_PMUIRQ .Signal_High s

theorem pmuPendingHigh_run (s : State)
    (inactive : (Register.__GIC_Active.get s.regs == some .InterruptID_PMUIRQ) = false) :
    SetInterruptRequestLevel .InterruptID_PMUIRQ .Signal_High s =
      .ok () { s with regs := Register.__GIC_Pending.set (some .InterruptID_PMUIRQ) s.regs } := by
  rw [pending_spec]
  have activeEq : (s.regs.bank_Option_InterruptID .__GIC_Active == some .InterruptID_PMUIRQ) = false
      :=
    inactive
  simp only [activeEq, bne, Bool.not_false, dite_true]



set_option pilot.evalCompositionalNative false in
set_option pilot.evalOpaqueCallees "ArmFull.Functions.CountPMUEvents" in
drive_interface incCycle_native, incCycle_eq, incCycle_spec : fun (s : State) =>
  AArch64_IncrementCycleCounter () s





private theorem pmuStateIte {P : State → Prop} {c : Prop} [Decidable c] {a b : State}
    (ha : P a) (hb : P b) : P (if c then a else b) := by
  split <;> assumption

set_option maxHeartbeats 1000000 in
theorem incrementCycleCounter_run (s : State) (hf : PmuFacts s.regs) (direct : PmuCycleDirect
    s.regs) :
    QRE (fun _ t => memOut t = memOut s ∧ CycleCounterRegs s.regs t.regs)
      (AArch64_IncrementCycleCounter () s) := by
  obtain ⟨enabled, u, done, regs⟩ := cnt31_regs s hf
  have same := cnt_mem 31 s
  rw [done] at same
  change memOut u = memOut s at same
  have countRun : CountPMUEvents CYCLE_COUNTER_ID s = .ok enabled u := done
  have noDivide : PmuCycleDirect u.regs := regs ▸ direct
  rw [incCycle_spec s, countRun]
  unfold resume
  cases enabled
  · simp only [Bool.false_eq_true, dite_false]
    exact qre_ok ⟨same, regs ▸ .same⟩
  · rcases noDivide with no32 | long
    · change u.regs.FeatureImpl[0] = false at no32
      simp only [no32, Bool.true_eq, Bool.false_eq_true, dite_true, dite_false, ite_true, ite_false]
      apply qre_ok
      try simp only [no32, Bool.false_eq_true, dite_false, ite_false, dite_true, ite_true,
            dite_eq_ite, ite_self]
      refine pmuStateIte (P := fun t => memOut t = memOut s ∧ CycleCounterRegs s.regs t.regs) ?_ ?_
      · exact ⟨same, regs ▸ .overflow _ _ _⟩
      · exact ⟨same, regs ▸ .counter _⟩
    · change Sail.BitVec.extractLsb (u.regs.bank_BitVec_64 .PMCR_EL0) 6 6 = 1#1 at long
      simp only [long, beq_self_eq_true, Bool.true_eq, Bool.false_eq_true, dite_true, dite_false,
          ite_true, ite_false]
      apply qre_ok
      have l : _get_PMCR_EL0_Type_LC (Register.PMCR_EL0.get u.regs) = 1#1 := long
      try simp only [l, long, beq_self_eq_true, dite_false, ite_false, dite_true, ite_true,
            dite_eq_ite, ite_self]
      refine pmuStateIte (P := fun t => memOut t = memOut s ∧ CycleCounterRegs s.regs t.regs) ?_ ?_
      · exact ⟨same, regs ▸ .overflow _ _ _⟩
      · exact ⟨same, regs ▸ .counter _⟩


end IsaWitness.Std.Debug.Off
