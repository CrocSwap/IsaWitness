/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.SysReg.Internal.WrapW.WriteCasePmu9
public import IsaWitness.Std.Cycle.SysReg.Internal.WrapW.WriteCasePmu9c13
public import IsaWitness.Std.Cycle.SysReg.Internal.WrapW.WriteCasePmu14
public import IsaWitness.Std.Cycle.SysReg.Internal.WrapW.WriteCasePmswinc

/-! DISPRES D328 (ct-1): the PMU write group (op0 = 3, CRn 9 / 14) in the `hPmu` shape of `wrapWrite_assembled`.
Extra premises first: the CRm range, the V2 PMU tempxt exclusion (the body of `NotPmuTempxtEnc`), the
PMSWINC no-normal-return AutoGen fact, and the op1 ≠ 3 case. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false

public theorem wrapWrite_pmu {W : Footprint} {sX : State} (hFp : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (hWd : W.Pairwise Exception.Disj) (hT : EL3SysTrapsAt W sX) (hP : PerfOffAt W sX) (hS : SpmOffAt W sX)
    (op0 op1 crn crm op2 t : Int) (ht : 0 ≤ t ∧ t ≤ 31)
    (hAG : ∀ el : BitVec 2, GT W sX (AArch64_AutoGen_SysRegWrite el (integer_subrange op0 1 0) (integer_subrange op1 2 0)
      (integer_subrange crn 3 0) (integer_subrange op2 2 0) (integer_subrange crm 3 0) t))
    (hcrm : 0 ≤ crm ∧ crm ≤ 15)
    (hNP : ¬ (op0 = 3 ∧ op1 = 3 ∧ ((crn = 9 ∧ ((crm = 12 ∧ 0 ≤ op2 ∧ op2 ≤ 3) ∨ (crm = 14 ∧ op2 = 3) ∨
      (crm = 13 ∧ (op2 = 1 ∨ op2 = 2)))) ∨ (crn = 14 ∧ 8 ≤ crm ∧ crm ≤ 15))))
    (hSw : op0 = 3 → op1 = 3 → crn = 9 → crm = 12 → op2 = 4 → ∀ el : BitVec 2,
      G (ExecInvW W sX) (fun _ => False) (ExecW sX) (ExcTakenDone W sX)
        (AArch64_AutoGen_SysRegWrite el (integer_subrange op0 1 0) (integer_subrange op1 2 0)
          (integer_subrange crn 3 0) (integer_subrange op2 2 0) (integer_subrange crm 3 0) t))
    (hOp1 : op0 = 3 → op1 ≠ 3 → crn = 9 ∨ crn = 14 → GT W sX (AArch64_SysRegWrite op0 op1 crn crm op2 t)) :
    op0 = 3 → crn = 9 ∨ crn = 14 → GT W sX (AArch64_SysRegWrite op0 op1 crn crm op2 t) := by
  intro h0 hc
  by_cases h1 : op1 = 3
  case neg => exact hOp1 h0 h1 hc
  subst h0 h1
  rcases hc with rfl | rfl
  · by_cases hm12 : crm = 12
    · subst hm12
      by_cases h4 : op2 = 4
      · subst h4
        exact wrapWrite_pmswinc hFp ha64 hWd hT hP hS t ht (hSw rfl rfl rfl rfl rfl)
      · exact wrapWrite_op3_crn9_default hFp ha64 hWd hT hP hS 12 op2 t ht hAG
          (by simp only [Bool.and_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]; omega)
          (by simp only [Bool.and_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]; omega)
          (by simp only [Bool.and_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]; omega)
          (by simp only [Bool.and_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]; omega)
          (by simp only [Bool.and_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]; omega)
    · by_cases hm13 : crm = 13
      · subst hm13
        exact wrapWrite_op3_crn9_crm13 hFp ha64 hWd hT hP hS op2 t ht hAG
          (by simp only [beq_eq_false_iff_ne, ne_eq]; omega) (by simp only [beq_eq_false_iff_ne, ne_eq]; omega)
      · exact wrapWrite_op3_crn9_default hFp ha64 hWd hT hP hS crm op2 t ht hAG
          (by simp only [Bool.and_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]; omega)
          (by simp only [Bool.and_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]; omega)
          (by simp only [Bool.and_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]; omega)
          (by simp only [Bool.and_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]; omega)
          (by simp only [Bool.and_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]; omega)
  · have hlo : crm = 0 ∨ crm = 1 ∨ crm = 2 ∨ crm = 3 ∨ crm = 4 ∨ crm = 5 ∨ crm = 6 ∨ crm = 7 := by omega
    have hFG : (Sail.BitVec.castWidth (m := 2) (integer_subrange crm 3 2) == 0b10#2) = false ∧
        (Sail.BitVec.castWidth (m := 2) (integer_subrange crm 3 2) == 0b11#2) = false := by
      rcases hlo with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact wrapWrite_op3_crn14_low hFp ha64 hWd hT hP hS crm op2 t ht hAG hFG.1 hFG.2

end IsaWitness.Std.Cycle.Proof.SysGen
