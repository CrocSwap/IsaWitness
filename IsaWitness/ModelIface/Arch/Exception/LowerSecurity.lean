/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Internal.Run

public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! The AArch64-only lower-level non-secure query, including the model's EL2-enabled check. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem IsaWitness.Std.SimdAccess IsaWitness.Std.Regime
open IsaWitness.Std.Translate.Proof
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

namespace IsaWitness.Std.Exception

/-- A higher level without AArch32 capability returns false and keeps the register file. -/
theorem elUsingA64 (s : State) (el : BitVec 2) (h32 : noAArch32Above s.regs) (nonzero : el ≠ EL0) :
    ∃ t, ELUsingAArch32 el s = .ok false t ∧ t.regs = s.regs := by
  have view := elUsingSites el s h32 nonzero
  have exactRun := elUsing_run el s nonzero
  exact ⟨(elUsing el s).2, by simpa only [view] using exactRun, elUsing_regs el s⟩

/-- A non-secure lower-level query succeeds and preserves the register file. -/
theorem securityLowerNS (s : State) (el : BitVec 2)
    (noRme : featureAt s.regs .FEAT_RME = false)
    (has3 : haveEL s.regs EL3 = true)
    (ns : _get_SCR_EL3_Type_NS (Register.SCR_EL3.get s.regs) = 1#1)
    (h32 : noAArch32Above s.regs) (h64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (lower : el ≠ EL3) (allowEL2 : el = EL2 → el2At s.regs = true) :
    Runs (SecurityStateAtEL el) s (fun acc t => acc = .SS_NonSecure ∧ t.regs = s.regs) := by
  let first := bumpState 503 s
  have firstRegs : first.regs = s.regs := rfl
  let afterEL2 := if el = EL2 then skipState (el2Sites s.regs) first else first
  have afterRegs : afterEL2.regs = s.regs := by
    unfold afterEL2
    split
    · exact (skipState_regs _ _).trans firstRegs
    · exact firstRegs
  obtain ⟨u, elA64, regs⟩ := elUsingA64 afterEL2 EL3 (afterRegs.symm ▸ h32) el3_ne
  refine ⟨_, u, ?_, rfl, regs.trans afterRegs⟩
  unfold SecurityStateAtEL SailME.run
  refine (runME_bind_ok (t' := first)
    (a := oracleChoiceSource.chooseAt (.bitvector 2) (nextLabel 503 s) first.choiceState) ?_).trans
        ?_
  · exact (bindME_ok (lift_ok _ _ _ _ (occLabel_run 503 s))).trans (lift_ok _ _ _ _ rfl)
  refine (runME_bind_ok (a := false) (t' := first) ?_).trans ?_
  · exact lift_ok _ _ _ _ (by simp only [HaveRME, feature_run, firstRegs, noRme])
  simp only [Bool.false_eq_true, ite_false]
  refine (runME_bind_ok (a := true) (t' := first) ?_).trans ?_
  · exact lift_ok _ _ _ _ (by simp only [haveEL_run, firstRegs, has3])
  have not3 : (el == EL3) = false := beq_eq_false_iff_ne.mpr lower
  simp only [not3, Bool.not_true, Bool.false_eq_true, ite_false]
  refine (runME_bind_ok (a := true) (t' := afterEL2) ?_).trans ?_
  · by_cases at2 : el = EL2
    · simp only [at2, bne, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ite_false, afterEL2,
        ite_true]
      exact lift_ok _ _ _ _ (by
          simpa only [allowEL2 at2] using el2_run s.regs h32 h64 first firstRegs)
    · have neq2 : (el != EL2) = true := bne_iff_ne.mpr at2
      simp only [neq2, ite_true, afterEL2, at2, ite_false]
      rfl
  refine (runME_bind_ok (a := ()) (t' := afterEL2) (lift_ok _ _ _ _ rfl)).trans ?_
  refine (runME_bind_ok (lift_ok _ _ _ _ elA64)).trans ?_
  simp only [Bool.not_false, ite_true]
  refine (runME_bind_ok (a := Register.SCR_EL3.get s.regs) (t' := u) ?_).trans ?_
  · rw [lift_read, regs.trans afterRegs]
  simp only [ns, beq_self_eq_true, ite_true]
  rfl

end IsaWitness.Std.Exception
end
