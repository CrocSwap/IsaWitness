/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import IsaWitness.Std.Cycle.Proof.S3SysRegDispatchV2

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

/-- D357. Exclude precisely the PMXEVCNTR_EL0 MRS encoding, independently of Rt.
The model can fail its SEL < 31 assertion when FEAT_FGT is absent. -/
@[expose] def NotPmxevCntrEnc (op0 op1 crn crm op2 : Int) : Prop :=
  ¬ (op0 = 3 ∧ op1 = 3 ∧ crn = 9 ∧ crm = 13 ∧ op2 = 2)

theorem NotPmxevCntrEnc.c9 {op0 op1 crn crm op2 : Int}
    (h : NotPmxevCntrEnc op0 op1 crn crm op2) (hk : crn = 9) (hv : op0 = 3) :
    op1 = 3 → crm = 13 → op2 ≠ 2 :=
  fun hp hm hq => h ⟨hv, hp, hk, hm, hq⟩

theorem pmxevCntr_negctl : ¬ NotPmxevCntrEnc 3 3 9 13 2 :=
  fun h => h ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The neighboring PMXEVTYPER_EL0 read remains in scope. -/
theorem pmxevType_inScope : NotPmxevCntrEnc 3 3 9 13 1 :=
  fun h => (by decide : (1 : Int) ≠ 2) h.2.2.2.2

end
end IsaWitness.Std.Cycle.Proof
