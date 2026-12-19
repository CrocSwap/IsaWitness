/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.UserDcZva.CacheDispatch

/-! # D369/A34/D1167: `CacheMoreDispatch` — DC CIVAC, CVAU, CVAP dispatch & exclusion (Row 185) -/

@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

/-- **DC CIVAC dispatch** (`CRm=14`). -/
theorem civac_dispatch (el : BitVec 2) (t : Int) :
    AArch64_AutoGen_SysOpsWrite el 1#2 3#3 7#4 1#3 14#4 t =
      DC_CIVAC_SysOpsWrite_aa1291714e4724c8 el 1#2 3#3 7#4 1#3 14#4 t := by
  unfold AArch64_AutoGen_SysOpsWrite
  simp (config := { decide := true }) only [↓reduceIte]

/-- **DC CVAU dispatch** (`CRm=11`). -/
theorem cvau_dispatch (el : BitVec 2) (t : Int) :
    AArch64_AutoGen_SysOpsWrite el 1#2 3#3 7#4 1#3 11#4 t =
      DC_CVAU_SysOpsWrite_994be56e554e4f7c el 1#2 3#3 7#4 1#3 11#4 t := by
  unfold AArch64_AutoGen_SysOpsWrite
  simp (config := { decide := true }) only [↓reduceIte]

/-- **DC CVAP dispatch** (`CRm=12`). -/
theorem cvap_dispatch (el : BitVec 2) (t : Int) :
    AArch64_AutoGen_SysOpsWrite el 1#2 3#3 7#4 1#3 12#4 t =
      DC_CVAP_SysOpsWrite_6979d303ac43aa55 el 1#2 3#3 7#4 1#3 12#4 t := by
  unfold AArch64_AutoGen_SysOpsWrite
  simp (config := { decide := true }) only [↓reduceIte]

/-- Two cache-by-VA guards hold simultaneously only when their `CRm` targets are identical. -/
theorem cacheGuard_unique {t1 t2 : BitVec 4} {op0 : BitVec 2} {op1 : BitVec 3}
    {crn : BitVec 4} {op2 : BitVec 3} {crm : BitVec 4}
    (h1 : cacheVaGuard t1 op0 op1 crn op2 crm = true)
    (h2 : cacheVaGuard t2 op0 op1 crn op2 crm = true) : t1 = t2 := by
  simp only [cacheVaGuard, Bool.and_eq_true, beq_iff_eq] at h1 h2
  exact h1.1.1.1.1.symm.trans h2.1.1.1.1

/-- Full `CacheMoreDispatch` (Row 185): DC CIVAC, CVAU, and CVAP dispatch under
`AArch64_AutoGen_SysOpsWrite` together with general cache-by-VA guard uniqueness. -/
theorem cacheMoreDispatch :
    (∀ (el : BitVec 2) (t : Int),
      AArch64_AutoGen_SysOpsWrite el 1#2 3#3 7#4 1#3 14#4 t =
        DC_CIVAC_SysOpsWrite_aa1291714e4724c8 el 1#2 3#3 7#4 1#3 14#4 t) ∧
    (∀ (el : BitVec 2) (t : Int),
      AArch64_AutoGen_SysOpsWrite el 1#2 3#3 7#4 1#3 11#4 t =
        DC_CVAU_SysOpsWrite_994be56e554e4f7c el 1#2 3#3 7#4 1#3 11#4 t) ∧
    (∀ (el : BitVec 2) (t : Int),
      AArch64_AutoGen_SysOpsWrite el 1#2 3#3 7#4 1#3 12#4 t =
        DC_CVAP_SysOpsWrite_6979d303ac43aa55 el 1#2 3#3 7#4 1#3 12#4 t) ∧
    (∀ {t1 t2 : BitVec 4} {op0 : BitVec 2} {op1 : BitVec 3}
        {crn : BitVec 4} {op2 : BitVec 3} {crm : BitVec 4},
      cacheVaGuard t1 op0 op1 crn op2 crm = true →
      cacheVaGuard t2 op0 op1 crn op2 crm = true → t1 = t2) :=
  ⟨civac_dispatch, cvau_dispatch, cvap_dispatch, fun h1 h2 => cacheGuard_unique h1 h2⟩

end IsaWitness.Std.Cycle.Proof
