/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.CacheDispatch

/-! # D369/A34: DC CIVAC, CVAU and CVAP keys under the real dispatcher

The generated dispatcher `AArch64_AutoGen_SysOpsWrite`, with `op0 = 1`, `op1 = 3`, `CRn = 7` and `op2 = 1`:
- dispatches `CRm = 14` to `DC_CIVAC_SysOpsWrite` (`civac_dispatch`)
- dispatches `CRm = 11` to `DC_CVAU_SysOpsWrite` (`cvau_dispatch`)
- dispatches `CRm = 12` to `DC_CVAP_SysOpsWrite` (`cvap_dispatch`)

Each holds for every exception level and register. Two cache guards hold together only when their `CRm` values
agree (`cacheGuard_unique`). So the guards for ZVA (4), IVAU (5), CVAC (10), CVAU (11), CVAP (12) and CIVAC (14)
are pairwise exclusive. -/

open Sail ArmFull ArmFull.Functions
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- **DC CIVAC dispatch.** -/
theorem civac_dispatch (el : BitVec 2) (t : Int) :
    AArch64_AutoGen_SysOpsWrite el 1#2 3#3 7#4 1#3 14#4 t =
      DC_CIVAC_SysOpsWrite_aa1291714e4724c8 el 1#2 3#3 7#4 1#3 14#4 t := by
  unfold AArch64_AutoGen_SysOpsWrite
  simp (config := { decide := true }) only [↓reduceIte]

/-- **DC CVAU dispatch.** -/
theorem cvau_dispatch (el : BitVec 2) (t : Int) :
    AArch64_AutoGen_SysOpsWrite el 1#2 3#3 7#4 1#3 11#4 t =
      DC_CVAU_SysOpsWrite_994be56e554e4f7c el 1#2 3#3 7#4 1#3 11#4 t := by
  unfold AArch64_AutoGen_SysOpsWrite
  simp (config := { decide := true }) only [↓reduceIte]

/-- **DC CVAP dispatch.** -/
theorem cvap_dispatch (el : BitVec 2) (t : Int) :
    AArch64_AutoGen_SysOpsWrite el 1#2 3#3 7#4 1#3 12#4 t =
      DC_CVAP_SysOpsWrite_6979d303ac43aa55 el 1#2 3#3 7#4 1#3 12#4 t := by
  unfold AArch64_AutoGen_SysOpsWrite
  simp (config := { decide := true }) only [↓reduceIte]

/-- **Guard exclusion**: two cache-maintenance guards hold together only for the same `CRm`. -/
theorem cacheGuard_unique {m m' : BitVec 4} (op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3)
    (crm : BitVec 4) (h : cacheGuard m op0 op1 crn op2 crm = true) (h' : cacheGuard m' op0 op1 crn op2 crm = true) :
    m = m' := by
  simp only [cacheGuard, Bool.and_eq_true, beq_iff_eq] at h h'
  exact h.1.1.1.1.symm.trans h'.1.1.1.1

/-- The six cache-maintenance keys are pairwise distinct. -/
theorem cacheKeys6_nodup : [(4#4 : BitVec 4), 5#4, 10#4, 11#4, 12#4, 14#4].Nodup := by decide

end
end IsaWitness.Std.Cycle.Proof
