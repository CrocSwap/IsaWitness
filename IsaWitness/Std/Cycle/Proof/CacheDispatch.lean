/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.ZeroDispatch

/-! # D369/A34: the IC IVAU and DC CVAC keys under the real dispatcher

The generated system-op write dispatcher `AArch64_AutoGen_SysOpsWrite`:
- dispatches the DC CVAC key (`op0 = 1`, `op1 = 3`, `CRn = 7`, `op2 = 1`, `CRm = 10`) to `DC_CVAC_SysOpsWrite`
  (`cvac_dispatch`)
- dispatches the IC IVAU key (same, `CRm = 5`) to `IC_IVAU_SysOpsWrite` (`ivau_dispatch`)

Both hold for every exception level and register. The three keys (DC ZVA with `CRm = 4`, IC IVAU, DC CVAC) are
pairwise distinct, so no two of the three guards hold at once (`cacheGuards_exclusive`). -/

open Sail ArmFull ArmFull.Functions
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- **DC CVAC dispatch.** -/
theorem cvac_dispatch (el : BitVec 2) (t : Int) :
    AArch64_AutoGen_SysOpsWrite el 1#2 3#3 7#4 1#3 10#4 t =
      DC_CVAC_SysOpsWrite_a3e7839db596aa73 el 1#2 3#3 7#4 1#3 10#4 t := by
  unfold AArch64_AutoGen_SysOpsWrite
  simp (config := { decide := true }) only [↓reduceIte]

/-- **IC IVAU dispatch.** -/
theorem ivau_dispatch (el : BitVec 2) (t : Int) :
    AArch64_AutoGen_SysOpsWrite el 1#2 3#3 7#4 1#3 5#4 t =
      IC_IVAU_SysOpsWrite_f40d5c6453a840a5 el 1#2 3#3 7#4 1#3 5#4 t := by
  unfold AArch64_AutoGen_SysOpsWrite
  simp (config := { decide := true }) only [↓reduceIte]

/-- The dispatcher's cache-maintenance guard at `CRm = m` (with `op0 = 1`, `op1 = 3`, `CRn = 7`, `op2 = 1`). -/
abbrev cacheGuard (m : BitVec 4) (op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3)
    (crm : BitVec 4) : Bool :=
  ((((crm == m) && (crn == 0b0111#4)) && (op0 == 0b01#2)) && (op1 == 0b011#3)) && (op2 == 0b001#3)

/-- **Distinct keys**: the DC ZVA (`CRm = 4`), IC IVAU (`CRm = 5`) and DC CVAC (`CRm = 10`) guards are pairwise
exclusive. -/
theorem cacheGuards_exclusive (op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) :
    ¬ (cacheGuard 0b0100#4 op0 op1 crn op2 crm = true ∧ cacheGuard 0b0101#4 op0 op1 crn op2 crm = true) ∧
    ¬ (cacheGuard 0b0100#4 op0 op1 crn op2 crm = true ∧ cacheGuard 0b1010#4 op0 op1 crn op2 crm = true) ∧
    ¬ (cacheGuard 0b0101#4 op0 op1 crn op2 crm = true ∧ cacheGuard 0b1010#4 op0 op1 crn op2 crm = true) := by
  simp only [cacheGuard, Bool.and_eq_true, beq_iff_eq]
  refine ⟨?_, ?_, ?_⟩ <;> rintro ⟨⟨⟨⟨⟨h1, -⟩, -⟩, -⟩, -⟩, ⟨⟨⟨⟨h2, -⟩, -⟩, -⟩, -⟩⟩ <;> rw [h1] at h2 <;> exact absurd h2 (by decide)

/-- The three keys give three different operations: each key's dispatch is its own operation. -/
theorem cacheKeys_ne : (4#4 : BitVec 4) ≠ 5#4 ∧ (4#4 : BitVec 4) ≠ 10#4 ∧ (5#4 : BitVec 4) ≠ 10#4 := by decide

end
end IsaWitness.Std.Cycle.Proof
