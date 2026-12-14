/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.L6DcZva.ZeroDispatch

/-! # D369/A34/D1167: `CacheDispatch` — IC IVAU & DC CVAC keys under real dispatch (Row 174) -/

@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

/-- **DC CVAC dispatch**: `(1,3,7,1,10)` dispatches to `DC_CVAC_SysOpsWrite`. -/
theorem cvac_dispatch (el : BitVec 2) (t : Int) :
    AArch64_AutoGen_SysOpsWrite el 1#2 3#3 7#4 1#3 10#4 t =
      DC_CVAC_SysOpsWrite_a3e7839db596aa73 el 1#2 3#3 7#4 1#3 10#4 t := by
  unfold AArch64_AutoGen_SysOpsWrite
  simp (config := { decide := true }) only [↓reduceIte]

/-- **IC IVAU dispatch**: `(1,3,7,1,5)` dispatches to `IC_IVAU_SysOpsWrite`. -/
theorem ivau_dispatch (el : BitVec 2) (t : Int) :
    AArch64_AutoGen_SysOpsWrite el 1#2 3#3 7#4 1#3 5#4 t =
      IC_IVAU_SysOpsWrite_f40d5c6453a840a5 el 1#2 3#3 7#4 1#3 5#4 t := by
  unfold AArch64_AutoGen_SysOpsWrite
  simp (config := { decide := true }) only [↓reduceIte]

/-- Guard predicate for any EL0 cache-by-VA key `(1, 3, 7, 1, crm)`. -/
def cacheVaGuard (target : BitVec 4) (op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) : Bool :=
  ((((crm == target) && (crn == 0b0111#4)) && (op0 == 0b01#2)) &&
    (op1 == 0b011#3)) && (op2 == 0b001#3)

/-- The three keys DC ZVA (`CRm=4`), IC IVAU (`CRm=5`), and DC CVAC (`CRm=10`) are pairwise
exclusive: no two guards hold simultaneously. -/
theorem cacheGuards_exclusive (op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) :
    ¬ (cacheVaGuard 4#4 op0 op1 crn op2 crm = true ∧
        cacheVaGuard 5#4 op0 op1 crn op2 crm = true) ∧
    ¬ (cacheVaGuard 4#4 op0 op1 crn op2 crm = true ∧
        cacheVaGuard 10#4 op0 op1 crn op2 crm = true) ∧
    ¬ (cacheVaGuard 5#4 op0 op1 crn op2 crm = true ∧
        cacheVaGuard 10#4 op0 op1 crn op2 crm = true) := by
  simp only [cacheVaGuard, Bool.and_eq_true, beq_iff_eq]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨⟨⟨⟨⟨h1, _⟩, _⟩, _⟩, _⟩, ⟨⟨⟨⟨h2, _⟩, _⟩, _⟩, _⟩⟩; rw [h1] at h2; cases h2
  · rintro ⟨⟨⟨⟨⟨h1, _⟩, _⟩, _⟩, _⟩, ⟨⟨⟨⟨h2, _⟩, _⟩, _⟩, _⟩⟩; rw [h1] at h2; cases h2
  · rintro ⟨⟨⟨⟨⟨h1, _⟩, _⟩, _⟩, _⟩, ⟨⟨⟨⟨h2, _⟩, _⟩, _⟩, _⟩⟩; rw [h1] at h2; cases h2

/-- Full `CacheDispatch` (Row 174): DC CVAC and IC IVAU dispatch under `AArch64_AutoGen_SysOpsWrite`
together with pairwise mutual exclusion of DC ZVA, IC IVAU, and DC CVAC guards. -/
theorem cacheDispatch :
    (∀ (el : BitVec 2) (t : Int),
      AArch64_AutoGen_SysOpsWrite el 1#2 3#3 7#4 1#3 10#4 t =
        DC_CVAC_SysOpsWrite_a3e7839db596aa73 el 1#2 3#3 7#4 1#3 10#4 t) ∧
    (∀ (el : BitVec 2) (t : Int),
      AArch64_AutoGen_SysOpsWrite el 1#2 3#3 7#4 1#3 5#4 t =
        IC_IVAU_SysOpsWrite_f40d5c6453a840a5 el 1#2 3#3 7#4 1#3 5#4 t) ∧
    (∀ (op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4),
      ¬ (cacheVaGuard 4#4 op0 op1 crn op2 crm = true ∧
          cacheVaGuard 5#4 op0 op1 crn op2 crm = true) ∧
      ¬ (cacheVaGuard 4#4 op0 op1 crn op2 crm = true ∧
          cacheVaGuard 10#4 op0 op1 crn op2 crm = true) ∧
      ¬ (cacheVaGuard 5#4 op0 op1 crn op2 crm = true ∧
          cacheVaGuard 10#4 op0 op1 crn op2 crm = true)) :=
  ⟨cvac_dispatch, ivau_dispatch, cacheGuards_exclusive⟩

end IsaWitness.Std.Cycle.Proof
