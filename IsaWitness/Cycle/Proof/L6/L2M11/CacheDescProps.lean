/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Features

@[expose] public section

/-! # L6 Lane L2 M11 (`SysCache`): `CacheDescProps` — DC/IC cache descriptor algebra (D1149) -/

open Sail ArmFull

namespace IsaWitness.Cycle.Proof.L6.L2M11
set_option autoImplicit false

/-- A cache-maintenance access descriptor has `acctype ∈ {.AccessType_DC, .AccessType_IC}`. -/
def isCacheMaintAccType (k : AccessType) : Bool :=
  match k with
  | .AccessType_DC => true
  | .AccessType_IC => true
  | _ => false

theorem isCacheMaintAccType_dc : isCacheMaintAccType .AccessType_DC = true := rfl

theorem isCacheMaintAccType_ic : isCacheMaintAccType .AccessType_IC = true := rfl

theorem cacheMaintAccType_ne_gpr {k : AccessType} (h : isCacheMaintAccType k = true) :
    k ≠ .AccessType_GPR := by
  cases k <;> simp [isCacheMaintAccType] at h ⊢

theorem cacheMaintAccType_ne_asimd {k : AccessType} (h : isCacheMaintAccType k = true) :
    k ≠ .AccessType_ASIMD := by
  cases k <;> simp [isCacheMaintAccType] at h ⊢

theorem cacheMaintAccType_ne_ifetch {k : AccessType} (h : isCacheMaintAccType k = true) :
    k ≠ .AccessType_IFETCH := by
  cases k <;> simp [isCacheMaintAccType] at h ⊢

end IsaWitness.Cycle.Proof.L6.L2M11
