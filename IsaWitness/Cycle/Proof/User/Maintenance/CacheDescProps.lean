/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Maintenance.CacheAccessKind
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Features

@[expose] public section

/-! # User Lane L2 M11 (`SysCache`): `CacheDescProps` — DC/IC cache descriptor algebra (D1149) -/

open Sail ArmFull

namespace IsaWitness.Cycle.Proof.User.Maintenance
set_option autoImplicit false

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

end IsaWitness.Cycle.Proof.User.Maintenance
