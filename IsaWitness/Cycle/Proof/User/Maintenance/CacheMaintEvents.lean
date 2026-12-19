/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Maintenance.MemoryAccessEvent
public import IsaWitness.Cycle.Proof.User.Maintenance.MaintenanceEvents

@[expose] public section

/-! # User Lane L2 M11 (`SysCache`): `CacheMaintEvents` — cache event classification (D1149) -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull

namespace IsaWitness.Cycle.Proof.User.Maintenance
set_option autoImplicit false

/-- Maintenance events (`tlbi`, `cacheOp`) are never memory read/write events. -/
theorem maint_disjoint_memAccess (e : Event) (h : isMaintEvent e = true) :
    isMemAccessEvent e = false := by
  cases e <;> simp [isMaintEvent, isMemAccessEvent] at h ⊢

/-- Memory read/write events are never maintenance events. -/
theorem memAccess_not_maint (e : Event) (h : isMemAccessEvent e = true) :
    isMaintEvent e = false := by
  cases e <;> simp [isMaintEvent, isMemAccessEvent] at h ⊢

/-- A list of pure maintenance events contains zero memory access events. -/
theorem maintList_no_memAccess (es : List Event) (h : ∀ e ∈ es, isMaintEvent e = true) :
    ∀ e ∈ es, isMemAccessEvent e = false :=
  fun e he => maint_disjoint_memAccess e (h e he)

end IsaWitness.Cycle.Proof.User.Maintenance
