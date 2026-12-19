/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Maintenance.TlbiVaObs
public import IsaWitness.Cycle.Proof.User.Maintenance.TlbiRangeProps
public import IsaWitness.Cycle.Proof.User.Maintenance.TlbDiscipline
public import IsaWitness.Cycle.Proof.User.Maintenance.CacheMaintEvents
public import IsaWitness.Cycle.Proof.User.Maintenance.CacheDescProps

@[expose] public section

/-! # User Lane L2 M11 (`SysCache`): `SysCacheSummary` — unified M11 SysCache summary (D1149) -/

open IsaWitness.Std.Tlb

namespace IsaWitness.Cycle.Proof.User.Maintenance
set_option autoImplicit false

/-- Unified summary of `TlbiDecode` range alignment and positive length. -/
theorem tlbiRange_wellFormed (xt : BitVec 64) :
    (tlbiRangeVA xt).toNat % 4096 = 0 ∧ 4096 ≤ tlbiRangeLen xt :=
  ⟨tlbiRangeVA_aligned xt, tlbiRangeLen_pos xt⟩

end IsaWitness.Cycle.Proof.User.Maintenance
