/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.L6.L2M11.TlbiVaObs
public import IsaWitness.Cycle.Proof.L6.L2M11.TlbiRangeProps
public import IsaWitness.Cycle.Proof.L6.L2M11.TlbDiscipline
public import IsaWitness.Cycle.Proof.L6.L2M11.CacheMaintEvents
public import IsaWitness.Cycle.Proof.L6.L2M11.CacheDescProps

@[expose] public section

/-! # L6 Lane L2 M11 (`SysCache`): `SysCacheSummary` — unified M11 SysCache summary (D1149) -/

open IsaWitness.Std.Tlb

namespace IsaWitness.Cycle.Proof.L6.L2M11
set_option autoImplicit false

/-- Unified summary of `TlbiDecode` range alignment and positive length. -/
theorem tlbiRange_wellFormed (xt : BitVec 64) :
    (tlbiRangeVA xt).toNat % 4096 = 0 ∧ 4096 ≤ tlbiRangeLen xt :=
  ⟨tlbiRangeVA_aligned xt, tlbiRangeLen_pos xt⟩

end IsaWitness.Cycle.Proof.L6.L2M11
