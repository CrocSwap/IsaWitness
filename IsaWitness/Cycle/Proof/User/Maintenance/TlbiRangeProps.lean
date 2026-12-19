/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Effects.TlbiDecode

@[expose] public section

/-! # User Lane L2 M11 (`SysCache`): `TlbiRangeProps` — algebraic bounds on `TlbiDecode` (D1149) -/

open IsaWitness.Std.Tlb

namespace IsaWitness.Cycle.Proof.User.Maintenance
set_option autoImplicit false

/-- `tlbiRangeVA` is always 4 KiB page-aligned (`% 4096 = 0`). -/
theorem tlbiRangeVA_aligned (xt : BitVec 64) : (tlbiRangeVA xt).toNat % 4096 = 0 := by
  unfold tlbiRangeVA bitsOf
  rw [BitVec.toNat_ofNat]
  have hlt : (xt.toNat >>> 0) % 2 ^ 37 * 4096 < 2 ^ 64 := by
    have : (xt.toNat >>> 0) % 2 ^ 37 < 2 ^ 37 := Nat.mod_lt _ (by decide)
    omega
  rw [Nat.mod_eq_of_lt hlt]
  omega

/-- `tlbiRangeLen` is always strictly positive (`≥ 4096`). -/
theorem tlbiRangeLen_pos (xt : BitVec 64) : 4096 ≤ tlbiRangeLen xt := by
  unfold tlbiRangeLen
  exact Nat.le_mul_of_pos_left 4096 (Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by decide)))

/-- Every `TLBI` all-ASID (`asid = none`) event covers any `TlbTag`. -/
theorem asidCovers_none (ev : TlbiEvent) (tag : TlbTag) (h : ev.asid = none) :
    asidCovers ev tag := by
  simp [asidCovers, h]

/-- Every `TLBI` all-VA (`vaStart = none`) event covers any `TlbWalkRecord`. -/
theorem vaCovers_none (ev : TlbiEvent) (r : TlbWalkRecord) (h : ev.vaStart = none) :
    vaCovers ev r := by
  simp [vaCovers, h]

/-- An all-ASID, all-VA, matching-VMID, non-last-level, no-TTL TLBI event covers every walk
record at any level under `armArchInv`. -/
theorem armArchInv_all_covers (ev : TlbiEvent) (r : TlbWalkRecord) (lvl : TlbLevel)
    (hvmid : ev.vmid = r.tag.vmid) (hasid : ev.asid = none)
    (hva : ev.vaStart = none) (hlast : ev.lastLevelOnly = false) (httl : ev.ttl = none) :
    armArchInv.covers ev r lvl := by
  simp [armArchInv, hvmid, asidCovers, hasid, vaCovers, hva, hlast, httl]

end IsaWitness.Cycle.Proof.User.Maintenance
