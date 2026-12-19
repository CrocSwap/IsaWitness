/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.UserDcZva.ZeroVirtualBlock

/-! # D369/A26/D1144: `ZeroBlockGeometry` — page-divisibility & offset fit of ZVA blocks (M7 L3B) -/

@[expose] public noncomputable section
open Sail ArmFull
open IsaWitness.Std

namespace IsaWitness.Std.Leak
set_option autoImplicit false

/-- Any power-of-two block size `n ≤ 2048` (`2 ^ (2 + b) ≤ 2048`) is positive and divides 4096. -/
theorem zva_pow2_dvd_4096 {b : Nat} (hle : 2 ^ (2 + b) ≤ 2048) :
    0 < 2 ^ (2 + b) ∧ 2 ^ (2 + b) ∣ 4096 := by
  refine ⟨Nat.pow_pos (by decide), ?_⟩
  have hle12 : 2 ^ (2 + b) ≤ 2 ^ 12 := by omega
  have hexp : 2 + b ≤ 12 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle12
  exact Nat.pow_dvd_pow 2 hexp

/-- An aligned block of size `n ∣ 4096` starting at `pa` (`n ∣ pa`) fits strictly inside
its 4 KiB page: `pa % 4096 + i < 4096` for all `i < n`. -/
theorem zva_block_fit {n pa : Nat} (hn : n ∣ 4096) (ha : n ∣ pa) (i : Nat) (hi : i < n) :
    pa % 4096 + i < 4096 := by
  have hmod : n ∣ pa % 4096 := (Nat.dvd_mod_iff hn).mpr ha
  have hsub : n ∣ 4096 - pa % 4096 := Nat.dvd_sub hn hmod
  have hpos : 0 < 4096 - pa % 4096 := by omega
  have hle : n ≤ 4096 - pa % 4096 := Nat.le_of_dvd hpos hsub
  omega

/-- Every byte `pa + i` (`i < n`) in an aligned block inside a 4 KiB page lies on the same
4 KiB page as `pa`. -/
theorem zva_block_same_page {n pa : Nat} (hn : n ∣ 4096) (ha : n ∣ pa) (i : Nat) (hi : i < n) :
    (pa + i) / 4096 = pa / 4096 := by
  have hfit := zva_block_fit hn ha i hi
  omega

/-- Every byte `pa + i` (`i < n`) in an aligned block inside a 4 KiB page lies in the same
64 KiB region (`>>> 16`) as `pa`, preserving non-MMIO/non-GIC exclusion. -/
theorem zva_block_same_64k {n pa : Nat} (hn : n ∣ 4096) (ha : n ∣ pa) (i : Nat) (hi : i < n) :
    (pa + i) >>> 16 = pa >>> 16 := by
  have hpage := zva_block_same_page hn ha i hi
  simp only [Nat.shiftRight_eq_div_pow]
  omega

end IsaWitness.Std.Leak
