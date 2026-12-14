/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.L6.L3B.ZeroRangeCut

@[expose] public noncomputable section

/-! # L6 Lane L3B (`M7 DcZvaV3`): `DcZvaFrameKit` — page-aligned ZVA block framing (D1144) -/

namespace IsaWitness.Cycle.Proof.L6.L3B
set_option autoImplicit false

/-- A well-formed ZVA block size `n` is a positive divisor of 4096 (`n ≤ 2048`). -/
structure ZvaBlockSize (n : Nat) : Prop where
  pos : 0 < n
  dvdPage : n ∣ 4096
  leHalfPage : n ≤ 2048

/-- Any aligned ZVA block `[pa, pa + n)` fits strictly within its 4 KiB page. -/
theorem zvaBlock_page_fit {n pa : Nat} (hb : ZvaBlockSize n) (halign : n ∣ pa)
    (i : Nat) (hi : i < n) : pa % 4096 + i < 4096 := by
  have hmod : n ∣ pa % 4096 := (Nat.dvd_mod_iff hb.dvdPage).mpr halign
  have hsub : n ∣ 4096 - pa % 4096 := Nat.dvd_sub hb.dvdPage hmod
  have hle : n ≤ 4096 - pa % 4096 := Nat.le_of_dvd (by omega) hsub
  omega

/-- Every byte in an aligned ZVA block shares the 4 KiB page number of `pa`. -/
theorem zvaBlock_same_page {n pa : Nat} (hb : ZvaBlockSize n) (halign : n ∣ pa)
    (i : Nat) (hi : i < n) : (pa + i) / 4096 = pa / 4096 := by
  have hfit := zvaBlock_page_fit hb halign i hi
  omega

/-- Every byte in an aligned ZVA block shares the 64 KiB region (`>>> 16`) of `pa`. -/
theorem zvaBlock_same_64k {n pa : Nat} (hb : ZvaBlockSize n) (halign : n ∣ pa)
    (i : Nat) (hi : i < n) : (pa + i) >>> 16 = pa >>> 16 := by
  have hpage := zvaBlock_same_page hb halign i hi
  simp only [Nat.shiftRight_eq_div_pow]
  omega

/-- An aligned ZVA block starting at `start` with `start + n ≤ 2^64` has pairwise-distinct byte
addresses (`Nodup`). -/
theorem zvaBlock_nodup {start n : Nat} (fit : start + n ≤ 2 ^ 64) :
    ((List.range n).map (fun i => BitVec.ofNat 64 start + BitVec.ofNat 64 i)).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  refine List.Pairwise.imp_of_mem ?_ List.nodup_range
  intro i j hi hj hne heq
  exact hne (zeroRange_offset_inj start 1 n i j (by simpa using fit)
    (by have := List.mem_range.1 hi; omega) (by have := List.mem_range.1 hj; omega)
    (by simpa [BitVec.ofNat_add] using heq))

end IsaWitness.Cycle.Proof.L6.L3B
