/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.DcVa.Zva
public import IsaWitness.Std.Cycle.Proof.S3SysOpsWCall

/-! # D369/A26: the virtual DC ZVA block lies in one page

`AArch64_MemZero` zeroes the block `Align_bits regval size` of `size = zvaSize r = 4 * 2 ^ DCZID_EL0.BS` bytes,
where `regval` is the register value read by `X_read`. With `ZeroBlockWellFormed`:
- `4 ≤ size ≤ 2048` and `size` divides `4096` (`zvaSize_bounds`)
- the block start is `regval / size * size` (`alignBits_toNat`)
- every byte `va + i` (`i < size`) has address `va.toNat + i` with no wraparound, in the 4 KiB page of `va`
  (`zva_block`)
- for the value actually read from register `t` (`zva_block_xread`). -/

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle
namespace IsaWitness.Std.Cycle.Proof.DcVa
set_option autoImplicit false

public section

theorem alignBits_toNat (x : BitVec 64) (size : Nat) (hs : 0 < size) :
    (Align_bits x (size : Int)).toNat = x.toNat / size * size := by
  unfold Align_bits Align_int Slice_int get_slice_int fdiv_int
  simp [Sail.BitVec.toNatInt]
  have hn : x.toNat / size * size ≤ x.toNat := Nat.div_mul_le_self _ _
  have hlt := x.isLt
  split
  · rename_i hc
    exfalso
    have : ¬ ((x.toNat : Int) < 0) := by omega
    simp_all
  split
  · rename_i hc
    exfalso
    omega
  have hl : BitVec.length x = 64 := rfl
  rw [hl, show ((x.toNat : Int) / (size : Int)) * (size : Int) = ((x.toNat / size * size : Nat) : Int) by
    rw [Int.natCast_mul, Int.natCast_ediv]]
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega), Int.toNat_natCast]
  omega

theorem zvaSize_bounds (r : Regs) (hw : ZeroBlockWellFormed r) :
    4 ≤ zvaSize r ∧ zvaSize r ≤ 2048 ∧ zvaSize r ∣ 4096 := by
  rw [zvaSize_eq]
  have h := hw.1
  generalize (_get_DCZID_EL0_Type_BS (Register.DCZID_EL0.get r)).toNat = bs at h ⊢
  have hmax : 4 * 2 ^ bs ≤ 2048 := h
  have hbs : bs ≤ 9 := by
    rcases Nat.lt_or_ge 9 bs with hc | hc
    · exfalso
      have : 2 ^ 10 ≤ 2 ^ bs := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    · exact hc
  refine ⟨by have := Nat.one_le_two_pow (n := bs); omega, hmax, ⟨2 ^ (10 - bs), ?_⟩⟩
  rw [Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_cancel' (by omega)]

/-- Bytes of an aligned block of a size dividing `4096` stay in one page, without wraparound. -/
theorem aligned_block_page (x size i : Nat) (hx : x < 2 ^ 64) (hs : 0 < size) (hd : size ∣ 4096)
    (hi : i < size) :
    x / size * size + i < 2 ^ 64 ∧ (x / size * size + i) / 4096 = x / size * size / 4096 := by
  obtain ⟨d, hdd⟩ := hd
  have he : 2 ^ 64 = size * (d * 2 ^ 52) := by rw [← Nat.mul_assoc, ← hdd]
  have hm : x / size < d * 2 ^ 52 := by
    rw [Nat.div_lt_iff_lt_mul hs]
    rw [he] at hx
    rw [Nat.mul_comm]; exact hx
  refine ⟨?_, ?_⟩
  · have : (x / size + 1) * size ≤ (d * 2 ^ 52) * size := Nat.mul_le_mul_right _ hm
    rw [he, Nat.mul_comm size]
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  · rw [hdd, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    congr 1
    rw [Nat.mul_div_cancel _ hs, Nat.add_comm, Nat.add_mul_div_right _ _ hs, Nat.div_eq_of_lt hi, Nat.zero_add]

/-- **The DC ZVA block**: start, size bounds, and every byte in the start's page without wraparound. -/
theorem zva_block (r : Regs) (hw : ZeroBlockWellFormed r) (x : BitVec 64) :
    (Align_bits x (zvaSize r : Int)).toNat = x.toNat / zvaSize r * zvaSize r ∧
      4 ≤ zvaSize r ∧ zvaSize r ≤ 2048 ∧ zvaSize r ∣ 4096 ∧
      ∀ i < zvaSize r,
        (Align_bits x (zvaSize r : Int) + BitVec.ofNat 64 i).toNat = (Align_bits x (zvaSize r : Int)).toNat + i ∧
        ((Align_bits x (zvaSize r : Int)).toNat + i) / 4096 = (Align_bits x (zvaSize r : Int)).toNat / 4096 := by
  obtain ⟨h4, h2048, hd⟩ := zvaSize_bounds r hw
  have hs : 0 < zvaSize r := by omega
  have ha := alignBits_toNat x (zvaSize r) hs
  refine ⟨ha, h4, h2048, hd, fun i hi => ?_⟩
  obtain ⟨hno, hpg⟩ := aligned_block_page x.toNat (zvaSize r) i x.isLt hs hd hi
  rw [ha]
  refine ⟨?_, hpg⟩
  rw [BitVec.toNat_add, ha, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt hno]

/-- **From the actual register read**: `X_read t 64` returns some value without changing state, and its
block has all the facts of `zva_block`. -/
theorem zva_block_xread (r : Regs) (hw : ZeroBlockWellFormed r) (t : Int) (ht : 0 ≤ t ∧ t ≤ 31) (s : State) :
    ∃ x, X_read t 64 s = .ok x s ∧
      (Align_bits x (zvaSize r : Int)).toNat = x.toNat / zvaSize r * zvaSize r ∧
      4 ≤ zvaSize r ∧ zvaSize r ≤ 2048 ∧ zvaSize r ∣ 4096 ∧
      ∀ i < zvaSize r,
        (Align_bits x (zvaSize r : Int) + BitVec.ofNat 64 i).toNat = (Align_bits x (zvaSize r : Int)).toNat + i ∧
        ((Align_bits x (zvaSize r : Int)).toNat + i) / 4096 = (Align_bits x (zvaSize r : Int)).toNat / 4096 := by
  obtain ⟨x, hx⟩ := SysOpsW.x_read_ok t ht s
  exact ⟨x, hx, zva_block r hw x⟩

end
end IsaWitness.Std.Cycle.Proof.DcVa
