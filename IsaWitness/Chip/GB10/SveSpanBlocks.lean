/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveByteNoDup
public section
namespace IsaWitness.Chip.GB10
set_option autoImplicit false

/-- Every byte of a 16-byte span falls in the starting block or its
modular successor. This includes the final block of the address space. -/
theorem sve_span_blocks (start : BitVec 64) {i : Nat} (hi : i < 16)
    (size count : Nat) (large : 16 ≤ size) (cover : size * count = 2 ^ 64) :
    let block := (start + BitVec.ofInt 64 i).toNat / size
    block = start.toNat / size ∨ block = (start.toNat / size + 1) % count := by
  have small : (BitVec.ofInt 64 i).toNat = i := by
    rw [BitVec.toNat_ofInt,Int.emod_eq_of_lt (by omega) (by exact_mod_cast (show i < 2 ^ 64 by omega))]
    rfl
  have pos : 0 < size := by omega
  have bound : start.toNat / size < count := by
    rw [Nat.div_lt_iff_lt_mul pos,Nat.mul_comm,cover]
    exact start.isLt
  have lo : start.toNat / size ≤ (start.toNat + i) / size := Nat.div_le_div_right (Nat.le_add_right _ _)
  have upper : (start.toNat + i) / size < start.toNat / size + 2 := by
    rw [Nat.div_lt_iff_lt_mul pos,Nat.add_mul,Nat.mul_comm (start.toNat / size)]
    have h := Nat.mod_add_div start.toNat size
    have m := Nat.mod_lt start.toNat pos
    omega
  dsimp only
  rw [BitVec.toNat_add,small,← cover,Nat.mod_mul_right_div_self]
  rcases (show (start.toNat + i) / size = start.toNat / size ∨
      (start.toNat + i) / size = start.toNat / size + 1 by omega) with h | h
  · exact .inl (by rw [h,Nat.mod_eq_of_lt bound])
  · exact .inr (by rw [h])

end IsaWitness.Chip.GB10
end
