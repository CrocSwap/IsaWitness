/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveByteNoDup
public section
namespace IsaWitness.Chip.GB10
set_option autoImplicit false

/-- Subtracting the first possible address in 64 bits recovers exactly
the completed lane indices, including when a later address wraps. -/
theorem sve_recover_lanes (base : BitVec 64) (off : Int) {wr : Bool}
    {done : List Nat} {rows : List (Option Nat × Nat × Bool)}
    (small : ∀ i ∈ done, i < 256)
    (trace : rows = done.map fun i : Nat =>
      (some (Sail.BitVec.addInt base ((off + i) * 1)).toNat,1,wr)) :
    (rows.map fun row =>
      (BitVec.ofNat 64 (row.1.getD 0) - Sail.BitVec.addInt base off).toNat) = done := by
  rw [trace,List.map_map]
  conv => rhs; rw [← List.map_id done]
  apply List.map_congr_left
  intro i hi
  have bound := small i hi
  have n : (BitVec.ofInt 64 i).toNat = i := by
    rw [BitVec.toNat_ofInt,Int.emod_eq_of_lt (by omega) (by exact_mod_cast (show i < 2 ^ 64 by omega))]
    rfl
  change (BitVec.ofNat 64 (Sail.BitVec.addInt base ((off + i) * 1)).toNat -
    Sail.BitVec.addInt base off).toNat = i
  rw [BitVec.ofNat_toNat,Int.mul_one]
  simp only [Sail.BitVec.addInt,BitVec.ofInt_add,← BitVec.add_assoc,BitVec.setWidth_eq]
  rw [BitVec.add_comm _ (BitVec.ofInt 64 i),BitVec.add_sub_cancel,n]

end IsaWitness.Chip.GB10
end
