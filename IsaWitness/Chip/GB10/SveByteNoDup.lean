/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Ld1bBi.Body
public section
namespace IsaWitness.Chip.GB10
set_option autoImplicit false

private theorem distinct (base : BitVec 64) (offset : Int) (i j : Nat)
    (lt : i < j) (bound : j < 256) :
    (Sail.BitVec.addInt base ((offset + i) * 1)).toNat ≠
    (Sail.BitVec.addInt base ((offset + j) * 1)).toNat := by
  have small (x : Nat) (hx : x < 256) : (BitVec.ofInt 64 x).toNat = x := by
    rw [BitVec.toNat_ofInt,Int.emod_eq_of_lt (by omega) (by exact_mod_cast (show x < 2 ^ 64 by omega))]
    rfl
  simp only [Int.mul_one,Sail.BitVec.addInt,BitVec.ofInt_add,← BitVec.add_assoc,BitVec.toNat_add,
    small i (by omega),small j bound]
  omega

/-- Active lane indices increase strictly even when their addresses wrap. -/
theorem sve_byte_order (n : Nat) (active : Nat → Bool) :
    ((List.range' 0 n).filter active).Pairwise (· < ·) :=
  (List.pairwise_lt_range' 1).filter active

theorem sve_byte_nodup (base : BitVec 64) (offset : Int) (n : Nat)
    (active : Nat → Bool) (bound : n ≤ 256) :
    (((List.range' 0 n).filter active).map fun i : Nat =>
      (Sail.BitVec.addInt base ((offset + i) * 1)).toNat).Nodup := by
  apply List.pairwise_map.mpr
  refine (sve_byte_order n active).imp_of_mem ?_
  intro i j _ hj lt
  obtain ⟨k,hk,e⟩ := List.mem_range'.mp (List.mem_filter.mp hj).1
  exact distinct base offset i j lt (by omega)

theorem sve_byte_rows_nodup (base : BitVec 64) (offset : Int) (n : Nat)
    (active : Nat → Bool) (bound : n ≤ 256) (wr : Bool) :
    (((List.range' 0 n).filter active).map fun i : Nat =>
      (some (Sail.BitVec.addInt base ((offset + i) * 1)).toNat, 1, wr)).Nodup := by
  apply List.pairwise_map.mpr
  have unique := List.pairwise_map.mp (sve_byte_nodup base offset n active bound)
  exact unique.imp fun neq eq => neq (Option.some.inj (congrArg Prod.fst eq))

end IsaWitness.Chip.GB10
end
