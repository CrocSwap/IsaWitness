/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveByteNoDup
namespace IsaWitness.Chip.GB10
set_option autoImplicit false

/-- The next enabled address is strictly ahead of every completed one
in the 64-bit address space, even if the sequence crosses zero. -/
public theorem sve_next_distance (base : BitVec 64) (off : Int) {wr : Bool}
    {n j : Nat} {active : Nat → Bool} {done : List Nat}
    {rows : List (Option Nat × Nat × Bool)}
    (limit : n ≤ 16)
    (pre : done <+: (List.range' 0 n).filter active)
    (trace : rows = done.map fun i : Nat =>
      (some (Sail.BitVec.addInt base ((off + i) * 1)).toNat,1,wr))
    (nextLane : ((List.range' 0 n).filter active)[rows.length]? = some j) :
    ∀ row ∈ rows,
      let d := (Sail.BitVec.addInt base ((off + j) * 1) - BitVec.ofNat 64 (row.1.getD 0)).toNat
      0 < d ∧ d ≤ 15 := by
  rw [trace,List.length_map] at nextLane
  obtain ⟨hj,atJ⟩ := List.getElem?_eq_some_iff.mp nextLane
  let enabled := (List.range' 0 n).filter active
  have cut : enabled = done ++ j :: enabled.drop (done.length + 1) := by
    have h := List.take_append_drop done.length enabled
    rw [List.drop_eq_getElem_cons hj,atJ,← List.prefix_iff_eq_take.mp pre] at h
    exact h.symm
  have increasing := sve_byte_order n active
  change enabled.Pairwise (· < ·) at increasing
  rw [cut,List.pairwise_append] at increasing
  have mem : j ∈ enabled := by rw [cut]; simp
  obtain ⟨k,hk,e⟩ := List.mem_range'.mp (List.mem_filter.mp mem).1
  have bound : j < 16 := by omega
  intro row h
  rw [trace] at h
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  have lt : i < j := increasing.2.2 i hi j (List.mem_cons_self ..)
  have eq : (j : Int) = i + ((j - i : Nat) : Int) := by omega
  have small : (BitVec.ofInt 64 (j - i : Nat)).toNat = j - i := by
    rw [BitVec.toNat_ofInt,Int.emod_eq_of_lt (by omega) (by exact_mod_cast (show j - i < 2 ^ 64 by omega))]
    rfl
  have diff : (Sail.BitVec.addInt base ((off + j) * 1) -
      Sail.BitVec.addInt base ((off + i) * 1)).toNat = j - i := by
    simp only [Int.mul_one,Sail.BitVec.addInt,BitVec.ofInt_add,← BitVec.add_assoc]
    rw [eq,BitVec.ofInt_add,← BitVec.add_assoc,BitVec.add_comm _ (BitVec.ofInt 64 (j - i : Nat)),
      BitVec.add_sub_cancel,small]
  dsimp only [Option.getD]
  rw [BitVec.ofNat_toNat,BitVec.setWidth_eq,diff]
  omega

end IsaWitness.Chip.GB10
