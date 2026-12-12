/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveInactiveMask
import IsaWitness.Chip.GB10.SveEmptyMask
import all IsaWitness.Std.Forms.Sve.Mask.Active
import all IsaWitness.Std.Forms.Sve.Mask.Defs

public section
namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions IsaWitness.Std.Forms.Sve
set_option autoImplicit false

private theorem byte_count (p : Nat) : (fdiv_int p (fdiv_int 8 8)).toNat = p := by
  rw [show fdiv_int 8 8 = 1 by decide +kernel]
  simp [fdiv_int]

private theorem access_bit {p : Nat} (m : BitVec p) (i : Nat) (hi : i < p) :
    Sail.BitVec.access m i = BitVec.ofBool m[i] := by
  unfold Sail.BitVec.access
  rw [getElem!_pos m i hi]

private theorem byte_bit {p : Nat} (m : BitVec p) (i : Nat) (hi : i < p)
    (off : Mask.active m 8 i = false) : m[i] = false := by
  have index : Sail.Int.toNatChecked ((i : Int) * (Int.ediv (Sail.Int.toNatChecked 8) 8)) = i := by
    change Sail.Int.toNatChecked ((i : Int) * 1) = i
    simp [Sail.Int.toNatChecked]
  have bit : Mask.atBit m 8 i = BitVec.ofBool m[i] := by
    let pack (x : BitVec 1) := BitVec.setWidth 1 (Sail.BitVec.join1 [x])
    have pack_eq (b : Bool) : pack (BitVec.ofBool b) = BitVec.ofBool b := by cases b <;> rfl
    exact (congrArg pack ((congrArg (Sail.BitVec.access m) index).trans
      (access_bit m i hi))).trans (pack_eq _)
  unfold Mask.active at off
  rw [bit] at off
  cases h : m[i] with
  | false => rfl
  | true => rw [h] at off; contradiction

/-- At byte granularity every bit participates in the predicate scan. -/
theorem ld1b_inactive_mask {p : Nat} (m : BitVec p) :
    Mask.anyActive m 8 = false ↔ m = 0 := by
  constructor
  · intro off
    apply BitVec.eq_of_getElem_eq
    intro i hi
    rw [byte_bit m i hi (sve_inactive_mask m 8 off i (by rw [byte_count]; exact hi))]
    simp
  · rintro rfl
    exact sve_anyActive_zero _ _

end IsaWitness.Chip.GB10
end
