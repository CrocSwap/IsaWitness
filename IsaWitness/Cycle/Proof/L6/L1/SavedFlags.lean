/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Roots

@[expose] public noncomputable section
open Sail ArmFull
namespace IsaWitness.Std.Exception
set_option autoImplicit false

/-- The four saved condition flags (NZCV in bits 31:28 of SPSR). -/
def savedFlags (x : BitVec 64) : BitVec 4 := x.extractLsb' 28 4

theorem savedFlags_update (x : BitVec 64) (i n : Nat) (y : BitVec n)
    (h : i + n ≤ 28 ∨ 32 ≤ i) :
    savedFlags (Sail.BitVec.updateSubrange' x i n y) = savedFlags x := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have small : 28 + j < 64 := by omega
  unfold Sail.BitVec.updateSubrange'
  simp only [savedFlags, BitVec.getLsbD_extractLsb', hj,
    decide_true, Bool.true_and, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, small]
  by_cases he : 28 + j < i
  · simp [he]
  · have ho : ¬28 + j - i < n := by omega
    simp [he, ho, BitVec.getLsbD_of_ge y _ (by omega : n ≤ 28 + j - i)]

theorem savedFlags_cond (x : BitVec 64) (i n : Nat) (y : BitVec n) (p : Prop) [Decidable p]
    (h : i + n ≤ 28 ∨ 32 ≤ i) :
    savedFlags (if p then Sail.BitVec.updateSubrange' x i n y else x) = savedFlags x := by
  split
  · exact savedFlags_update x i n y h
  · rfl

theorem savedFlags_set (x : BitVec 64) (y : BitVec 4) :
    savedFlags (Sail.BitVec.updateSubrange' x 28 4 y) = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have he : ¬28 + j < 28 := by omega
  have small : 28 + j < 64 := by omega
  unfold Sail.BitVec.updateSubrange'
  simp only [savedFlags, BitVec.getLsbD_extractLsb', hj,
    decide_true, Bool.true_and, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, small,
    Nat.add_sub_cancel_left, he]
  simp [hj, show j < 64 by omega]

end IsaWitness.Std.Exception
