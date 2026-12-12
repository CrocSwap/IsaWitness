/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Whilelo.Loop
import all IsaWitness.Std.Forms.Sve.Whilelo.Loop
import all IsaWitness.Std.Forms.Sve.Fill.Defs
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Forms.Sve
namespace IsaWitness.Chip.GB10.WhileloBits
set_option autoImplicit false
set_option maxHeartbeats 1000000

public theorem put_bit {n : Nat} (a : BitVec n) (b : BitVec 1) (i j : Nat)
    (hj : j < n) :
    (Fill.put i b a).getLsbD j = if j = i then b.getLsbD 0 else a.getLsbD j := by
  have aux (hi lo : Nat) (hh : hi = i) (hl : lo = i) :
      Sail.BitVec.castWidth (Sail.BitVec.updateSubrange a hi lo (Sail.BitVec.castWidth b)) =
        Sail.BitVec.updateSubrange' a i 1 b := by
    subst hi lo
    unfold Sail.BitVec.updateSubrange
    generalize heq : i - i + 1 = len
    have hl : len = 1 := by omega
    clear heq
    subst len
    simp [Sail.BitVec.castWidth]
  unfold Fill.put
  rw [aux _ _ (by simp [Sail.Int.toNatChecked]) (by simp [Sail.Int.toNatChecked])]
  unfold Sail.BitVec.updateSubrange'
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes,hj,decide_true,Bool.true_and]
  rcases Nat.lt_trichotomy j i with h | rfl | h
  · simp [h,Nat.ne_of_lt h]
  · simp [Nat.zero_lt_of_lt hj]
  · have hb : b.getLsbD (j - i) = false := by
      apply BitVec.getLsbD_of_ge; omega
    simp [hb,show ¬ j - i < 1 by omega,Nat.ne_of_gt h]
end IsaWitness.Chip.GB10.WhileloBits
