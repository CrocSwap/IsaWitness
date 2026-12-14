/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.Interface.SveV1.P.Whilelo
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
namespace IsaWitness.Std.SveV1.Whilelo
set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem put_bit {n : Nat} (a : BitVec n) (b : BitVec 1) (i j : Nat)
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

private theorem compareLoop {n r : Nat} (rhs : BitVec r) (k i : Nat) (lim : i + k = n)
    (last : Bool) (lhs : BitVec r) (a b : BitVec n)
    (eq : ∀ j < i, a.getLsbD j = b.getLsbD j) :
    ((List.range' i k).foldl (fun v j => step 1 rhs j v) (last, lhs, a)).2.2 =
      ((List.range' i k).foldl (fun v j => step 1 rhs j v) (last, lhs, b)).2.2 := by
  induction k generalizing i last lhs a b with
  | zero =>
    rw [List.range'_zero, List.foldl_nil, List.foldl_nil]
    exact BitVec.eq_of_getLsbD_eq (fun j h => eq j (by omega))
  | succ k ih =>
    rw [List.range'_succ, List.foldl_cons, List.foldl_cons]
    unfold step
    refine ih (i+1) (by omega) _ _ _ _ ?_
    intro j hj
    rw [put_bit _ _ _ _ (by omega), put_bit _ _ _ _ (by omega)]
    split
    · rfl
    · exact eq j (by omega)

/-- Byte WHILELO overwrites every predicate bit below the active vector length. -/
public theorem compareSeed {n r : Nat} (lhs rhs : BitVec r) (init : BitVec n) :
    generate n 1 lhs rhs init = generate n 1 lhs rhs (0 : BitVec n) :=
  compareLoop rhs n 0 (Nat.zero_add _) true lhs init 0 (by intro j h; omega)

end IsaWitness.Std.SveV1.Whilelo
