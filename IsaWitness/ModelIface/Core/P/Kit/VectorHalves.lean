/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Kit.VectorHalves.Defs
import IsaWitness.ModelIface.Core.P.Kit.VectorHalves.Defs
public import IsaWitness.ModelIface.Core.P.Kit.VectorLanes

@[expose] public noncomputable section

open Sail
set_option autoImplicit false

namespace IsaWitness.Std.VectorHalves

-- CORE: bit projection through an arbitrary replacement range.
theorem getWrite {n w : Nat} (old : BitVec w) (value : BitVec n) (lo i : Nat)
    (hi : i < w) :
    (Sail.BitVec.updateSubrange' old lo n value).getLsbD i =
      if lo ≤ i ∧ i < lo + n then value.getLsbD (i - lo) else old.getLsbD i := by
  simp only [Sail.BitVec.updateSubrange', BitVec.zeroExtend, BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes,
    hi, decide_true, Bool.true_and]
  by_cases below : i < lo
  · have h : ¬ lo ≤ i := by omega
    simp [below, h]
  by_cases inRange : i < lo + n
  · have lower : lo ≤ i := by omega
    have withinValue : i - lo < n := by omega
    have withinReg : i - lo < w := by omega
    simp [below, inRange, lower, withinValue, withinReg]
  · have h : ¬ i - lo < n := by omega
    have bitFalse : value.getLsbD (i - lo) = false := by
      rw [BitVec.getLsbD_eq_getMsbD]
      simp [h]
    simp [below, inRange, h, bitFalse]

theorem lo_write (old : BitVec 128) (value : BitVec 64) : lo (setLo old value) = value := by
  apply BitVec.eq_of_getLsbD_eq
  intro i within
  have hr : i < 128 := by omega
  have hc : 0 ≤ i ∧ i < 0 + 64 := by omega
  change (BitVec.extractLsb' 0 64 (Sail.BitVec.updateSubrange' old 0 64 value)).getLsbD i = _
  simp only [BitVec.getLsbD_extractLsb', within, decide_true, Bool.true_and, Nat.zero_add,
    getWrite _ _ _ _ hr, hc, and_true, ite_true, Nat.sub_zero]

theorem hi_write (old : BitVec 128) (value : BitVec 64) : hi (setHi old value) = value := by
  apply BitVec.eq_of_getLsbD_eq
  intro i within
  have hr : 64 + i < 128 := by omega
  have hc : 64 ≤ 64 + i ∧ 64 + i < 64 + 64 := by omega
  change (BitVec.extractLsb' 64 64 (Sail.BitVec.updateSubrange' old 64 64 value)).getLsbD i = _
  simp only [BitVec.getLsbD_extractLsb', within, decide_true, Bool.true_and, getWrite _ _ _ _ hr,
    hc, and_true, ite_true, Nat.add_sub_cancel_left]

theorem high_last (old : BitVec 128) (a b : BitVec 64) : setHi (setHi old a) b = setHi old b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  change (Sail.BitVec.updateSubrange' (Sail.BitVec.updateSubrange' old 64 64 a) 64 64 b).getLsbD i =
      _
  change _ = (Sail.BitVec.updateSubrange' old 64 64 b).getLsbD i
  simp only [getWrite _ _ _ _ bound]
  split <;> simp_all

theorem low_last (old : BitVec 128) (a b : BitVec 64) : setLo (setLo old a) b = setLo old b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  change (Sail.BitVec.updateSubrange' (Sail.BitVec.updateSubrange' old 0 64 a) 0 64 b).getLsbD i = _
  change _ = (Sail.BitVec.updateSubrange' old 0 64 b).getLsbD i
  simp only [getWrite _ _ _ _ bound]
  split <;> simp_all

theorem low_high (old : BitVec 128) (a b : BitVec 64) : setHi (setLo old a) b = b +++ a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  have appendLsb : (BitVec.append b a).getLsbD i =
      if i < 64 then a.getLsbD i else b.getLsbD (i - 64) := BitVec.getLsbD_append
  change (Sail.BitVec.updateSubrange' (Sail.BitVec.updateSubrange' old 0 64 a) 64 64 b).getLsbD i =
    (BitVec.append b a).getLsbD i
  simp only [getWrite _ _ _ _ bound, appendLsb]
  by_cases within : i < 64
  · simp only [ite_eq_left within, ite_eq_left (show 0 ≤ i ∧ i < 0 + 64 by omega),
      ite_eq_right (show ¬ (64 ≤ i ∧ i < 64 + 64) by omega), Nat.sub_zero]
  · simp only [ite_eq_right within, ite_eq_left (show 64 ≤ i ∧ i < 64 + 64 by omega)]

theorem high_low (old : BitVec 128) (a b : BitVec 64) : setLo (setHi old b) a = b +++ a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  have appendLsb : (BitVec.append b a).getLsbD i =
      if i < 64 then a.getLsbD i else b.getLsbD (i - 64) := BitVec.getLsbD_append
  change (Sail.BitVec.updateSubrange' (Sail.BitVec.updateSubrange' old 64 64 b) 0 64 a).getLsbD i =
    (BitVec.append b a).getLsbD i
  simp only [getWrite _ _ _ _ bound, appendLsb]
  by_cases within : i < 64
  · simp only [ite_eq_left within, ite_eq_left (show 0 ≤ i ∧ i < 0 + 64 by omega), Nat.sub_zero]
  · simp only [ite_eq_right within, ite_eq_right (show ¬ (0 ≤ i ∧ i < 0 + 64) by omega),
      ite_eq_left (show 64 ≤ i ∧ i < 64 + 64 by omega)]

end IsaWitness.Std.VectorHalves
