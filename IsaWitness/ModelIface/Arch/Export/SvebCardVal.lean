/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Model

/-!
# `ModelIface.Arch.Export.SvebCardVal`: model value facts for straight-line cards (D1743 B2b)

Five facts about model functions, at 64 bits, for `Release.Export.SvebCardKit` (C9: a Release
module cannot unfold model declarations):

* `awc64`: the result of `AddWithCarry x y c` is `x + y + c`.
* `ror63`: `ROR v 63` is `v >>> 63 ||| v <<< 1`.
* `zeroExtend64`: `zeroExtend` to the same width is the identity.
* `zeroExtend_low55`: below `2 ^ 55`, `zeroExtend (extractLsb v 55 0) 64` is `v`; `access55`:
  bit 55 of such a `v` is clear.
-/

@[expose] public section
namespace IsaWitness.ModelIface.SvebCardVal
open IsaWitness.ModelIface.Model
set_option autoImplicit false

private theorem castWidth_toNat {n m : Nat} (x : BitVec n) (h : n = m) :
    (Sail.BitVec.castWidth (m := m) x).toNat = x.toNat := by subst h; simp

theorem awc64 (x y : BitVec 64) (c : BitVec 1) :
    (AddWithCarry x y c).1 = x + y + c.setWidth 64 := by
  simp only [AddWithCarry, ArmFull.Functions.AddWithCarry, ArmFull.Functions.integer_subrange,
    Sail.get_slice_int, Sail.BitVec.length]
  apply BitVec.eq_of_toNat_eq
  rw [castWidth_toNat _ (by decide), castWidth_toNat _ (by decide)]
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofInt, BitVec.toNat_add, BitVec.toNat_setWidth,
    Int.toNatChecked]
  simp (config := { decide := true })
  omega

theorem ror63 (v : BitVec 64) : ROR v 63 = v >>> 63 ||| v <<< (1 : Nat) := by
  simp only [ROR, ArmFull.Functions.ROR, Sail.BitVec.length, Sail.BitVec.castWidth_eq]
  have h1 : (63 == 0) = false := rfl
  have h2 : Nat.mod 63 64 = 63 := rfl
  simp only [h1, h2, Bool.false_eq_true, ite_false]
  rfl

theorem zeroExtend64 (y : BitVec 64) : Sail.BitVec.zeroExtend y 64 = y := by
  apply BitVec.eq_of_toNat_eq; simp [Sail.BitVec.zeroExtend]

theorem zeroExtend_low55 (v : BitVec 64) (h : v.toNat < 2 ^ 55) :
    Sail.BitVec.zeroExtend (Sail.BitVec.extractLsb v 55 0) 64 = v := by
  apply BitVec.eq_of_toNat_eq
  simp [Sail.BitVec.zeroExtend, Sail.BitVec.extractLsb]
  omega

theorem access55 (v : BitVec 64) (h : v.toNat < 2 ^ 55) : BitVec.access v 55 = 0#1 := by
  have h55 : v[55]! = false := by
    rw [getElem!_pos v 55 (by omega)]
    simp only [BitVec.getElem_eq_testBit_toNat]
    exact Nat.testBit_lt_two_pow h
  unfold BitVec.access; rw [h55]; rfl

end IsaWitness.ModelIface.SvebCardVal
