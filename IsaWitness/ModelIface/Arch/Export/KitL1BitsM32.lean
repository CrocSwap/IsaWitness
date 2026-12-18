/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Model

/-!
# `ModelIface.Arch.Export.KitL1BitsM32`: `AddWithCarry` flags at 32 bits (D2309 C3)

The 32-bit twins of `KitL1BitsM.awc64_snd` / `zbit64`, for the 32-bit `subs`/`cmp` words of
`Release.TwoRun.CalleeSummary.DecRef` (C9: a Release module cannot unfold `AddWithCarry`; the sum
`KitL1BitsM.awc32` is restated here privately: C8 bars importing an export module):

* `awc32_snd`: the flags of `AddWithCarry x y c` at 32 bits, in the model's form, over the sum;
* `zbit32`: the model's Z bit (`IsZero r`) at 32 bits is `r == 0`.
-/

@[expose] public section
namespace IsaWitness.ModelIface.KitL1BitsM
open IsaWitness.ModelIface.Model
set_option autoImplicit false

private theorem castWidth_toNat32 {n m : Nat} (x : BitVec n) (h : n = m) :
    (Sail.BitVec.castWidth (m := m) x).toNat = x.toNat := by
  subst h; simp

private theorem awc32' (x y : BitVec 32) (c : BitVec 1) :
    (AddWithCarry x y c).1 = x + y + c.setWidth 32 := by
  simp only [AddWithCarry, ArmFull.Functions.AddWithCarry, ArmFull.Functions.integer_subrange,
    Sail.get_slice_int, Sail.BitVec.length]
  apply BitVec.eq_of_toNat_eq
  rw [castWidth_toNat32 _ (by decide), castWidth_toNat32 _ (by decide)]
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofInt, BitVec.toNat_add, BitVec.toNat_setWidth,
    Int.toNatChecked]
  simp (config := { decide := true })
  omega

/-- `AddWithCarry`'s flags at 32 bits, with the result as the sum `r = x + y + c`: `N` = bit 31
of `r`, `Z` = `r = 0`, `C` = unsigned overflow, `V` = signed overflow (the model's definition). -/
theorem awc32_snd (x y : BitVec 32) (c : BitVec 1) :
    (AddWithCarry x y c).2 =
      BitVec.setWidth 1 (BitVec.join1 [BitVec.access (x + y + c.setWidth 32) 31]) +++
        (if IsZero (x + y + c.setWidth 32) then 1#1 else 0#1) +++
        (if ((x + y + c.setWidth 32).toNat : Int) = (x.toNat : Int) + y.toNat + c.toNat then 0#1
          else 1#1) +++
        (if (x + y + c.setWidth 32).toInt = x.toInt + y.toInt + c.toNat then 0#1 else 1#1) := by
  have h := awc32' x y c
  simp only [AddWithCarry, ArmFull.Functions.AddWithCarry] at h ⊢
  rw [h]
  simp only [beq_iff_eq]
  rfl

/-- The model's Z bit (`IsZero r`) at 32 bits is `r = 0`. -/
theorem zbit32 (r : BitVec 32) :
    (if ArmFull.Functions.IsZero r then 1#1 else 0#1) = BitVec.ofBool (r == 0) := by
  have h0 : BitVec.castWidth (BitVec.zero (BitVec.length r)) = (0 : BitVec 32) := rfl
  simp only [ArmFull.Functions.IsZero, h0]
  by_cases h : r = 0
  · subst h; rfl
  · rw [beq_false_of_ne h]; rfl

end IsaWitness.ModelIface.KitL1BitsM
