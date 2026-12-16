/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Model

/-!
# `ModelIface.Arch.Export.KitL1BitsM`: model bit facts for kit lane L1 (Doug D1999, P5)

For `Release.Export.KitL1Bits` (C9: a Release module cannot unfold model declarations):

* `awc32`: the result of `AddWithCarry x y c` at 32 bits is `x + y + c` (`SvebCardVal.awc64` is
  the 64-bit one, restated here privately: C8 bars importing an export module); `awc64_snd`: its
  flags at 64 bits, in the model's form, over the sum;
* `nbit64`: the model's N bit (`join1 [access r 63]`) is `r.msb`; `zbit64`: its Z bit (`IsZero r`)
  is `r == 0`;
* `addInt_one`: `addInt v 1 = v + 1`; `zeroExtend32_lt`: a zero-extended word is below `2 ^ 32`.
-/

@[expose] public section
namespace IsaWitness.ModelIface.KitL1BitsM
open IsaWitness.ModelIface.Model
set_option autoImplicit false

private theorem castWidth_toNat' {n m : Nat} (x : BitVec n) (h : n = m) :
    (Sail.BitVec.castWidth (m := m) x).toNat = x.toNat := by
  subst h; simp

/-- `AddWithCarry`'s sum at 32 bits. -/
theorem awc32 (x y : BitVec 32) (c : BitVec 1) :
    (AddWithCarry x y c).1 = x + y + c.setWidth 32 := by
  simp only [AddWithCarry, ArmFull.Functions.AddWithCarry, ArmFull.Functions.integer_subrange,
    Sail.get_slice_int, Sail.BitVec.length]
  apply BitVec.eq_of_toNat_eq
  rw [castWidth_toNat' _ (by decide), castWidth_toNat' _ (by decide)]
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofInt, BitVec.toNat_add, BitVec.toNat_setWidth,
    Int.toNatChecked]
  simp (config := { decide := true })
  omega

private theorem awc64' (x y : BitVec 64) (c : BitVec 1) :
    (AddWithCarry x y c).1 = x + y + c.setWidth 64 := by
  simp only [AddWithCarry, ArmFull.Functions.AddWithCarry, ArmFull.Functions.integer_subrange,
    Sail.get_slice_int, Sail.BitVec.length]
  apply BitVec.eq_of_toNat_eq
  rw [castWidth_toNat' _ (by decide), castWidth_toNat' _ (by decide)]
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofInt, BitVec.toNat_add, BitVec.toNat_setWidth,
    Int.toNatChecked]
  simp (config := { decide := true })
  omega

/-- `AddWithCarry`'s flags at 64 bits, with the result as the sum `r = x + y + c`: `N` = bit 63
of `r`, `Z` = `r = 0`, `C` = unsigned overflow, `V` = signed overflow (the model's definition). -/
theorem awc64_snd (x y : BitVec 64) (c : BitVec 1) :
    (AddWithCarry x y c).2 =
      BitVec.setWidth 1 (BitVec.join1 [BitVec.access (x + y + c.setWidth 64) 63]) +++
        (if IsZero (x + y + c.setWidth 64) then 1#1 else 0#1) +++
        (if ((x + y + c.setWidth 64).toNat : Int) = (x.toNat : Int) + y.toNat + c.toNat then 0#1
          else 1#1) +++
        (if (x + y + c.setWidth 64).toInt = x.toInt + y.toInt + c.toNat then 0#1 else 1#1) := by
  have h := awc64' x y c
  simp only [AddWithCarry, ArmFull.Functions.AddWithCarry] at h ⊢
  rw [h]
  simp only [beq_iff_eq]
  rfl

/-- The model's N bit (`join1 [access r 63]`) is `r`'s sign bit. -/
theorem nbit64 (r : BitVec 64) :
    BitVec.setWidth 1 (BitVec.join1 [BitVec.access r 63]) = BitVec.ofBool r.msb := by
  simp only [BitVec.join1, BitVec.access, BitVec.msb, BitVec.getMsbD]
  rw [getElem!_pos r 63 (by decide)]
  simp
  cases r[63] <;> rfl

/-- The model's Z bit (`IsZero r`) is `r = 0`. -/
theorem zbit64 (r : BitVec 64) :
    (if ArmFull.Functions.IsZero r then 1#1 else 0#1) = BitVec.ofBool (r == 0) := by
  have h0 : BitVec.castWidth (BitVec.zero (BitVec.length r)) = (0 : BitVec 64) := rfl
  simp only [ArmFull.Functions.IsZero, h0]
  by_cases h : r = 0
  · subst h; rfl
  · rw [beq_false_of_ne h]; rfl

/-- A zero-extended word has its upper 32 bits clear. -/
theorem zeroExtend32_lt (v : BitVec 32) : (Sail.BitVec.zeroExtend v 64).toNat < 2 ^ 32 := by
  have := v.isLt
  simp [Sail.BitVec.zeroExtend]
  omega

/-- `addInt v 1` is `v + 1`. -/
theorem addInt_one {n : Nat} (v : BitVec n) : Sail.BitVec.addInt v 1 = v + 1 := by
  simp [Sail.BitVec.addInt]

end IsaWitness.ModelIface.KitL1BitsM
