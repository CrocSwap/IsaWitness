/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Core.Export.SailLib
public import IsaWitness.Release.Export.FpValueNormalize

/-! The model converts a rounded significand and exponent into the bits of a double.
These lemmas cover carries and overflow for ties to even with FPCR = 0. FPSR may change. -/
@[expose] public section
namespace IsaWitness.Release.Export.FpValue
set_option autoImplicit false

open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.ScalarFP
theorem double_fractionBits : ((Format.double.fractionBits : Nat) : Int) = 52 := rfl
section generic
open ArmFull
variable {real : Type} [Sail.SailReal real]
theorem real_half : (1 / 2 : real) = Sail.SailReal.mul (Sail.SailReal.ofInt 1) (Sail.SailReal.inv (Sail.SailReal.ofInt 2)) := rfl
theorem real_two : (2 : real) = Sail.SailReal.ofInt 2 := rfl
theorem real_zero : (0 : real) = Sail.SailReal.ofInt 0 := rfl
theorem real_bne (a b : real) : (a != b) = !(Sail.SailReal.beq a b) := rfl
end generic

theorem lowbit (z : Int) :
    (BitVec.setWidth 1 (Sail.BitVec.join1 [ArmFull.Functions.integer_access z 0]) == 1#1)
      = decide (z % 2 = 1) := by
  have access : ArmFull.Functions.integer_access z 0 =
      BitVec.ofBool ((BitVec.extractLsb' 0 1 (BitVec.ofInt 2 z)).getLsbD 0) := rfl
  have bit : (BitVec.extractLsb' 0 1 (BitVec.ofInt 2 z)).getLsbD 0 = decide (z % 2 = 1) := by
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD, BitVec.toNat_ofInt, Nat.testBit_zero]
    have parity : ((z % (2 ^ 2 : Nat)).toNat % 2 = 1) ↔ z % 2 = 1 := by omega
    simp only [parity, Nat.zero_lt_one, decide_true, Bool.true_and]
  rw [access, bit]
  refine (congrArg (· == 1#1) (join1_ofBool (decide (z % 2 = 1)))).trans ?_
  cases decide (z % 2 = 1) <;> rfl

theorem subrange_nat (w : Nat) (hw : 0 < w) (z : Int) (hz : 0 ≤ z) :
    (ArmFull.Functions.integer_subrange z ((w : Int) - 1) 0).toNat = z.toNat % 2 ^ w := by
  obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hz
  change (let len := Sail.Int.toNatChecked ((w : Int) - 1 - 0 + 1)
          (Sail.BitVec.castWidth (BitVec.extractLsb' 0 len (BitVec.ofInt (0 + len + 1) i)) : BitVec len).toNat) = _
  rw [IsaWitness.ModelIface.Core.Export.sailLibLaws.toNatChecked_of_nonneg _ (by omega)]
  have width : ((w : Int) - 1 - 0 + 1).toNat = w := by omega
  simp only [width, IsaWitness.ModelIface.Core.Export.sailLibLaws.castWidth_eq,
    BitVec.extractLsb'_toNat, BitVec.toNat_ofInt, Nat.shiftRight_zero, Nat.zero_add]
  have e : ((i : Int) % ((2 ^ (w + 1) : Nat) : Int)).toNat = i % 2 ^ (w + 1) := by
    rw [← Int.natCast_emod, Int.toNat_natCast]
  rw [e, Int.toNat_natCast]
  exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))

theorem append_toNat {n m : Nat} (x : BitVec n) (y : BitVec m) :
    (x +++ y).toNat = x.toNat * 2 ^ m + y.toNat := by
  have h := Nat.two_pow_add_eq_or_of_lt (i := m) (b := y.toNat) y.isLt x.toNat
  rw [BitVec.toNat_append, Nat.shiftLeft_eq, Nat.mul_comm, ← h]
theorem castWidth_toNat {n m : Nat} (h : n = m) (x : BitVec n) :
    (Sail.BitVec.castWidth x : BitVec m).toNat = x.toNat := by
  subst h
  rw [IsaWitness.ModelIface.Core.Export.sailLibLaws.castWidth_eq]

/-- The exponent field and significand encode the magnitude `m`. -/
def DoubleFields (m : Nat) (p : Int × Int) : Prop :=
  0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 * 2 ^ 52 + p.2 % 2 ^ 52 = m

theorem fdiv_two (z : Int) (h : 0 ≤ z) : ArmFull.Functions.fdiv_int z 2 = z / 2 := by
  change (if (decide (z < 0) && decide ((2 : Int) > 0)) = true then (z + 1).tdiv 2 - 1
    else if (decide (z > 0) && decide ((2 : Int) < 0)) = true then (z - 1).tdiv 2 - 1
    else z.tdiv 2) = _
  have a : ¬ ((decide (z < 0) && decide ((2 : Int) > 0)) = true) := by simp; omega
  have b : ¬ ((decide (z > 0) && decide ((2 : Int) < 0)) = true) := by simp
  rw [ite_eq_right a, ite_eq_right b, Int.tdiv_eq_ediv_of_nonneg h]

/-- Attach the sign after capping the code at infinity. -/
def pack64 (neg : Bool) (m : Nat) : BitVec 64 :=
  BitVec.ofBool neg +++ BitVec.ofNat 63 (min m 0x7FF0000000000000)

theorem pack64_toNat (b : Bool) (m : Nat) :
    (pack64 b m).toNat = b.toNat * 2 ^ 63 + min m 0x7FF0000000000000 := by
  unfold pack64
  rw [append_toNat, BitVec.toNat_ofBool, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem sign_ite (x : Rat) (d) :
    @ite _ (Sail.SailReal.lt x (Sail.SailReal.ofInt 0) = true) d 1#1 0#1 = BitVec.ofBool (decide (x < 0)) := by
  change @ite _ (decide (x < 0) = true) d 1#1 0#1 = _
  split <;> rename_i h <;> simp [h]

/-- The model builds the result from its fields. -/
theorem pack_finite {m w : Nat} (x : Rat) (d) (p : Int × Int) (g : DoubleFields m p) (C : Int) (hC : C = 2047)
    (h : ¬ decide (p.1 ≥ C) = true) (hw : w = 0) (z : BitVec w) (R : BitVec 64)
    (hR : pack64 (decide (x < 0)) m = R) :
    Sail.BitVec.castWidth
      (@ite _ (Sail.SailReal.lt x (Sail.SailReal.ofInt 0) = true) d 1#1 0#1 ++
        ArmFull.Functions.integer_subrange p.1 (((Format.double.exponentBits : Nat) : Int) - 1) 0 ++
        ArmFull.Functions.integer_subrange p.2 (((Format.double.fractionBits : Nat) : Int) - 1) 0 ++ z) = R := by
  subst hR hC hw
  obtain ⟨g1, g2, g3⟩ := g
  have h' : p.1 < 2047 := by simpa using h
  apply BitVec.eq_of_toNat_eq
  rw [castWidth_toNat (by rfl), append_toNat, append_toNat, append_toNat, sign_ite,
    subrange_nat _ (by decide) _ g1, subrange_nat _ (by decide) _ g2, pack64_toNat, BitVec.toNat_ofBool,
    show z.toNat = 0 by omega, show Format.double.exponentBits = 11 from rfl,
    show Format.double.fractionBits = 52 from rfl]
  have expWidth : Sail.Int.toNatChecked (((11 : Nat) : Int) - 1 - 0 + 1) = 11 := rfl
  have fracWidth : Sail.Int.toNatChecked (((52 : Nat) : Int) - 1 - 0 + 1) = 52 := rfl
  rw [expWidth, fracWidth]
  omega

theorem pack_overflow {m : Nat} (x : Rat) (d) (p : Int × Int) (g : DoubleFields m p) (C : Int) (hC : C = 2047)
    (h : decide (p.1 ≥ C) = true) (R : BitVec 64) (hR : pack64 (decide (x < 0)) m = R) :
    Sail.BitVec.castWidth (infinity Format.double
      (@ite _ (Sail.SailReal.lt x (Sail.SailReal.ofInt 0) = true) d 1#1 0#1)) = R := by
  subst hR hC
  obtain ⟨g1, g2, g3⟩ := g
  have h' : 2047 ≤ p.1 := by simpa using h
  have : pack64 (decide (x < 0)) m = pack64 (decide (x < 0)) 0x7FF0000000000000 := by
    unfold pack64; rw [show min m 0x7FF0000000000000 = 0x7FF0000000000000 by omega]; rfl
  rw [sign_ite, this]
  cases decide (x < 0) <;> rfl

theorem model_above_half (z : Rat) (q : Nat) :
    Sail.SailReal.lt (Sail.SailReal.mul (Sail.SailReal.ofInt 1) (Sail.SailReal.inv (Sail.SailReal.ofInt 2)))
      (Sail.SailReal.add z (Sail.SailReal.neg (Sail.SailReal.ofInt (q : Int)))) =
      decide ((2 : Rat)⁻¹ < remainderOf z q) := by
  change decide (((1 : Int) : Rat) * ((2 : Int) : Rat)⁻¹ < remainderOf z q) = _
  rw [show ((1 : Int) : Rat) * ((2 : Int) : Rat)⁻¹ = (2 : Rat)⁻¹ from Rat.one_mul _]

theorem model_at_half (z : Rat) (q : Nat) :
    Sail.SailReal.beq (Sail.SailReal.add z (Sail.SailReal.neg (Sail.SailReal.ofInt (q : Int))))
      (Sail.SailReal.mul (Sail.SailReal.ofInt 1) (Sail.SailReal.inv (Sail.SailReal.ofInt 2))) =
      decide (remainderOf z q = (2 : Rat)⁻¹) := by
  change decide (remainderOf z q = ((1 : Int) : Rat) * ((2 : Int) : Rat)⁻¹) = _
  rw [show ((1 : Int) : Rat) * ((2 : Int) : Rat)⁻¹ = (2 : Rat)⁻¹ from Rat.one_mul _]

/-- A carry into either the exponent or the implicit bit preserves the rounded code. -/
theorem carry64 (e : Int) (q : Nat) (r : Rat)
    (sm : q < 2^52 ↔ e < Format.double.minimumExponent) (hi : q < 2^53)
    (A B : Int) (hA : A = 2 ^ 53) (hB : B = 2 ^ 52) (d1 d2 d3 d4 d5 d6 d7) :
    DoubleFields (rounded BinaryFormat.double (exponentShift e Format.double.minimumExponent) q r)
      (@ite _ ((decide ((2 : Rat)⁻¹ < r) || decide (r = (2 : Rat)⁻¹) &&
        decide ((q : Int) % 2 = 1)) = true) d1
      ((@ite _ (((q : Int) + 1 == A) = true) d2
          ((@ite Int (((q : Int) + 1 == B) = true) d3 1
              (max (e - Format.double.minimumExponent + 1) 0)) + 1,
            ArmFull.Functions.fdiv_int ((q : Int) + 1) 2)
          (@ite Int (((q : Int) + 1 == B) = true) d4 1
              (max (e - Format.double.minimumExponent + 1) 0),
            (q : Int) + 1)).fst,
        (@ite _ (((q : Int) + 1 == A) = true) d5
          ((@ite Int (((q : Int) + 1 == B) = true) d6 1
              (max (e - Format.double.minimumExponent + 1) 0)) + 1,
            ArmFull.Functions.fdiv_int ((q : Int) + 1) 2)
          (@ite Int (((q : Int) + 1 == B) = true) d7 1
              (max (e - Format.double.minimumExponent + 1) 0),
            (q : Int) + 1)).snd)
      (max (e - Format.double.minimumExponent + 1) 0, (q : Int))) := by
  subst hA hB
  unfold rounded exponentShift
  change DoubleFields ((e-Format.double.minimumExponent).toNat * 2^52 + _) _
  by_cases upper : (decide ((2 : Rat)⁻¹ < r) || decide (r = (2 : Rat)⁻¹) && decide ((q : Int) % 2 = 1)) = true
  · have upper' : increment q r := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_iff] at upper
      unfold increment
      rcases upper with h|⟨h,p⟩
      · exact Or.inl h
      · exact Or.inr ⟨h, by omega⟩
    rw [ite_eq_left upper, ite_eq_left upper']
    by_cases a : ((q : Int) + 1 == 2 ^ 53) = true
    · have a' := beq_iff_eq.mp a
      have b : ¬ ((q : Int) + 1 == 2 ^ 52) = true := by rw [beq_iff_eq]; omega
      rw [ite_eq_left a, ite_eq_left a, ite_eq_right b, fdiv_two _ (by omega)]
      refine ⟨?_, ?_, ?_⟩ <;> simp only <;> omega
    · have a' : ¬ (q : Int) + 1 = 2 ^ 53 := fun h => a (beq_iff_eq.mpr h)
      rw [ite_eq_right a, ite_eq_right a]
      by_cases b : ((q : Int) + 1 == 2 ^ 52) = true
      · have b' := beq_iff_eq.mp b
        rw [ite_eq_left b]
        refine ⟨?_, ?_, ?_⟩ <;> simp only <;> omega
      · have b' : ¬ (q : Int) + 1 = 2 ^ 52 := fun h => b (beq_iff_eq.mpr h)
        rw [ite_eq_right b]
        refine ⟨?_, ?_, ?_⟩ <;> simp only <;> omega
  · have upper' : ¬ increment q r := by
      intro h; apply upper
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_iff]
      rcases h with h|⟨h,p⟩
      · exact Or.inl h
      · exact Or.inr ⟨h, by omega⟩
    rw [ite_eq_right upper, ite_eq_right upper']
    refine ⟨?_, ?_, ?_⟩ <;> simp only <;> omega

end IsaWitness.Release.Export.FpValue
end
