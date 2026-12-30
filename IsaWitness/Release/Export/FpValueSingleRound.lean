/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Core.Export.SailLib
public import IsaWitness.Release.Export.FpValueSingleWords
public import IsaWitness.Release.Export.FpValueRound

/-! Rounding to nearest with ties to even includes carries and overflow.
FPCR = 0 throughout. FPSR may change and is outside these results. -/
@[expose] public section
namespace IsaWitness.Release.Export.FpValueSingle
set_option autoImplicit false
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.ScalarFP
open FpValue (BinaryFormat EveryPath append_toNat bit01 candidate castWidth_toNat
  everyEarly_bind everyEarly_ite everyEarly_lift everyEarly_map everyEarly_pure everyPath_alt
  everyPath_close everyPath_sample everyPath_signal exponentShift fdiv_two fpcr0_AH
  fpcr0_FZ fpcr0_FZ16 fpcr0_UFE increment lowbit model_above_half
  model_at_half model_significand nearest nearest_codes nearest_spec normalize
  real_bne real_half real_two real_zero remainderOf rounded
  scaledSignificand sign_ite subrange_nat trapEnabled_zero)

theorem float_fractionBits : ((Format.single.fractionBits : Nat) : Int) = 23 := rfl
/-- The exponent field and significand encode the magnitude `m`. -/
def FloatFields (m : Nat) (p : Int × Int) : Prop :=
  0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 * 2 ^ 23 + p.2 % 2 ^ 23 = m

theorem single_top : BinaryFormat.single.top = 0x7F800000 := by decide +kernel

theorem pack32_toNat (b : Bool) (m : Nat) :
    (pack32 b m).toNat = b.toNat * 2 ^ 31 + min m 0x7F800000 := by
  unfold pack32
  rw [append_toNat, BitVec.toNat_ofBool, BitVec.toNat_ofNat, single_top, Nat.mod_eq_of_lt (by omega)]

/-- The model builds the result from its fields. -/
theorem pack_finite {m w : Nat} (x : Rat) (d) (p : Int × Int) (g : FloatFields m p) (C : Int) (hC : C = 255)
    (h : ¬ decide (p.1 ≥ C) = true) (hw : w = 0) (z : BitVec w) (R : BitVec 32)
    (hR : pack32 (decide (x < 0)) m = R) :
    Sail.BitVec.castWidth
      (@ite _ (Sail.SailReal.lt x (Sail.SailReal.ofInt 0) = true) d 1#1 0#1 ++
        ArmFull.Functions.integer_subrange p.1 (((Format.single.exponentBits : Nat) : Int) - 1) 0 ++
        ArmFull.Functions.integer_subrange p.2 (((Format.single.fractionBits : Nat) : Int) - 1) 0 ++ z) = R := by
  subst hR hC hw
  obtain ⟨g1, g2, g3⟩ := g
  have h' : p.1 < 255 := by simpa using h
  apply BitVec.eq_of_toNat_eq
  rw [castWidth_toNat (by rfl), append_toNat, append_toNat, append_toNat, sign_ite,
    subrange_nat _ (by decide) _ g1, subrange_nat _ (by decide) _ g2, pack32_toNat, BitVec.toNat_ofBool,
    show z.toNat = 0 by omega, show Format.single.exponentBits = 8 from rfl,
    show Format.single.fractionBits = 23 from rfl]
  have expWidth : Sail.Int.toNatChecked (((8 : Nat) : Int) - 1 - 0 + 1) = 8 := rfl
  have fracWidth : Sail.Int.toNatChecked (((23 : Nat) : Int) - 1 - 0 + 1) = 23 := rfl
  rw [expWidth, fracWidth]
  omega

theorem pack_overflow {m : Nat} (x : Rat) (d) (p : Int × Int) (g : FloatFields m p) (C : Int) (hC : C = 255)
    (h : decide (p.1 ≥ C) = true) (R : BitVec 32) (hR : pack32 (decide (x < 0)) m = R) :
    Sail.BitVec.castWidth (infinity Format.single
      (@ite _ (Sail.SailReal.lt x (Sail.SailReal.ofInt 0) = true) d 1#1 0#1)) = R := by
  subst hR hC
  obtain ⟨g1, g2, g3⟩ := g
  have h' : 255 ≤ p.1 := by simpa using h
  have : pack32 (decide (x < 0)) m = pack32 (decide (x < 0)) BinaryFormat.single.top := by
    unfold pack32; rw [Nat.min_eq_right (show BinaryFormat.single.top ≤ m by rw [single_top]; omega), Nat.min_self]
  rw [sign_ite, this]
  cases decide (x < 0) <;> rfl

/-- A carry into either the exponent or the implicit bit preserves the rounded code. -/
theorem carry32 (e : Int) (q : Nat) (r : Rat)
    (sm : q < 2^23 ↔ e < Format.single.minimumExponent) (hi : q < 2^24)
    (A B : Int) (hA : A = 2 ^ 24) (hB : B = 2 ^ 23) (d1 d2 d3 d4 d5 d6 d7) :
    FloatFields (rounded BinaryFormat.single (exponentShift e Format.single.minimumExponent) q r)
      (@ite _ ((decide ((2 : Rat)⁻¹ < r) || decide (r = (2 : Rat)⁻¹) &&
        decide ((q : Int) % 2 = 1)) = true) d1
      ((@ite _ (((q : Int) + 1 == A) = true) d2
          ((@ite Int (((q : Int) + 1 == B) = true) d3 1
              (max (e - Format.single.minimumExponent + 1) 0)) + 1,
            ArmFull.Functions.fdiv_int ((q : Int) + 1) 2)
          (@ite Int (((q : Int) + 1 == B) = true) d4 1
              (max (e - Format.single.minimumExponent + 1) 0),
            (q : Int) + 1)).fst,
        (@ite _ (((q : Int) + 1 == A) = true) d5
          ((@ite Int (((q : Int) + 1 == B) = true) d6 1
              (max (e - Format.single.minimumExponent + 1) 0)) + 1,
            ArmFull.Functions.fdiv_int ((q : Int) + 1) 2)
          (@ite Int (((q : Int) + 1 == B) = true) d7 1
              (max (e - Format.single.minimumExponent + 1) 0),
            (q : Int) + 1)).snd)
      (max (e - Format.single.minimumExponent + 1) 0, (q : Int))) := by
  subst hA hB
  unfold rounded exponentShift
  change FloatFields ((e-Format.single.minimumExponent).toNat * 2^23 + _) _
  by_cases upper : (decide ((2 : Rat)⁻¹ < r) || decide (r = (2 : Rat)⁻¹) && decide ((q : Int) % 2 = 1)) = true
  · have upper' : increment q r := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_iff] at upper
      unfold increment
      rcases upper with h|⟨h,p⟩
      · exact Or.inl h
      · exact Or.inr ⟨h, by omega⟩
    rw [ite_eq_left upper, ite_eq_left upper']
    by_cases a : ((q : Int) + 1 == 2 ^ 24) = true
    · have a' := beq_iff_eq.mp a
      have b : ¬ ((q : Int) + 1 == 2 ^ 23) = true := by rw [beq_iff_eq]; omega
      rw [ite_eq_left a, ite_eq_left a, ite_eq_right b, fdiv_two _ (by omega)]
      refine ⟨?_, ?_, ?_⟩ <;> simp only <;> omega
    · have a' : ¬ (q : Int) + 1 = 2 ^ 24 := fun h => a (beq_iff_eq.mpr h)
      rw [ite_eq_right a, ite_eq_right a]
      by_cases b : ((q : Int) + 1 == 2 ^ 23) = true
      · have b' := beq_iff_eq.mp b
        rw [ite_eq_left b]
        refine ⟨?_, ?_, ?_⟩ <;> simp only <;> omega
      · have b' : ¬ (q : Int) + 1 = 2 ^ 23 := fun h => b (beq_iff_eq.mpr h)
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

/-- With FPCR = 0 the model rounds a nonzero rational to its nearest float. -/
theorem roundFloat_everyPath (x : Rat) (input : RoundInput x) :
    EveryPath (round (real := Rat) .single x input 0#64 .FPRounding_TIEEVEN true)
      (· = nearestFloat x) := by
  obtain ⟨e,m,q,hp,hq,sm,hi,cert⟩ := normalize x input BinaryFormat.single Format.single.minimumExponent rfl
  let z := scaledSignificand e Format.single.minimumExponent m 23
  let code := rounded BinaryFormat.single (exponentShift e Format.single.minimumExponent) q (remainderOf z q)
  have hR : pack32 (decide (x < 0)) code = nearestFloat x := by
    let a := candidate BinaryFormat.single x (min code BinaryFormat.single.top) (Nat.min_le_right _ _)
    have h := nearest_codes BinaryFormat.single (cert a rfl rfl) (nearest_spec BinaryFormat.single x)
    change min code BinaryFormat.single.top = (nearest BinaryFormat.single x).code at h
    unfold nearestFloat pack32
    rw [h, Nat.min_eq_left (show (nearest BinaryFormat.single x).code ≤ BinaryFormat.single.top from Nat.min_le_right _ _)]
    rfl
  let R := nearestFloat x
  have Y := model_significand e Format.single.minimumExponent m 23 _ float_fractionBits
  have fl : (scaledSignificand e Format.single.minimumExponent m 23).floor = (q : Int) := hq
  unfold round
  rw [everyPath_close]
  unfold roundEarly
  rw [hp]
  simp only [everyEarly_bind, everyEarly_lift, everyEarly_map, everyEarly_pure, everyPath_sample, everyPath_alt, fpcr0_FZ, fpcr0_AH,
    fpcr0_UFE, fpcr0_FZ16, bit01, Bool.and_false, Bool.false_and, Bool.or_false,
    Bool.not_false, Bool.true_and, Bool.false_eq_true, ite_false, ite_true]
  intros
  have mult_real_eq (a b : Rat) : ArmFull.mult_real a b = Sail.SailReal.mul a b := rfl
  have div_real_eq (a b : Rat) :
      ArmFull.div_real a b = Sail.SailReal.mul a (Sail.SailReal.inv b) := rfl
  have real_power_eq (a : Rat) (n : Int) : ArmFull.real_power a n = Sail.SailReal.zpow a n := rfl
  have sub_real_eq (a b : Rat) :
      ArmFull.sub_real a b = Sail.SailReal.add a (Sail.SailReal.neg b) := rfl
  have to_real_eq (n : Int) : (ArmFull.to_real n : Rat) = Sail.SailReal.ofInt n := rfl
  have round_down_eq (a : Rat) : ArmFull.round_down a = a.floor := rfl
  have gt_real_eq (a b : Rat) : ArmFull.gt_real a b = Sail.SailReal.lt b a := rfl
  have eq_real_eq (a b : Rat) : ArmFull.eq_real a b = Sail.SailReal.beq a b := rfl
  have lt_real_eq (a b : Rat) : ArmFull.lt_real a b = Sail.SailReal.lt a b := rfl
  have notOdd : (ArmFull.FPRounding.FPRounding_TIEEVEN == ArmFull.FPRounding.FPRounding_ODD) = false := rfl
  have floatOK : (Format.single.bits != 16 || ArmFull.Functions._get_FPCRType_AHP 0#64 == 0#1) = true := rfl
  -- Simplify division and the sign test before the general product and comparison rules.
  simp only [div_real_eq, lt_real_eq x 0]
  simp only [mult_real_eq, real_power_eq, sub_real_eq, to_real_eq,
    round_down_eq, gt_real_eq, eq_real_eq, real_half, real_zero, real_bne]
  simp only [real_two, lowbit, Y, round_down_eq, fl, model_above_half, model_at_half, everyEarly_ite,
    everyEarly_bind, everyEarly_lift, everyEarly_map, everyEarly_pure, everyPath_sample,
    everyPath_signal, trapEnabled_zero, true_and, forall_const, ite_true, notOdd,
    Bool.and_false, Bool.false_eq_true, ite_false, floatOK]
  refine ⟨fun _ => ?_, fun _ => ?_⟩ <;>
    refine ⟨fun h => ⟨⟨fun _ => pack_overflow x _ _ ?_ _ rfl h R hR, fun _ => pack_overflow x _ _ ?_ _ rfl h R hR⟩,
        fun c => absurd True.intro c⟩,
      fun h => ⟨fun _ => pack_finite x _ _ ?_ _ rfl h rfl _ R hR, fun _ => pack_finite x _ _ ?_ _ rfl h rfl _ R hR⟩⟩ <;>
    exact carry32 e q (remainderOf z q) sm hi _ _ rfl rfl _ _ _ _ _ _ _

end IsaWitness.Release.Export.FpValueSingle
end
