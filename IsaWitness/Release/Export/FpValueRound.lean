/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.FpValueRoundFields

/-! `doubleOfInt_everyPath` gives the bits returned by the conversion of a signed 64-bit integer, without fraction bits, to a double.
With FPCR = 0 every path rounds to nearest, breaking ties toward an even last bit.
The model may change FPSR. -/
@[expose] public section
namespace IsaWitness.Release.Export.FpValue
set_option autoImplicit false

open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.ScalarFP

theorem everyPath_signal (e f) (P : Unit → Prop) : EveryPath (Effects.signal e f) P ↔ trapEnabled e f = false ∧ P () :=
  Iff.rfl
/-- With FPCR = 0 no exception is trapped. -/
theorem trapEnabled_zero (e) : trapEnabled e 0#64 = false := by cases e <;> rfl
/-- Check both ordinary results and early exits on every path. -/
def EveryEarly {ρ α : Type} (m : Early ρ α) (P : α → Prop) (Q : ρ → Prop) : Prop :=
  EveryPath (ExceptT.run m) (fun r => match r with | .ok a => P a | .error e => Q e)

theorem everyEarly_pure {ρ α} (a : α) (P : α → Prop) (Q : ρ → Prop) :
    EveryEarly (pure a : Early ρ α) P Q ↔ P a := Iff.rfl
theorem everyEarly_lift {ρ α} (m : Effects α) (P : α → Prop) (Q : ρ → Prop) :
    EveryEarly (Early.lift m : Early ρ α) P Q ↔ EveryPath m P := by
  unfold EveryEarly Early.lift
  exact everyPath_map _ _ _
theorem everyEarly_bind {ρ α β} (m : Early ρ α) (k : α → Early ρ β) (P : β → Prop) (Q : ρ → Prop) :
    EveryEarly (m >>= k) P Q ↔ EveryEarly m (fun a => EveryEarly (k a) P Q) Q := by
  unfold EveryEarly
  rw [ExceptT.run_bind, everyPath_bind]
  constructor <;> intro h <;> refine h.mono ?_ <;> intro a <;> cases a <;> exact id
theorem everyEarly_map {ρ α β} (f : α → β) (m : Early ρ α) (P : β → Prop) (Q : ρ → Prop) :
    EveryEarly (f <$> m) P Q ↔ EveryEarly m (fun a => P (f a)) Q := by
  unfold EveryEarly
  rw [show ExceptT.run (f <$> m) = ExceptT.run m >>= (fun a => match a with
    | .ok a => pure (.ok (f a)) | .error e => pure (.error e)) from rfl, everyPath_bind]
  constructor <;> intro h <;> refine h.mono ?_ <;> intro a <;> cases a <;> exact id
theorem everyPath_close {ρ} (m : Early ρ ρ) (P : ρ → Prop) : EveryPath m.close P ↔ EveryEarly m P P := by
  unfold Early.close EveryEarly
  rw [everyPath_bind]
  constructor <;> intro h <;> refine h.mono ?_ <;> intro a <;> cases a <;> exact id

theorem fpcr0_UFE : ArmFull.Functions._get_FPCRType_UFE 0#64 = 0#1 := rfl
theorem fpcr0_FZ16 : ArmFull.Functions._get_FPCRType_FZ16 0#64 = 0#1 := rfl
theorem everyEarly_ite {ρ α} (c : Prop) (d : Decidable c) (a b : Early ρ α) (P : α → Prop) (Q : ρ → Prop) :
    EveryEarly (@ite _ c d a b) P Q ↔ (c → EveryEarly a P Q) ∧ (¬ c → EveryEarly b P Q) := by
  by_cases h : c <;> simp [h]

/-- With FPCR = 0 the model rounds a nonzero rational to its nearest double. -/
theorem roundDouble_everyPath (x : Rat) (input : RoundInput x) :
    EveryPath (round (real := Rat) .double x input 0#64 .FPRounding_TIEEVEN true)
      (· = nearestDouble x) := by
  obtain ⟨e,m,q,hp,hq,sm,hi,cert⟩ := normalize x input BinaryFormat.double Format.double.minimumExponent rfl
  let z := scaledSignificand e Format.double.minimumExponent m 52
  let code := rounded BinaryFormat.double (exponentShift e Format.double.minimumExponent) q (remainderOf z q)
  have hR : pack64 (decide (x < 0)) code = nearestDouble x := by
    let a := candidate BinaryFormat.double x (min code BinaryFormat.double.top) (Nat.min_le_right _ _)
    have h := nearest_codes BinaryFormat.double (cert a rfl rfl) (nearest_spec BinaryFormat.double x)
    change min code 0x7FF0000000000000 = (nearest BinaryFormat.double x).code at h
    unfold pack64 nearestDouble
    rw [h, Nat.min_eq_left (show (nearest BinaryFormat.double x).code ≤ 0x7FF0000000000000 from Nat.min_le_right _ _)]
    rfl
  let R := nearestDouble x
  have Y := model_significand e Format.double.minimumExponent m 52 _ double_fractionBits
  have fl : (scaledSignificand e Format.double.minimumExponent m 52).floor = (q : Int) := hq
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
  have doubleOK : (Format.double.bits != 16 || ArmFull.Functions._get_FPCRType_AHP 0#64 == 0#1) = true := rfl
  -- Simplify division and the sign test before the general product and comparison rules.
  simp only [div_real_eq, lt_real_eq x 0]
  simp only [mult_real_eq, real_power_eq, sub_real_eq, to_real_eq,
    round_down_eq, gt_real_eq, eq_real_eq, real_half, real_zero, real_bne]
  simp only [real_two, lowbit, Y, round_down_eq, fl, model_above_half, model_at_half, everyEarly_ite,
    everyEarly_bind, everyEarly_lift, everyEarly_map, everyEarly_pure, everyPath_sample,
    everyPath_signal, trapEnabled_zero, true_and, forall_const, ite_true, notOdd,
    Bool.and_false, Bool.false_eq_true, ite_false, doubleOK]
  refine ⟨fun _ => ?_, fun _ => ?_⟩ <;>
    refine ⟨fun h => ⟨⟨fun _ => pack_overflow x _ _ ?_ _ rfl h R hR, fun _ => pack_overflow x _ _ ?_ _ rfl h R hR⟩,
        fun c => absurd True.intro c⟩,
      fun h => ⟨fun _ => pack_finite x _ _ ?_ _ rfl h rfl _ R hR, fun _ => pack_finite x _ _ ?_ _ rfl h rfl _ R hR⟩⟩ <;>
    exact carry64 e q (remainderOf z q) sm hi _ _ rfl rfl _ _ _ _ _ _ _

/-- Every path converts a signed 64-bit integer to its nearest double with FPCR = 0. -/
theorem doubleOfInt_everyPath (x : BitVec 64) :
    EveryPath (Convert.integerToFloatAt (real := Rat) .double .doubleword false x 0#64
      (Convert.zeroFraction .doubleword)) (· = doubleOfInt x.toInt) := by
  unfold Convert.integerToFloatAt
  simp only [fpcr0_clear, show rounding 0#64 = .FPRounding_TIEEVEN from rfl]
  rw [EveryPath]
  split
  · rename_i h
    have e : (x.toInt : Rat) = 0 := of_decide_eq_true h
    rw [EveryPath]
    unfold doubleOfInt
    rw [e]
    exact (show doubleOfInt 0 = 0 from doubleOfInt_examples.1).symm
  · exact roundDouble_everyPath _ _

set_option exponentiation.threshold 1100
/-- Every natural number through 2^53 has a finite code with exactly that magnitude. -/
theorem integer_code (a : Nat) (h : a ≤ 2^53) :
    ∃ c < BinaryFormat.double.top, units .double c = a * 2^1074 := by
  by_cases z : a = 0
  · subst a; exact ⟨0, top_pos _, (units_zero _).trans (Nat.zero_mul _).symm⟩
  have range : ∃ t ≤ 52, 2^t ≤ a ∧ a ≤ 2^(t+1) := by
    rcases Nat.le_total a.log2 52 with l | l
    · exact ⟨_, l, Nat.log2_self_le z, Nat.le_of_lt Nat.lt_log2_self⟩
    · exact ⟨52, Nat.le_refl _, Nat.le_trans (Nat.pow_le_pow_right (by decide) l) (Nat.log2_self_le z), h⟩
  obtain ⟨t, ht, lo, hi⟩ := range
  have l := Nat.mul_le_mul_right (2^(52-t)) lo
  have u := Nat.mul_le_mul_right (2^(52-t)) hi
  rw [← Nat.pow_add, show t+(52-t) = 52 by omega] at l
  rw [← Nat.pow_add, show t+1+(52-t) = 53 by omega] at u
  refine ⟨(1022+t)*2^52+a*2^(52-t), ?_, (grid .double (1022+t) (a*2^(52-t)) (.inr l) u).trans ?_⟩
  · change _ < 2047*2^52; omega
  · rw [Nat.mul_assoc, ← Nat.pow_add, show 52-t+(1022+t) = 1074 by omega]

/-- Integers through 2^53 in magnitude are exact, measured in units of the least subnormal. -/
theorem doubleOfInt_exact (n : Int) (h : n.natAbs ≤ 2^53) :
    val (doubleOfInt n) = n * 2^1074 := by
  let f := BinaryFormat.double
  obtain ⟨c, hc, hu⟩ := integer_code n.natAbs h
  change c < f.top at hc
  have hs : size f c = absolute (n : Rat) := by
    rw [size, hu, Rat.natCast_mul, cast_two_pow, Rat.mul_assoc]
    change (n.natAbs : Rat) * (2^1074 * ((2 : Rat)^1074)⁻¹) = _
    rw [Rat.mul_inv_cancel _ (two_pow_ne _), Rat.mul_one, ← Rat.intCast_natCast]
    unfold absolute
    split <;> rename_i e <;> rw [← Rat.intCast_zero, Rat.intCast_lt_intCast] at e
    · rw [← Rat.intCast_neg, show (n.natAbs : Int) = -n by omega]
    · rw [show (n.natAbs : Int) = n by omega]
  have hstep := size_step f c
  have down : ¬ upper f (absolute (n : Rat)) c := by unfold upper; grind
  have eq : (nearest f (n : Rat)).code = c := by
    apply nearest_codes f (nearest_spec _ _) (s := candidate f n c (Nat.le_of_lt hc))
    apply bracket_nearest f _ c (by rw [hs]; exact Rat.le_refl) (by rw [← hs]; exact Rat.le_of_lt hstep) _ (fun _ => rfl)
    simp only [candidate, closer, ite_eq_right down, Nat.min_eq_left (Nat.le_of_lt hc)]
  have top : f.top = 0x7FF0000000000000 := by decide +kernel
  let b := decide ((n : Rat) < 0)
  have bits : (doubleOfInt n).toNat = b.toNat * 2^63 + c := by
    change (pack64 b (nearest f (n : Rat)).code).toNat = _
    rw [pack64_toNat, eq, ← top, Nat.min_eq_left (Nat.le_of_lt hc)]
  rw [top] at hc
  have sg : sign (doubleOfInt n) = b := by
    rw [sign, BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, bits]
    cases b <;> simp <;> omega
  have magEq : mag (doubleOfInt n) = n.natAbs * 2^1074 := by
    unfold mag expo frac
    rw [← hu, BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat, bits, Nat.shiftRight_eq_div_pow, Nat.shiftRight_zero]
    rw [show (b.toNat * 2^63 + c) / 2^52 % 2^11 = c / 2^52 by omega,
      show (b.toNat * 2^63 + c) % 2^52 = c % 2^52 by omega]
    rfl
  rw [val, sg, magEq, Int.natCast_mul, Int.natCast_pow]
  simp only [b, decide_eq_true_eq, ← Rat.intCast_zero, Rat.intCast_lt_intCast]
  change (if n < 0 then -((n.natAbs : Int) * 2^1074) else (n.natAbs : Int) * 2^1074) = _
  split <;> (try rw [← Int.neg_mul]) <;> exact congrArg (· * (2^1074 : Int)) (by omega)

end IsaWitness.Release.Export.FpValue
end
