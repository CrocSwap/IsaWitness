/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Core.Export.SailLib
public import IsaWitness.Release.Export.FpValueArithmetic
public import IsaWitness.Release.Export.FpValueRound

/-! Unpacking gives the exact number for finite inputs. For NaNs we prove which operand supplies the result.
FPCR is zero. FPSR may change and these results say nothing about it. -/
@[expose] public section
namespace IsaWitness.Release.Export.FpValue
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.ScalarFP

theorem everyPath_refine {α : Type} {p : α → Prop} (m : Effects α) (h : m.Returns p)
    (P : {a // p a} → Prop) (w : EveryPath m (fun a => ∀ ha : p a, P ⟨a, ha⟩)) :
    EveryPath (m.refineResult h) P := by
  induction m with
  | pure a => exact w h
  | alternate next ih => exact fun b => ih b (h b) (w b)
  | query q next ih => exact fun b => ih b (h b) (w b)
  | ufc next ih => exact ih h w
  | tinyRound f next ih => exact ih h w
  | bump site next ih => exact ih h w
  | choose site g c r next ih => exact fun b => ih b (h b) (w b)
  | fpException e f next ih => exact ⟨w.1, ih h w.2⟩
  | raise e => exact w

theorem unpackWithExceptions_everyPath (a : BitVec 64) (P : ArmFull.FPType × BitVec 1 × Rat → Prop)
    (h : ∀ v : Rat, Unpacked a v → P (classOf a, BitVec.ofBool (sign a), v)) :
    EveryPath (unpackWithExceptions (real := Rat) .double a 0#64 true) P := by
  unfold unpackWithExceptions
  simp only [everyPath_bind, everyPath_sample, everyPath_pure, fpcr0_clear]
  refine (everyPath_sampleTy _ _ _ _).mpr fun _ => ?_
  intros
  exact unpackBase_everyPath a _ h

theorem finite_expo (a : BitVec 64) (n : ¬ isNaN a = true) (i : isInf a = false) : expo a ≠ 2047 := by
  intro h
  unfold isNaN at n
  unfold isInf at i
  rw [h] at n i
  by_cases g : frac a = 0 <;> simp [g] at n i

theorem finite_value {a : BitVec 64} {v : Rat} (h : Unpacked a v)
    (n : ¬ isNaN a = true) (i : isInf a = false) : toRat a = v :=
  (h.finite (finite_expo a n i)).symm

theorem sub_rat (x y : Rat) : Sail.SailReal.sub x y = x - y := by
  change x + -y = x - y
  grind

/-- The model's names for arithmetic on numbers, once each, so that no later proof has to unfold them. -/
theorem model_add (x y : Rat) : ArmFull.add_real x y = x + y := rfl
theorem model_sub (x y : Rat) : ArmFull.sub_real x y = x - y := sub_rat x y
theorem model_mul (x y : Rat) : ArmFull.mult_real x y = x * y := rfl
theorem model_eq (x y : Rat) : ArmFull.eq_real x y = Sail.SailReal.beq x y := rfl
theorem model_floor (x : Rat) : ArmFull.round_down x = x.floor := rfl
theorem model_ofInt (n : Int) : (ArmFull.to_real n : Rat) = n := rfl
theorem tie_not_down : (ArmFull.FPRounding.FPRounding_TIEEVEN == ArmFull.FPRounding.FPRounding_NEGINF) = false := rfl
theorem length_not_16 (a : BitVec 64) : (Sail.BitVec.length a == 16) = false := rfl
theorem length_not_32 (a : BitVec 64) : (Sail.BitVec.length a == 32) = false := rfl

theorem expo_beq (a : BitVec 64) : (expo a == 2047) = decide (expo a = 2047) := by
  rw [Bool.eq_iff_iff]; simp
theorem frac_beq (a : BitVec 64) : (frac a == 0) = decide (frac a = 0) := by
  rw [Bool.eq_iff_iff]; simp
theorem frac_bne (a : BitVec 64) : (frac a != 0) = !decide (frac a = 0) := by rw [bne, frac_beq]
theorem classOf_snan (a : BitVec 64) : (classOf a == .FPType_SNaN) = isSNaN a := by
  unfold classOf isSNaN isNaN
  rw [expo_beq, frac_bne]
  by_cases h0 : expo a = 0 <;> by_cases h1 : frac a = 0 <;> by_cases h2 : expo a = 2047 <;>
    cases h3 : a.getLsbD 51 <;> simp [h0, h1, h2] <;> first | rfl | omega | decide
theorem classOf_qnan (a : BitVec 64) : (classOf a == .FPType_QNaN) = (isNaN a && !isSNaN a) := by
  unfold classOf isSNaN isNaN
  rw [expo_beq, frac_bne]
  by_cases h0 : expo a = 0 <;> by_cases h1 : frac a = 0 <;> by_cases h2 : expo a = 2047 <;>
    cases h3 : a.getLsbD 51 <;> simp [h0, h1, h2] <;> first | rfl | omega | decide
theorem classOf_inf (a : BitVec 64) : (classOf a == .FPType_Infinity) = isInf a := by
  unfold classOf isInf
  rw [expo_beq, frac_beq]
  by_cases h0 : expo a = 0 <;> by_cases h1 : frac a = 0 <;> by_cases h2 : expo a = 2047 <;>
    cases h3 : a.getLsbD 51 <;> simp [h0, h1, h2] <;> first | rfl | omega | decide
theorem mag_zero (a : BitVec 64) : mag a = 0 ↔ expo a = 0 ∧ frac a = 0 := by
  unfold mag
  split
  · simp [*]
  · have := Nat.two_pow_pos (expo a - 1)
    constructor
    · intro h; rcases Nat.mul_eq_zero.mp h with h | h <;> omega
    · intro h; omega
theorem classOf_zero (a : BitVec 64) : (classOf a == .FPType_Zero) = decide (mag a = 0) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, mag_zero]
  unfold classOf
  by_cases h0 : expo a = 0 <;> by_cases h1 : frac a = 0 <;> by_cases h2 : expo a = 2047 <;>
    cases h3 : a.getLsbD 51 <;> simp [h0, h1, h2] <;> first | rfl | omega | decide

theorem quiet_eq (a : BitVec 64) :
    Sail.BitVec.update a (Format.double.fractionBits - 1).toNat (ArmFull.Functions.Bit 1#1) = quiet a := by
  have c : ∀ i, i < 64 → (0x0008000000000000#64).getLsbD i = decide (i = 51) := by decide
  have c1 : ∀ i, i < 64 →
      (BitVec.zeroExtend 64 (BitVec.allOnes 1) <<< 51 : BitVec 64).getLsbD i = decide (i = 51) := by decide
  have c2 : ∀ i, i < 64 →
      (BitVec.zeroExtend 64 1#1 <<< 51 : BitVec 64).getLsbD i = decide (i = 51) := by decide
  show Sail.BitVec.update a 51 1#1 = _
  change (~~~(BitVec.zeroExtend 64 (BitVec.allOnes 1) <<< 51) &&& a) ||| (BitVec.zeroExtend 64 1#1 <<< 51) = _
  unfold quiet
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, c i hi, c1 i hi, c2 i hi,
    decide_eq_true hi]
  by_cases h : i = 51 <;> simp [h]

theorem fpcr0_DN : ArmFull.Functions._get_FPCRType_DN 0#64 = 0#1 := rfl

theorem processNaNs_everyPath (a b : BitVec 64) (P : Bool × BitVec 64 → Prop)
    (h : P (if isSNaN a then (true, quiet a) else if isSNaN b then (true, quiet b)
      else if isNaN a then (true, a) else if isNaN b then (true, b) else (false, 0#64))) :
    EveryPath (processNaNs .double (classOf a) (classOf b) a b 0#64 true) P := by
  unfold processNaNs processNaN
  simp only [everyPath_bind, everyPath_sample, everyPath_alt, everyPath_pure, everyPath_map,
    fpcr0_AH, fpcr0_DN, bit01, Bool.and_false, Bool.false_and, Bool.false_eq_true,
    ite_false, ite_true, classOf_snan, classOf_qnan, quiet_eq]
  intros
  cases sa : isSNaN a <;> cases sb : isSNaN b <;> cases na : isNaN a <;> cases nb : isNaN b <;>
    simp only [sa, sb, na, nb, Bool.false_eq_true, ite_false, ite_true, dite_true, dite_false,
      Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
      everyPath_bind, everyPath_pure, everyPath_signal, trapEnabled_zero, true_and] at h ⊢ <;> exact h

theorem selectNaN_everyPath (a b : BitVec 64) (P : Bool × BitVec 64 → Prop)
    (nan : (isNaN a || isNaN b) = true → P (true, selectNaN a b))
    (num : ¬ isNaN a = true → ¬ isNaN b = true → P (false, 0#64)) :
    EveryPath (processNaNs .double (classOf a) (classOf b) a b 0#64 true) P := by
  apply processNaNs_everyPath
  by_cases h : (isNaN a || isNaN b) = true
  · have hn := nan h
    by_cases sa : isSNaN a = true
    · simpa only [selectNaN, sa, ite_true] using hn
    by_cases sb : isSNaN b = true
    · simpa only [selectNaN, sa, sb, Bool.false_eq_true, ite_false, ite_true] using hn
    by_cases na : isNaN a = true
    · simpa only [selectNaN, sa, sb, na, Bool.false_eq_true, ite_false, ite_true] using hn
    have nb : isNaN b = true := by simpa [na] using h
    simpa only [selectNaN, sa, sb, na, nb, Bool.false_eq_true, ite_false, ite_true] using hn
  simp only [Bool.or_eq_true, not_or] at h
  simp only [isSNaN, h.1, h.2,
    Bool.false_and, Bool.false_eq_true, ite_false]
  exact num h.1 h.2

theorem everyPath_ite {α : Type} (c : Prop) (d : Decidable c) (x y : Effects α) (P : α → Prop) :
    EveryPath (@ite _ c d x y) P ↔ (c → EveryPath x P) ∧ (¬ c → EveryPath y P) := by
  by_cases h : c <;> simp [h]
theorem everyPath_dite {α : Type} (c : Prop) (d : Decidable c) (x : c → Effects α) (y : ¬ c → Effects α)
    (P : α → Prop) :
    EveryPath (@dite _ c d x y) P ↔ (∀ h : c, EveryPath (x h) P) ∧ (∀ h : ¬ c, EveryPath (y h) P) := by
  by_cases h : c <;> simp [h]
theorem processDenorms_everyPath (s t) (P : Unit → Prop) :
    EveryPath (processDenorms .double s t 0#64) P ↔ P () := by
  unfold processDenorms
  simp only [everyPath_bind, everyPath_alt, everyPath_pure, fpcr0_AH, bit01, Bool.and_false, Bool.false_and,
    Bool.false_eq_true, ite_false, forall_const]
theorem defaultNaN_everyPath (P : BitVec 64 → Prop) :
    EveryPath (Forms.ScalarFP.defaultNaN .double 0#64) P ↔ P defaultNaN := by
  unfold Forms.ScalarFP.defaultNaN
  simp only [everyPath_bind, everyPath_alt, everyPath_pure, fpcr0_AH, ite_self, forall_const]
  exact Iff.rfl
theorem castWidth64 (x : BitVec 64) :
    (Sail.BitVec.castWidth (n := Format.double.bits) (m := Format.double.bits) x) = x :=
  Sail.BitVec.castWidth_eq x

theorem zero_pack (s : Bool) : zero Format.double (BitVec.ofBool s) = pack64 s 0 := by cases s <;> rfl

end IsaWitness.Release.Export.FpValue
end
