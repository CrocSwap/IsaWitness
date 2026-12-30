/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Core.Export.SailLib
public import IsaWitness.Release.Export.FpValueOperands

/-! Conversion from a double to a signed or unsigned 32-bit or 64-bit integer uses rounding toward zero.
FPCR is zero. FPSR may change and these results say nothing about it. -/
@[expose] public section
namespace IsaWitness.Release.Export.FpValue
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.ScalarFP

theorem slice_eq (w : Nat) (n : Int) : Sail.get_slice_int w n 0 = BitVec.ofInt w n := by
  apply BitVec.eq_of_toNat_eq
  change (BitVec.extractLsb' 0 w (BitVec.ofInt (0 + w + 1) n)).toNat = _
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofInt, BitVec.toNat_ofInt, Nat.shiftRight_zero, Nat.zero_add]
  have p : (0 : Int) < 2^w := Int.pow_pos (by decide)
  have q : (0 : Int) < 2^(w+1) := Int.pow_pos (by decide)
  have dv : (2 : Int)^w ∣ 2^(w+1) := ⟨2, Int.pow_succ _ _⟩
  have e := Int.toNat_emod (Int.emod_nonneg n (by omega : (2 : Int)^(w+1) ≠ 0)) (Int.le_of_lt p)
  have cast (k : Nat) : (2 : Int)^k = ((2^k : Nat) : Int) := (Int.natCast_pow 2 k).symm
  rw [Int.emod_emod_of_dvd n dv, cast w, cast (w+1), Int.toNat_natCast] at e
  exact e.symm

theorem sat_eq (s : Format) (u : Bool) (n : Int) :
    (ToFixed.saturate s u n).1 = BitVec.ofInt s.bits (clampInt s.bits u n) := by
  have l : intLower s.bits u ≤ intUpper s.bits u := by cases s <;> cases u <;> decide
  have a : ToFixed.lowerBound s u = intLower s.bits u := rfl
  have b : ToFixed.upperBound s u = intUpper s.bits u := by cases u <;> rfl
  unfold ToFixed.saturate clampInt
  simp only [a, b, decide_eq_true_eq]
  by_cases hi : intUpper s.bits u < n <;> by_cases lo : n < intLower s.bits u <;>
    simp only [hi, lo, ite_true, ite_false, slice_eq] <;> congr 1 <;> omega

theorem everyPath_bumps {α} (sites : List Nat) (m : Effects α) (P : α → Prop) :
    EveryPath (ToFixed.resultBumps sites m) P ↔ EveryPath m P := by
  induction sites with
  | nil => rfl
  | cons a t ih => exact ih

theorem everyPath_bump {α} (site : Nat) (m : Effects α) (P : α → Prop) :
    EveryPath (Effects.bump site m) P ↔ EveryPath m P := by rw [EveryPath]

theorem everyPath_signal0 (e) (P : Unit → Prop) : EveryPath (Effects.signal e 0#64) P ↔ P () := by
  simp only [everyPath_signal, trapEnabled_zero, true_and]

theorem finishing_everyPath (s : Format) (p : BitVec s.bits × Bool) (ie : Bool) (P : BitVec s.bits → Prop) :
    EveryPath (ToFixed.finishing s p ie 0#64) P ↔ P p.1 := by
  unfold ToFixed.finishing
  split
  · rw [everyPath_bind, everyPath_signal0, everyPath_pure]
  · split
    · rw [everyPath_bind, everyPath_signal0, everyPath_pure]
    · exact Iff.rfl

private theorem towardZero_step (d : Rat) (n : Int) :
    ToFixed.roundUp .towardZero d n = decide (d ≠ 0 ∧ n < 0) := by
  rw [Bool.eq_iff_iff]
  simp [ToFixed.roundUp]

theorem unpacked_int (s : Format) (u : Bool) (k : ArmFull.FPType)
    (sign : BitVec 1) (x : Rat) :
    EveryPath (ToFixed.fromUnpacked s 0 .towardZero u (k, sign, x) 0#64)
      (fun r => r = BitVec.ofInt s.bits (clampInt s.bits u (truncateRat x))) := by
  unfold ToFixed.fromUnpacked
  simp only [ToFixed.scale,
    model_sub, model_floor, model_ofInt, towardZero_step, truncateRat, decide_eq_true_eq]
  split <;> simp only [everyPath_bind, everyPath_signal0, everyPath_bump, everyPath_bumps, finishing_everyPath, sat_eq] <;> rfl

theorem truncateRat_int (z : Int) : truncateRat z = z := by
  unfold truncateRat
  rw [Rat.floor_intCast, show (z : Rat) - z = 0 by grind]
  simp

theorem unpack_nan (a : BitVec 64) (na : isNaN a = true)
    (P : ArmFull.FPType × BitVec 1 × Rat → Prop)
    (h : ∀ k s, P (k, s,0)) :
    EveryPath (unpackWithExceptions (real := Rat) .double a 0#64 true) P := by
  unfold unpackWithExceptions
  simp only [everyPath_bind, everyPath_sample, everyPath_pure, fpcr0_clear]
  refine (everyPath_sampleTy _ _ _ _).mpr fun _ => ?_
  intros
  unfold unpackBase unpackBits
  simp only [length_not_16, length_not_32, Bool.false_and,
    Bool.false_eq_true, ite_false, Bool.or_false, fpcr0_FZ, fpcr0_FIZ, fpcr0_AH, bit01, Bool.and_false,
    everyPath_bind, everyPath_sample, everyPath_alt, everyPath_pure]
  refine (everyPath_sampleTy _ _ _ _).mpr fun _ => ?_
  intros
  refine (everyPath_sampleTy _ _ _ _).mpr fun _ => ?_
  simp only [isZero_expo, isZero_frac, expo_field, frac_field, isOnes_expo, sign_field, quiet_field, ofBool_one]
  rw [isNaN, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at na
  have he : expo a ≠ 0 := by omega
  simp only [decide_eq_true na.1, decide_eq_false he, decide_eq_false na.2, Bool.false_eq_true,
    ite_true, ite_false, everyPath_pure]
  have z : (if sign a = true then ArmFull.neg_real (0 : Rat) else 0) = 0 := by
    cases sign a <;> rfl
  rw [z]
  exact h _ _

theorem int_range (s : Format) (u : Bool) :
    -(2^64 : Int) ≤ intLower s.bits u ∧ intLower s.bits u ≤ 0 ∧
    0 ≤ intUpper s.bits u ∧ intUpper s.bits u ≤ (2^64 : Int) := by cases s <;> cases u <;> decide

theorem clamp_zero (s : Format) (u : Bool) :
    clampInt s.bits u (truncateRat 0) = 0 := by
  have z : truncateRat 0 = 0 := truncateRat_int 0
  have := int_range s u
  unfold clampInt; omega

theorem clamp_large (s : Format) (u neg : Bool) (n : Nat) (hn : 2^64 ≤ n) :
    clampInt s.bits u (truncateRat (if neg then -((n : Nat) : Rat) else (n : Rat))) =
    if neg then intLower s.bits u else intUpper s.bits u := by
  have := int_range s u
  rw [← Rat.intCast_natCast, ← Rat.intCast_neg]
  unfold clampInt
  cases neg <;> simp only [Bool.false_eq_true, ite_true, ite_false, truncateRat_int] <;> omega

private theorem clamp_power (s : Format) (u neg : Bool) (e : Nat) (he : 64 ≤ e) :
    clampInt s.bits u (truncateRat (if neg then -(2^e : Rat) else 2^e)) =
      if neg then intLower s.bits u else intUpper s.bits u := by
  rw [← cast_two_pow]
  exact clamp_large s u neg _ (Nat.pow_le_pow_right (by decide) he)

theorem clamp_inf (s : Format) (u neg : Bool) :
    clampInt s.bits u (truncateRat (if neg then - modelInfinity else modelInfinity)) =
      if neg then intLower s.bits u else intUpper s.bits u := by
  rw [modelInfinity_eq, show (1000000 : Int) = ((1000000 : Nat) : Int) from rfl, zpow_nat]
  exact clamp_power s u neg _ (by decide)

theorem to_fixed64 (s : Format) (u : Bool) (a : BitVec 64) :
    EveryPath (ToFixed.floatToIntegerScaled (real := Rat) .double s 0 .towardZero u a 0#64)
      (fun r => r = integerOfDouble s.bits u a) := by
  unfold ToFixed.floatToIntegerScaled
  simp only [everyPath_bumps, everyPath_bind, everyPath_alt, fpcr0_AH, bit01, Bool.and_false, Bool.not_false]
  intro _
  by_cases na : isNaN a = true
  · refine unpack_nan a na _ fun k sg => ?_
    refine (unpacked_int s u k sg 0).mono fun r hr => ?_
    rw [hr, clamp_zero, integerOfDouble, ite_eq_left na]
    cases s <;> rfl
  refine unpackWithExceptions_everyPath a _ fun v hv => ?_
  refine (unpacked_int s u _ _ v).mono fun r hr => ?_
  rw [hr, integerOfDouble, ite_eq_right na]
  cases ia : isInf a with
  | true =>
    rw [ite_eq_left rfl]
    rw [isInf, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at ia
    rw [hv.inf ia.1 ia.2, clamp_inf]
  | false =>
    rw [ite_eq_right Bool.false_ne_true, finite_value hv na ia]

/-- On every path the conversion truncates toward zero and saturates to the selected range. -/
theorem integerOfDouble_everyPath (size : Convert.IntSize) (unsigned : Bool) (a : BitVec 64) :
    EveryPath (ToInt.convertAt (real := Rat) .double size unsigned a 0#64 .towardZero 0)
      (fun r => r = integerOfDouble size.bits unsigned a) := by
  cases size
  · exact to_fixed64 .single unsigned a
  · exact to_fixed64 .double unsigned a

end IsaWitness.Release.Export.FpValue
end
