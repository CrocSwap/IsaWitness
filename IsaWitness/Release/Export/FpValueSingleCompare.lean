/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.FpValueSingleWords
public import IsaWitness.Release.Export.FpValueSingleUnpack
import IsaWitness.ModelIface.Core.Export.SailLib

/-! FCMP and FCMPE return the same flags for all inputs including NaNs.
FPCR = 0 throughout. FPSR may change and is outside these results. -/
@[expose] public section
namespace IsaWitness.Release.Export.FpValueSingle
set_option autoImplicit false
set_option exponentiation.threshold 277
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.ScalarFP
open FpValue (EveryPath bit01 cast_two_pow everyPath_alt everyPath_bind everyPath_pure
  fpcr0_AH modelInfinity modelInfinity_eq natCast_le_iff natCast_lt_iff two_pow_ne
  two_pow_pos zpow_nat)

/-- The model's test for a NaN is `isNaN`. -/
private theorem nan_classOf (a : BitVec 32) : Compare.nan (classOf a) = isNaN a := by
  unfold classOf isNaN
  by_cases h0 : expo a = 0
  · rw [ite_eq_left h0, h0]
    by_cases f : frac a = 0
    · rw [ite_eq_left f]; rfl
    · rw [ite_eq_right f]; rfl
  · rw [ite_eq_right h0]
    by_cases h1 : expo a = 255
    · rw [ite_eq_left h1, h1]
      by_cases f : frac a = 0
      · rw [ite_eq_left f, f]; rfl
      · rw [ite_eq_right f, show (frac a != 0) = true from bne_iff_ne.mpr f]
        cases a.getLsbD 22 <;> rfl
    · rw [ite_eq_right h1, show (expo a == 255) = false from beq_eq_false_iff_ne.mpr h1]; rfl

private theorem frac_lt (a : BitVec 32) : frac a < 2 ^ 23 := (a.extractLsb' 0 23).isLt
private theorem expo_lt (a : BitVec 32) : expo a < 2 ^ 8 := (a.extractLsb' 23 8).isLt

private theorem mag_finite (a : BitVec 32) (h : expo a ≠ 255) : mag a < 2 ^ 277 := by
  have hf := frac_lt a
  have he := expo_lt a
  unfold mag
  split
  · exact Nat.lt_of_lt_of_le hf (Nat.pow_le_pow_right (by decide) (by decide))
  · have small : 2 ^ (expo a - 1) ≤ 2 ^ 253 := Nat.pow_le_pow_right (by decide) (by omega)
    calc (2 ^ 23 + frac a) * 2 ^ (expo a - 1) ≤ (2 ^ 23 + frac a) * 2 ^ 253 := Nat.mul_le_mul_left _ small
      _ < 2 ^ 24 * 2 ^ 253 := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by decide))
      _ = 2 ^ 277 := (Nat.pow_add 2 24 253).symm

private theorem mag_inf (a : BitVec 32) (h : expo a = 255) (f : frac a = 0) : mag a = 2 ^ 277 := by
  unfold mag
  rw [h, f, ite_eq_right (by decide), Nat.add_zero]

private theorem ulp_pos : 0 < ulp := Rat.inv_pos.mpr (two_pow_pos 149)
private theorem ulp_le : ulp ≤ 1 := by
  have p := two_pow_pos 149
  have one : (1 : Rat) ≤ 2 ^ 149 := by
    have h : ((1 : Nat) : Rat) ≤ ((2 ^ 149 : Nat) : Rat) := natCast_le_iff.mpr (Nat.pow_pos (by decide))
    rwa [cast_two_pow] at h
  have e : (2 ^ 149 : Rat) * ulp = 1 := Rat.mul_inv_cancel _ (two_pow_ne 149)
  have q := ulp_pos
  have m := Rat.mul_le_mul_of_nonneg_right one (Rat.le_of_lt q)
  rwa [e, Rat.one_mul] at m

private theorem scale {x y : Rat} : x * ulp < y * ulp ↔ x < y := by
  constructor
  · intro h
    refine Rat.not_le.mp fun le => ?_
    exact absurd (Rat.mul_le_mul_of_nonneg_right le (Rat.le_of_lt ulp_pos)) (Rat.not_le.mpr h)
  · exact fun h => Rat.mul_lt_mul_of_pos_right h ulp_pos

private theorem inf_large (n : Nat) (hn : 277 ≤ n) (m : Nat) (h : m < 2 ^ 277) : (m : Rat) * ulp < 2 ^ n := by
  have a1 : (m : Rat) * ulp ≤ (m : Rat) * 1 := Rat.mul_le_mul_of_nonneg_left ulp_le (by exact_mod_cast Nat.zero_le m)
  rw [Rat.mul_one] at a1
  refine Std.lt_of_le_of_lt a1 ?_
  rw [← cast_two_pow]
  exact natCast_lt_iff.mpr (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hn))

private theorem inf_above (m : Nat) (h : m < 2 ^ 277) : (m : Rat) * ulp < modelInfinity := by
  rw [modelInfinity_eq, show (1000000 : Int) = ((1000000 : Nat) : Int) from rfl, zpow_nat]
  exact inf_large 1000000 (by decide) m h

/-- The numbers that the model compares are ordered like `val`, infinities included. -/
private theorem order (a b : BitVec 32) (v w : Rat) (hv : Unpacked a v) (hw : Unpacked b w) (na : isNaN a = false) (nb : isNaN b = false) :
    v < w ↔ val a < val b := by
  have shape (c : BitVec 32) (x : Rat) (h : Unpacked c x) (n : isNaN c = false) :
      ∃ y : Rat, x = (if sign c then -y else y) ∧ ((mag c < 2 ^ 277 ∧ y = (mag c : Rat) * ulp) ∨ (mag c = 2 ^ 277 ∧ y = modelInfinity)) := by
    by_cases e : expo c = 255
    · have f : frac c = 0 := by simpa [isNaN, e] using n
      exact ⟨modelInfinity, h.inf e f, .inr ⟨mag_inf c e f, rfl⟩⟩
    · refine ⟨(mag c : Rat) * ulp, ?_, .inl ⟨mag_finite c e, rfl⟩⟩
      rw [h.finite e]
      unfold val
      cases sign c
      · rfl
      · show ((-(mag c : Int) : Int) : Rat) * ulp = -((mag c : Rat) * ulp)
        rw [Rat.intCast_neg, Rat.intCast_natCast, Rat.neg_mul]
  obtain ⟨y, ey, hy⟩ := shape a v hv na
  obtain ⟨z, ez, hz⟩ := shape b w hw nb
  have mono {m n : Nat} {p q : Rat} (hp : (m < 2 ^ 277 ∧ p = (m : Rat) * ulp) ∨ (m = 2 ^ 277 ∧ p = modelInfinity))
      (hq : (n < 2 ^ 277 ∧ q = (n : Rat) * ulp) ∨ (n = 2 ^ 277 ∧ q = modelInfinity)) : p < q ↔ m < n := by
    rcases hp with ⟨lm, rfl⟩ | ⟨em, rfl⟩ <;> rcases hq with ⟨ln, rfl⟩ | ⟨en, rfl⟩
    · exact scale.trans natCast_lt_iff
    · exact ⟨fun _ => en ▸ lm, fun _ => inf_above m lm⟩
    · refine ⟨fun h => absurd h (Rat.not_lt.mpr (Rat.le_of_lt (inf_above n ln))), fun h => absurd h (Nat.not_lt.mpr ?_)⟩
      rw [em]; exact Nat.le_of_lt ln
    · rw [em, en]; exact ⟨fun h => absurd h (Rat.lt_irrefl), fun h => absurd h (Nat.lt_irrefl _)⟩
  have pos {m : Nat} {p : Rat} (hp : (m < 2 ^ 277 ∧ p = (m : Rat) * ulp) ∨ (m = 2 ^ 277 ∧ p = modelInfinity)) : 0 ≤ p ∧ (0 < p ↔ 0 < m) := by
    have z0 : ((0 : Nat) < 2 ^ 277 ∧ (0 : Rat) = ((0 : Nat) : Rat) * ulp) ∨ ((0 : Nat) = 2 ^ 277 ∧ (0 : Rat) = modelInfinity) :=
      .inl ⟨Nat.pow_pos (by decide), (Rat.zero_mul _).symm⟩
    exact ⟨Rat.not_lt.mp fun h => absurd ((mono hp z0).mp h) (Nat.not_lt_zero _), mono z0 hp⟩
  have pm := mono hy hz
  have mp := mono hz hy
  have py := pos hy
  have pz := pos hz
  subst ey ez
  unfold val
  generalize mag a = m at *
  generalize mag b = n at *
  clear hy hz hv hw shape mono pos
  cases sign a <;> cases sign b <;> simp only [Bool.false_eq_true, ite_true, ite_false]
  · rw [pm]; omega
  · constructor
    · intro h; exfalso; have := py.1; have := pz.1; grind
    · intro h; exfalso; omega
  · constructor
    · intro h
      by_cases m0 : 0 < m
      · omega
      · have : 0 < n := pz.2.mp (by have := py.1; have := pz.1; have : ¬ 0 < y := fun k => m0 (py.2.mp k); grind)
        omega
    · intro h
      by_cases m0 : 0 < m
      · have := py.2.mpr m0; have := pz.1; grind
      · have := pz.2.mpr (by omega); have := py.1; grind
  · rw [show (-y < -z ↔ z < y) from by constructor <;> intro h <;> grind, mp]; omega

/-- The model's comparison of two floats with FPCR = 0 gives `floatCompareFlags` on every path. `signal` is the only difference between FCMP and FCMPE; it changes FPSR, not the result. -/
theorem floatCompare_everyPath (a b : BitVec 32) (signal : Bool) :
    EveryPath (Compare.value (real := Rat) .single a b signal 0#64) (· = floatCompareFlags a b) := by
  unfold Compare.value
  show EveryPath (unpack (real := Rat) .single a 0#64 >>= fun x => unpack (real := Rat) .single b 0#64 >>= fun y =>
    Effects.bump 941 (Compare.result .single x y signal 0#64)) _
  rw [everyPath_bind]
  refine unpack_everyPath a _ fun v hv => ?_
  rw [everyPath_bind]
  refine unpack_everyPath b _ fun w hw => ?_
  show EveryPath (Compare.result .single (classOf a, BitVec.ofBool (sign a), v) (classOf b, BitVec.ofBool (sign b), w) signal 0#64) _
  unfold Compare.result floatCompareFlags
  simp only [nan_classOf]
  by_cases n : (isNaN a || isNaN b) = true
  · rw [ite_eq_left n, ite_eq_left n]
    split
    · exact ⟨rfl, rfl⟩
    · exact rfl
  · rw [ite_eq_right n, ite_eq_right n]
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at n
    have lt := order a b v w hv hw n.1 n.2
    have gt := order b a w v hw hv n.2 n.1
    have eq : v = w ↔ val a = val b := by
      constructor
      · intro h
        subst h
        have := mt lt.mpr Rat.lt_irrefl
        have := mt gt.mpr Rat.lt_irrefl
        omega
      · intro h
        have x1 := mt lt.mp (by omega)
        have x2 := mt gt.mp (by omega)
        exact Rat.le_antisymm (Rat.not_lt.mp x2) (Rat.not_lt.mp x1)
    have e1 : ArmFull.eq_real v w = decide (val a = val b) := by
      rw [Bool.eq_iff_iff, decide_eq_true_iff, ← eq]; exact beq_iff_eq (α := Rat) (a := v) (b := w)
    have e2 : ArmFull.lt_real v w = decide (val a < val b) := by
      rw [Bool.eq_iff_iff, decide_eq_true_iff, ← lt]; exact decide_eq_true_iff
    simp only [e1, e2, decide_eq_true_iff]
    unfold processDenorms
    simp only [everyPath_bind, everyPath_alt, everyPath_pure, fpcr0_AH, bit01, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false, implies_true]

end IsaWitness.Release.Export.FpValueSingle
end
