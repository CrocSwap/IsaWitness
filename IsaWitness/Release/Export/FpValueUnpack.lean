/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Core.Export.SailLib
public import IsaWitness.Release.Export.FpValuePaths
public import IsaWitness.Release.Export.FpValueDouble

/-! The model turns a double into a class (zero, finite, infinite, NaN), a sign and a rational number. This file proves that number equal to `val`
times 2^(-1074), on every path, with FPCR = 0. The model takes 2^1000000 for an infinity. -/
@[expose] public section
namespace IsaWitness.Release.Export.FpValue
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.ScalarFP
/-- The class that the model gives to a double with FPCR = 0. -/
def classOf (a : BitVec 64) : ArmFull.FPType :=
  if expo a = 0 then (if frac a = 0 then .FPType_Zero else .FPType_Denormal)
  else if expo a = 2047 then
    (if frac a = 0 then .FPType_Infinity else if a.getLsbD 51 then .FPType_QNaN else .FPType_SNaN)
  else .FPType_Nonzero

/-- 2^(-1074) -/
noncomputable def ulp : Rat := (2 ^ 1074 : Rat)⁻¹

/-- The number the model uses for infinity (2^1000000). Irreducible: Lean must never compute it. -/
@[irreducible] noncomputable def modelInfinity : Rat :=
  Sail.SailReal.zpow (Sail.SailReal.ofInt 2) 1000000

theorem modelInfinity_eq : modelInfinity = Sail.SailReal.zpow (Sail.SailReal.ofInt 2) 1000000 := by unfold modelInfinity; rfl

/-- What is known about the number that unpacking gives (a NaN gives 0, which nobody uses). -/
structure Unpacked (a : BitVec 64) (v : Rat) : Prop where
  finite : expo a ≠ 2047 → v = (val a : Rat) * ulp
  inf : expo a = 2047 → frac a = 0 → v = if sign a then - modelInfinity else modelInfinity

set_option linter.unusedSimpArgs false
theorem two_pow_pos (n : Nat) : (0 : Rat) < 2 ^ n := Rat.pow_pos (by decide)
theorem two_pow_ne (n : Nat) : (2 : Rat) ^ n ≠ 0 := Rat.ne_of_gt (two_pow_pos n)
theorem pow_add' (m n : Nat) : (2 : Rat) ^ (m + n) = 2 ^ m * 2 ^ n := by
  induction n with
  | zero => rw [Nat.add_zero, Rat.pow_zero, Rat.mul_one]
  | succ n ih => rw [← Nat.add_assoc, Rat.pow_succ, ih, Rat.pow_succ, Rat.mul_assoc]

theorem cast_two_pow (n : Nat) : ((2 ^ n : Nat) : Rat) = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.pow_succ, Rat.pow_succ, Rat.natCast_mul, ih]; rfl

theorem zpow_nat (n : Nat) : Sail.SailReal.zpow (Sail.SailReal.ofInt 2 : Rat) (n : Int) = 2 ^ n := rfl
theorem zpow_neg (n : Nat) :
    Sail.SailReal.zpow (Sail.SailReal.ofInt 2 : Rat) (-(n : Int)) = (2 ^ n)⁻¹ := by
  cases n with
  | zero => show (2 : Rat) ^ 0 = (2 ^ 0)⁻¹; rw [Rat.pow_zero]; decide +kernel
  | succ n => rfl

theorem zpow_sub (e k : Nat) :
    Sail.SailReal.zpow (Sail.SailReal.ofInt 2 : Rat) ((e : Int) - k) = 2 ^ e * (2 ^ k)⁻¹ := by
  have hk := two_pow_ne k
  have he := two_pow_ne e
  rcases Nat.le_total k e with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show ((k + d : Nat) : Int) - k = (d : Int) by omega, zpow_nat, pow_add']
    generalize (2 : Rat) ^ k = K at *
    generalize (2 : Rat) ^ d = D at *
    grind
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have hd := two_pow_ne d
    rw [show (e : Int) - ((e + d : Nat) : Int) = -(d : Int) by omega, zpow_neg, pow_add']
    generalize (2 : Rat) ^ e = K at *
    generalize (2 : Rat) ^ d = D at *
    grind

theorem normal_value (e f : Nat) (he : e ≠ 0) :
    (2 : Rat) ^ e * ((2 : Rat) ^ 1023)⁻¹ * (1 + (f : Rat) * ((2 : Rat) ^ 52)⁻¹)
      = (((2 ^ 52 + f) * 2 ^ (e - 1) : Nat) : Rat) * ((2 : Rat) ^ 1074)⁻¹ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he
  have h1 := two_pow_ne 1023
  have h2 := two_pow_ne 51
  rw [Rat.natCast_mul, Rat.natCast_add, cast_two_pow, cast_two_pow,
    show d.succ - 1 = d from rfl, Rat.pow_succ, show (1074 : Nat) = 1023 + 51 from rfl,
    show (52 : Nat) = 51 + 1 from rfl, pow_add' 1023, Rat.pow_succ 2 51]
  generalize (2 : Rat) ^ 1023 = A at *
  generalize (2 : Rat) ^ 51 = B at *
  generalize (2 : Rat) ^ d = D at *
  grind

theorem denormal_value (f : Nat) :
    ((2 : Rat) ^ 1022)⁻¹ * ((f : Rat) * ((2 : Rat) ^ 52)⁻¹) = (f : Rat) * ((2 : Rat) ^ 1074)⁻¹ := by
  have h1 := two_pow_ne 1022
  have h2 := two_pow_ne 52
  rw [show (1074 : Nat) = 1022 + 52 from rfl, pow_add' 1022]
  generalize (2 : Rat) ^ 1022 = A at *
  generalize (2 : Rat) ^ 52 = B at *
  grind

theorem isZero_iff {n} (x : BitVec n) : ArmFull.Functions.IsZero x = decide (x.toNat = 0) := by
  change (x == Sail.BitVec.castWidth (BitVec.zero n)) = _
  rw [IsaWitness.ModelIface.Core.Export.sailLibLaws.castWidth_eq, Bool.eq_iff_iff]; simp [← BitVec.toNat_inj]

theorem expo_field (a : BitVec 64) : (Sail.BitVec.extractLsb a 62 52).toNat = expo a := rfl
theorem frac_field (a : BitVec 64) : (Sail.BitVec.extractLsb a 51 0).toNat = frac a := rfl
theorem isOnes_expo (a : BitVec 64) :
    ArmFull.Functions.IsOnes (Sail.BitVec.extractLsb a 62 52) = decide (expo a = 2047) := by
  change (Sail.BitVec.extractLsb a 62 52 == Sail.BitVec.castWidth (Sail.BitVec.castWidth (~~~(BitVec.zero 11)))) = _
  rw [IsaWitness.ModelIface.Core.Export.sailLibLaws.castWidth_eq, IsaWitness.ModelIface.Core.Export.sailLibLaws.castWidth_eq, Bool.eq_iff_iff, ← expo_field]; simp [← BitVec.toNat_inj]

theorem isZero_expo (a : BitVec 64) :
    ArmFull.Functions.IsZero (Sail.BitVec.extractLsb a 62 52) = decide (expo a = 0) := isZero_iff _

theorem isZero_frac (a : BitVec 64) :
    ArmFull.Functions.IsZero (Sail.BitVec.extractLsb a 51 0) = decide (frac a = 0) := isZero_iff _

theorem join1_ofBool (b : Bool) :
    BitVec.setWidth 1 (Sail.BitVec.join1 [BitVec.ofBool b]) = BitVec.ofBool b := by cases b <;> rfl

theorem sign_field (a : BitVec 64) :
    BitVec.setWidth 1 (Sail.BitVec.join1 [Sail.BitVec.access a 63]) = BitVec.ofBool (sign a) :=
  join1_ofBool (sign a)

theorem quiet_field (a : BitVec 64) :
    (BitVec.setWidth 1 (Sail.BitVec.join1 [Sail.BitVec.access (Sail.BitVec.extractLsb a 51 0) 51])
      == 1#1) = a.getLsbD 51 := by
  have h : (Sail.BitVec.extractLsb a 51 0).getLsbD 51 = a.getLsbD 51 := by
    show (BitVec.extractLsb 51 0 a).getLsbD 51 = _
    simp
  rw [← h]
  refine (congrArg (· == 1#1) (join1_ofBool ((Sail.BitVec.extractLsb a 51 0).getLsbD 51))).trans ?_
  cases (Sail.BitVec.extractLsb a 51 0).getLsbD 51 <;> rfl

theorem ofBool_one (b : Bool) : (BitVec.ofBool b == 1#1) = b := by cases b <;> rfl

theorem unpackBase_everyPath (a : BitVec 64) (P : ArmFull.FPType × BitVec 1 × Rat → Prop)
    (h : ∀ v : Rat, Unpacked a v → P (classOf a, BitVec.ofBool (sign a), v)) :
    EveryPath (unpackBase (real := Rat) .double a 0#64 true) P := by
  unfold unpackBase unpackBits
  have not16 : (Sail.BitVec.length a == 16) = false := rfl
  have not32 : (Sail.BitVec.length a == 32) = false := rfl
  simp only [not16, not32, Bool.false_and, Bool.false_or,
    Bool.false_eq_true, ite_false, Bool.or_false, fpcr0_FZ, fpcr0_FIZ, fpcr0_AH, bit01, Bool.and_false,
    everyPath_bind, everyPath_sample, everyPath_sampleTy, everyPath_alt, everyPath_pure, everyPath_map]
  refine (everyPath_sampleTy _ _ _ _).mpr fun _ => ?_
  intros
  refine (everyPath_sampleTy _ _ _ _).mpr fun _ => ?_
  simp only [isZero_expo, isZero_frac, expo_field, frac_field, isOnes_expo, sign_field, quiet_field, ofBool_one]
  have sgn : ∀ v w : Rat, (expo a ≠ 2047 → v = (mag a : Rat) * ulp) →
      (expo a = 2047 → frac a = 0 → v = modelInfinity) → w = (if sign a = true then ArmFull.neg_real v else v) →
      Unpacked a w := by
    intro v w h1 h2 hw
    subst hw
    constructor
    · intro h; rw [h1 h]; unfold val
      cases sign a
      · rfl
      · show -((mag a : Rat) * ulp) = ((-(mag a : Int) : Int) : Rat) * ulp
        rw [Rat.intCast_neg, Rat.intCast_natCast, Rat.neg_mul]
    · intro h h'; rw [h2 h h']; rfl
  by_cases he : expo a = 0
  · have h7 : expo a ≠ 2047 := by omega
    by_cases hf : frac a = 0
    · have k0 : classOf a = .FPType_Zero := by unfold classOf; simp only [he, hf, ite_true]
      rw [k0] at h
      simp only [decide_eq_true he, decide_eq_true hf, ite_true, everyPath_pure]
      refine h _ (sgn 0 _ (fun _ => ?_) (fun h => absurd h h7) rfl)
      unfold mag; rw [ite_eq_left he, hf]; exact (Rat.zero_mul _).symm
    · have k0 : classOf a = .FPType_Denormal := by unfold classOf; simp only [he, hf, ite_true, ite_false]
      rw [k0] at h
      simp only [decide_eq_true he, decide_eq_false hf, Bool.false_eq_true, ite_true, ite_false, everyPath_pure]
      refine h _ (sgn _ _ (fun _ => ?_) (fun h => absurd h h7) rfl)
      unfold mag ulp; rw [ite_eq_left he]
      exact denormal_value (frac a)
  · by_cases h7 : expo a = 2047
    · by_cases hf : frac a = 0
      · have k0 : classOf a = .FPType_Infinity := by
          unfold classOf; rw [ite_eq_right he, ite_eq_left h7, ite_eq_left hf]
        rw [k0] at h
        simp only [decide_eq_true h7, decide_eq_false he, decide_eq_true hf, Bool.false_eq_true,
          ite_true, ite_false, everyPath_pure]
        exact h _ (sgn _ _ (fun h => absurd h7 h) (fun _ _ => modelInfinity_eq.symm) rfl)
      · have k0 : classOf a = (if a.getLsbD 51 = true then .FPType_QNaN else .FPType_SNaN) := by
          unfold classOf; rw [ite_eq_right he, ite_eq_left h7, ite_eq_right hf]
        rw [k0] at h
        simp only [decide_eq_true h7, decide_eq_false he, decide_eq_false hf, Bool.false_eq_true,
          ite_true, ite_false, everyPath_pure]
        exact h _ (sgn _ _ (fun h => absurd h7 h) (fun _ h => absurd h hf) rfl)
    · have k0 : classOf a = .FPType_Nonzero := by
        unfold classOf; rw [ite_eq_right he, ite_eq_right h7]
      rw [k0] at h
      simp only [decide_eq_false h7, decide_eq_false he, Bool.false_eq_true, ite_false, everyPath_pure]
      refine h _ (sgn _ _ (fun _ => ?_) (fun h => absurd h h7) rfl)
      unfold mag ulp; rw [ite_eq_right he, ← normal_value _ _ he, ← zpow_sub]
      rfl

/-- The model's unpacking of a double with FPCR = 0: its class, its sign and a number as `Unpacked` says, on every path. -/
theorem unpack_everyPath (a : BitVec 64) (P : ArmFull.FPType × BitVec 1 × Rat → Prop)
    (h : ∀ v : Rat, Unpacked a v → P (classOf a, BitVec.ofBool (sign a), v)) :
    EveryPath (unpack (real := Rat) .double a 0#64) P := by
  unfold unpack
  simp only [everyPath_bind, everyPath_sample, everyPath_sampleTy, everyPath_pure, fpcr0_clear]
  refine (everyPath_sampleTy _ _ _ _).mpr fun _ => ?_
  intros
  exact unpackBase_everyPath a _ h

theorem natCast_le_iff {m n : Nat} : (m : Rat) ≤ n ↔ m ≤ n := by
  rw [← Rat.intCast_natCast, ← Rat.intCast_natCast, Rat.intCast_le_intCast]; omega
theorem natCast_lt_iff {m n : Nat} : (m : Rat) < n ↔ m < n := by
  rw [← Rat.intCast_natCast, ← Rat.intCast_natCast, Rat.intCast_lt_intCast]; omega

end IsaWitness.Release.Export.FpValue
end
