/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Core.Export.SailLib
public import IsaWitness.Release.Export.FpValueSingleWords

/-! Unpacking a float recovers its class, sign and exact finite value.
FPCR = 0 throughout. FPSR may change and is outside these results. -/
@[expose] public section
namespace IsaWitness.Release.Export.FpValueSingle
set_option autoImplicit false
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.ScalarFP
open FpValue (EveryPath bit01 cast_two_pow everyPath_alt everyPath_bind
  everyPath_pure everyPath_sample everyPath_sampleTy fpcr0_AH fpcr0_FIZ fpcr0_FZ
  fpcr0_clear isZero_iff join1_ofBool modelInfinity modelInfinity_eq ofBool_one
  pow_add' two_pow_ne zpow_sub)

/-- The class that the model gives to a float with FPCR = 0. -/
def classOf (a : BitVec 32) : ArmFull.FPType :=
  if expo a = 0 then (if frac a = 0 then .FPType_Zero else .FPType_Denormal)
  else if expo a = 255 then
    (if frac a = 0 then .FPType_Infinity else if a.getLsbD 22 then .FPType_QNaN else .FPType_SNaN)
  else .FPType_Nonzero

/-- The smallest positive float is 2^(-149). -/
noncomputable def ulp : Rat := (2 ^ 149 : Rat)⁻¹

/-- Unpacking gives the exact finite value, a signed bound for infinity and zero for a NaN. -/
structure Unpacked (a : BitVec 32) (v : Rat) : Prop where
  finite : expo a ≠ 255 → v = (val a : Rat) * ulp
  inf : expo a = 255 → frac a = 0 → v = if sign a then - modelInfinity else modelInfinity
  nan : expo a = 255 → frac a ≠ 0 → v = 0

theorem normal_value (e f : Nat) (he : e ≠ 0) :
    (2 : Rat) ^ e * ((2 : Rat) ^ 127)⁻¹ * (1 + (f : Rat) * ((2 : Rat) ^ 23)⁻¹)
      = (((2 ^ 23 + f) * 2 ^ (e - 1) : Nat) : Rat) * ((2 : Rat) ^ 149)⁻¹ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he
  have h1 := two_pow_ne 127
  have h2 := two_pow_ne 22
  rw [Rat.natCast_mul, Rat.natCast_add, cast_two_pow, cast_two_pow,
    show d.succ - 1 = d from rfl, Rat.pow_succ, show (149 : Nat) = 127 + 22 from rfl,
    show (23 : Nat) = 22 + 1 from rfl, pow_add' 127, Rat.pow_succ 2 22]
  generalize (2 : Rat) ^ 127 = A at *
  generalize (2 : Rat) ^ 22 = B at *
  generalize (2 : Rat) ^ d = D at *
  grind

theorem denormal_value (f : Nat) :
    ((2 : Rat) ^ 126)⁻¹ * ((f : Rat) * ((2 : Rat) ^ 23)⁻¹) = (f : Rat) * ((2 : Rat) ^ 149)⁻¹ := by
  have h1 := two_pow_ne 126
  have h2 := two_pow_ne 23
  rw [show (149 : Nat) = 126 + 23 from rfl, pow_add' 126]
  generalize (2 : Rat) ^ 126 = A at *
  generalize (2 : Rat) ^ 23 = B at *
  grind

theorem expo_field (a : BitVec 32) : (Sail.BitVec.extractLsb a 30 23).toNat = expo a := rfl
theorem frac_field (a : BitVec 32) : (Sail.BitVec.extractLsb a 22 0).toNat = frac a := rfl
theorem isOnes_expo (a : BitVec 32) :
    ArmFull.Functions.IsOnes (Sail.BitVec.extractLsb a 30 23) = decide (expo a = 255) := by
  change (Sail.BitVec.extractLsb a 30 23 == Sail.BitVec.castWidth (Sail.BitVec.castWidth (~~~(BitVec.zero 8)))) = _
  rw [IsaWitness.ModelIface.Core.Export.sailLibLaws.castWidth_eq, IsaWitness.ModelIface.Core.Export.sailLibLaws.castWidth_eq, Bool.eq_iff_iff, ← expo_field]; simp [← BitVec.toNat_inj]

theorem isZero_expo (a : BitVec 32) :
    ArmFull.Functions.IsZero (Sail.BitVec.extractLsb a 30 23) = decide (expo a = 0) := isZero_iff _

theorem isZero_frac (a : BitVec 32) :
    ArmFull.Functions.IsZero (Sail.BitVec.extractLsb a 22 0) = decide (frac a = 0) := isZero_iff _

theorem sign_field (a : BitVec 32) :
    BitVec.setWidth 1 (Sail.BitVec.join1 [Sail.BitVec.access a 31]) = BitVec.ofBool (sign a) :=
  join1_ofBool (sign a)

theorem quiet_field (a : BitVec 32) :
    (BitVec.setWidth 1 (Sail.BitVec.join1 [Sail.BitVec.access (Sail.BitVec.extractLsb a 22 0) 22])
      == 1#1) = a.getLsbD 22 := by
  have h : (Sail.BitVec.extractLsb a 22 0).getLsbD 22 = a.getLsbD 22 := by
    show (BitVec.extractLsb 22 0 a).getLsbD 22 = _
    simp
  rw [← h]
  refine (congrArg (· == 1#1) (join1_ofBool ((Sail.BitVec.extractLsb a 22 0).getLsbD 22))).trans ?_
  cases (Sail.BitVec.extractLsb a 22 0).getLsbD 22 <;> rfl

/-- The base operation extracts the class, sign and value on every path. -/
theorem unpackBase_everyPath (a : BitVec 32) (P : ArmFull.FPType × BitVec 1 × Rat → Prop)
    (h : ∀ v : Rat, Unpacked a v → P (classOf a, BitVec.ofBool (sign a), v)) :
    EveryPath (unpackBase (real := Rat) .single a 0#64 true) P := by
  unfold unpackBase unpackBits
  have not16 : (Sail.BitVec.length a == 16) = false := rfl
  have is32 : (Sail.BitVec.length a == 32) = true := rfl
  simp only [not16, is32, ite_true, Bool.false_and,
    Bool.false_eq_true, ite_false, Bool.or_false, fpcr0_FZ, fpcr0_FIZ, fpcr0_AH, bit01, Bool.and_false,
    everyPath_bind, everyPath_sample, everyPath_alt, everyPath_pure]
  refine (everyPath_sampleTy _ _ _ _).mpr fun _ => ?_
  intros
  refine (everyPath_sampleTy _ _ _ _).mpr fun _ => ?_
  intro _ _
  simp only [isZero_expo, isZero_frac, expo_field, frac_field, isOnes_expo, sign_field, ofBool_one]
  have sgn : ∀ v w : Rat, (expo a ≠ 255 → v = (mag a : Rat) * ulp) →
      (expo a = 255 → frac a = 0 → v = modelInfinity) →
      (expo a = 255 → frac a ≠ 0 → v = 0) → w = (if sign a = true then ArmFull.neg_real v else v) →
      Unpacked a w := by
    intro v w h1 h2 h3 hw
    subst hw
    constructor
    · intro h; rw [h1 h]; unfold val
      cases sign a
      · rfl
      · show -((mag a : Rat) * ulp) = ((-(mag a : Int) : Int) : Rat) * ulp
        rw [Rat.intCast_neg, Rat.intCast_natCast, Rat.neg_mul]
    · intro h h'; rw [h2 h h']; rfl
    · intro h f; rw [h3 h f]; cases sign a <;> rfl
  by_cases he : expo a = 0
  · have h7 : expo a ≠ 255 := by omega
    by_cases hf : frac a = 0
    · have k0 : classOf a = .FPType_Zero := by unfold classOf; simp only [he, hf, ite_true]
      rw [k0] at h
      simp only [decide_eq_true he, decide_eq_true hf, ite_true, everyPath_pure]
      refine h _ (sgn 0 _ (fun _ => ?_) (fun h => absurd h h7) (fun h => absurd h h7) rfl)
      unfold mag; rw [ite_eq_left he, hf]; exact (Rat.zero_mul _).symm
    · have k0 : classOf a = .FPType_Denormal := by unfold classOf; simp only [he, hf, ite_true, ite_false]
      rw [k0] at h
      simp only [decide_eq_true he, decide_eq_false hf, Bool.false_eq_true, ite_true, ite_false, everyPath_pure]
      refine h _ (sgn _ _ (fun _ => ?_) (fun h => absurd h h7) (fun h => absurd h h7) rfl)
      unfold mag ulp; rw [ite_eq_left he]
      exact denormal_value (frac a)
  · by_cases h7 : expo a = 255
    · by_cases hf : frac a = 0
      · have k0 : classOf a = .FPType_Infinity := by
          unfold classOf; rw [ite_eq_right he, ite_eq_left h7, ite_eq_left hf]
        rw [k0] at h
        simp only [decide_eq_true h7, decide_eq_false he, decide_eq_true hf, Bool.false_eq_true,
          ite_true, ite_false, everyPath_pure]
        exact h _ (sgn _ _ (fun h => absurd h7 h) (fun _ _ => modelInfinity_eq.symm)
          (fun _ bad => absurd hf bad) rfl)
      · have k0 : classOf a = (if a.getLsbD 22 = true then .FPType_QNaN else .FPType_SNaN) := by
          unfold classOf; rw [ite_eq_right he, ite_eq_left h7, ite_eq_right hf]
        rw [k0] at h
        simp only [decide_eq_true h7, decide_eq_false he, decide_eq_false hf, Bool.false_eq_true,
          ite_true, ite_false, everyPath_pure]
        rw [← quiet_field a] at h
        exact h _ (sgn 0 _ (fun h => absurd h7 h) (fun _ h => absurd h hf) (fun _ _ => rfl) rfl)
    · have k0 : classOf a = .FPType_Nonzero := by
        unfold classOf; rw [ite_eq_right he, ite_eq_right h7]
      rw [k0] at h
      simp only [decide_eq_false h7, decide_eq_false he, Bool.false_eq_true, ite_false, everyPath_pure]
      refine h _ (sgn _ _ (fun _ => ?_) (fun h => absurd h h7) (fun h => absurd h h7) rfl)
      unfold mag ulp; rw [ite_eq_right he, ← normal_value _ _ he, ← zpow_sub]
      rfl

/-- The model's unpacking of a float with FPCR = 0: its class, its sign and a number as `Unpacked` says, on every path. -/
theorem unpack_everyPath (a : BitVec 32) (P : ArmFull.FPType × BitVec 1 × Rat → Prop)
    (h : ∀ v : Rat, Unpacked a v → P (classOf a, BitVec.ofBool (sign a), v)) :
    EveryPath (unpack (real := Rat) .single a 0#64) P := by
  unfold unpack
  simp only [everyPath_bind, everyPath_sample, everyPath_pure, fpcr0_clear]
  refine (everyPath_sampleTy _ _ _ _).mpr fun _ => ?_
  intros
  exact unpackBase_everyPath a _ h

end IsaWitness.Release.Export.FpValueSingle
end
