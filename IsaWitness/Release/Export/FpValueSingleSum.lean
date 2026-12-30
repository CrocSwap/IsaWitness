/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.FpValueSingleWords
public import IsaWitness.Release.Export.FpValueSingleUnpack
public import IsaWitness.Release.Export.FpValueSingleRound
public import IsaWitness.Release.Export.FpValueSingleOperands
import IsaWitness.ModelIface.Core.Export.SailLib
import IsaWitness.Release.Export.FpValueSum

/-! Addition and subtraction choose the zero sign before rounding nonzero sums.
FPCR = 0 throughout. FPSR may change and is outside these results. -/
@[expose] public section
namespace IsaWitness.Release.Export.FpValueSingle
set_option autoImplicit false
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.ScalarFP
open FpValue (EveryPath everyPath_bind everyPath_dite everyPath_ite everyPath_map everyPath_pure
  everyPath_refine everyPath_sample everyPath_signal fpcr0_clear model_add model_eq
  model_sub ofBool_beq ofBool_compl ofBool_one ofBool_zero real_zero
  tie_not_down trapEnabled_zero two_pow_ne)

private theorem scaled_zero (x : Int) : (x : Rat) * ulp = 0 ↔ x = 0 := by
  constructor
  · intro h
    have m := congrArg (fun y : Rat => y * 2^149) h
    rw [Rat.mul_assoc, show ulp * 2 ^ 149 = 1 from Rat.inv_mul_cancel _ (two_pow_ne 149),
      Rat.mul_one, Rat.zero_mul] at m
    rw [← Rat.floor_intCast x, m]
    rfl
  · rintro rfl
    exact Rat.zero_mul _

private theorem val_eq_zero (a : BitVec 32) : toRat a = 0 ↔ mag a = 0 := by
  change (val a : Rat) * ulp = 0 ↔ _
  rw [scaled_zero]
  unfold val
  split <;> omega

private theorem add_zero_sign (a b : BitVec 32) (eq : toRat a + toRat b = 0)
    (h : ¬ (decide (mag a = 0) && decide (mag b = 0) && sign a == sign b) = true) :
    (sign a && sign b) = false := by
  cases sa : sign a <;> cases sb : sign b <;> try rfl
  exfalso
  change (val a : Rat) * ulp + (val b : Rat) * ulp = 0 at eq
  have diff : (val a : Rat) * ulp + (val b : Rat) * ulp = ((val a + val b : Int) : Rat) * ulp := by
    rw [Rat.intCast_add, Rat.add_mul]
  rw [diff, scaled_zero] at eq
  unfold val at eq
  simp only [sa, sb, ite_true] at eq
  apply h
  rw [sa, sb, decide_eq_true (show mag a = 0 by omega), decide_eq_true (show mag b = 0 by omega)]
  rfl

private theorem sub_zero (a b : BitVec 32) (eq : toRat a - toRat b = 0)
    (h : ¬ (decide (mag a = 0) && decide (mag b = 0) && sign a != sign b) = true) :
    (sign a && !sign b) = false := by
  cases sa : sign a <;> cases sb : sign b <;> try rfl
  exfalso
  change (val a : Rat) * ulp - (val b : Rat) * ulp = 0 at eq
  have diff : (val a : Rat) * ulp - (val b : Rat) * ulp = ((val a + -val b : Int) : Rat) * ulp := by
    rw [Rat.intCast_add, Rat.intCast_neg, Rat.add_mul, Rat.neg_mul]
    grind
  rw [diff, scaled_zero] at eq
  unfold val at eq
  simp only [sa, sb, ite_true, Bool.false_eq_true, ite_false] at eq
  apply h
  rw [sa, sb, decide_eq_true (show mag a = 0 by omega), decide_eq_true (show mag b = 0 by omega)]
  rfl

/-- Every addition path returns the bits of the rounded sum, including the chosen NaN. -/
theorem floatAdd_everyPath (a b : BitVec 32) :
    EveryPath (Forms.ScalarFP.fpAdd (real := Rat) .single a b 0#64 true) (· = floatAdd a b) := by
  unfold Forms.ScalarFP.fpAdd fpAddPrefix
  simp only [everyPath_bind, everyPath_sample, everyPath_map]
  intros
  unfold fpAddBody
  simp only [everyPath_bind]
  refine everyPath_refine _ _ _ (unpackWithExceptions_everyPath a _ fun va ha hca => ?_)
  refine everyPath_refine _ _ _ (unpackWithExceptions_everyPath b _ fun vb hb hcb => ?_)
  refine everyPath_refine _ _ _ (selectNaN_everyPath a b _ ?_ ?_)
  · intro h _
    simp only [Bool.not_true, Bool.false_eq_true, dite_false, everyPath_pure]
    unfold floatAdd
    rw [ite_eq_left h]
  intro na nb hn
  simp only [ite_false, ite_true, Bool.not_false, dite_true, everyPath_bind, everyPath_ite, everyPath_dite,
    everyPath_map, everyPath_pure, everyPath_signal, trapEnabled_zero, true_and, processDenorms_everyPath,
    classOf_inf, classOf_zero, ofBool_zero, ofBool_one, ofBool_compl, ofBool_beq, fpcr0_clear, castWidth32,
    show rounding 0#64 = .FPRounding_TIEEVEN from rfl,
    tie_not_down, model_add, model_eq, real_zero, Bool.false_eq_true]
  have nn : ¬ (isNaN a || isNaN b) = true := by simp [na, nb]
  refine ⟨fun h => ?_, fun h => ⟨fun h1 => ?_, fun h1 => ⟨fun h2 => ?_, fun h2 =>
    ⟨fun h3 => ?_, fun h3 => ⟨fun h4 => ?_, fun h4 => ?_⟩⟩⟩⟩⟩
  · refine (defaultNaN_everyPath _).mpr ?_
    unfold floatAdd; rw [ite_eq_right nn, ite_eq_left h]
  · unfold floatAdd; rw [ite_eq_right nn, ite_eq_right h, ite_eq_left h1]; rfl
  · unfold floatAdd; rw [ite_eq_right nn, ite_eq_right h, ite_eq_right h1, ite_eq_left h2]; rfl
  all_goals
    have ii : isInf a = false ∧ isInf b = false := by
      cases ia : isInf a <;> cases ib : isInf b <;> simp [ia, ib] at h1 h2 ⊢ <;> grind
    have ea := finite_value ha na ii.1
    have eb := finite_value hb nb ii.2
  · rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff] at h3
    unfold floatAdd
    rw [ite_eq_right nn, ite_eq_right h, ite_eq_right h1, ite_eq_right h2]
    rw [(val_eq_zero a).mpr h3.1.1, (val_eq_zero b).mpr h3.1.2, show (0 : Rat) + 0 = 0 by grind, ite_eq_left rfl]
    have s : (sign a && sign b) = sign a := by
      have := h3.2; cases ha : sign a <;> cases hb : sign b <;> grind
    rw [s]; exact zero_pack _
  · have z : toRat a + toRat b = 0 := by rw [ea, eb]; exact of_decide_eq_true h4
    unfold floatAdd
    rw [ite_eq_right nn, ite_eq_right h, ite_eq_right h1, ite_eq_right h2]
    simp only [ite_eq_left z, add_zero_sign a b z h3]
    exact zero_pack false
  · refine (roundFloat_everyPath _ _).mono fun r hr => ?_
    have nz : ¬ va + vb = 0 := fun e => h4 (decide_eq_true e)
    unfold floatAdd
    rw [ite_eq_right nn, ite_eq_right h, ite_eq_right h1, ite_eq_right h2]
    simp only [ea, eb, ite_eq_right nz]
    exact hr

/-- Every subtraction path returns the bits of the rounded difference, including the chosen NaN. -/
theorem floatSub_everyPath (a b : BitVec 32) :
    EveryPath (Forms.ScalarFP.fpSub (real := Rat) .single a b 0#64 true) (· = floatSub a b) := by
  unfold Forms.ScalarFP.fpSub fpSubPrefix
  simp only [everyPath_bind, everyPath_sample, everyPath_map]
  intros
  unfold fpSubBody
  simp only [everyPath_bind]
  refine everyPath_refine _ _ _ (unpackWithExceptions_everyPath a _ fun va ha hca => ?_)
  refine everyPath_refine _ _ _ (unpackWithExceptions_everyPath b _ fun vb hb hcb => ?_)
  refine everyPath_refine _ _ _ (selectNaN_everyPath a b _ ?_ ?_)
  · intro h _
    simp only [Bool.not_true, Bool.false_eq_true, dite_false, everyPath_pure]
    unfold floatSub
    rw [ite_eq_left h]
  intro na nb hn
  simp only [ite_false, ite_true, Bool.not_false, dite_true, everyPath_bind, everyPath_ite, everyPath_dite,
    everyPath_map, everyPath_pure, everyPath_signal, trapEnabled_zero, true_and, processDenorms_everyPath,
    classOf_inf, classOf_zero, ofBool_zero, ofBool_one, ofBool_compl, ofBool_beq, fpcr0_clear, castWidth32,
    show rounding 0#64 = .FPRounding_TIEEVEN from rfl,
    tie_not_down, model_sub, model_eq, real_zero, Bool.false_eq_true]
  have nn : ¬ (isNaN a || isNaN b) = true := by simp [na, nb]
  refine ⟨fun h => ?_, fun h => ⟨fun h1 => ?_, fun h1 => ⟨fun h2 => ?_, fun h2 =>
    ⟨fun h3 => ?_, fun h3 => ⟨fun h4 => ?_, fun h4 => ?_⟩⟩⟩⟩⟩
  · refine (defaultNaN_everyPath _).mpr ?_
    unfold floatSub; rw [ite_eq_right nn, ite_eq_left h]
  · unfold floatSub; rw [ite_eq_right nn, ite_eq_right h, ite_eq_left h1]; rfl
  · unfold floatSub; rw [ite_eq_right nn, ite_eq_right h, ite_eq_right h1, ite_eq_left h2]; rfl
  all_goals
    have ii : isInf a = false ∧ isInf b = false := by
      cases ia : isInf a <;> cases ib : isInf b <;> simp [ia, ib] at h1 h2 ⊢ <;> grind
    have ea := finite_value ha na ii.1
    have eb := finite_value hb nb ii.2
  · rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff] at h3
    unfold floatSub
    rw [ite_eq_right nn, ite_eq_right h, ite_eq_right h1, ite_eq_right h2]
    rw [(val_eq_zero a).mpr h3.1.1, (val_eq_zero b).mpr h3.1.2, show (0 : Rat) - 0 = 0 by grind, ite_eq_left rfl]
    have s : (sign a && !sign b) = sign a := by
      have := h3.2; cases ha : sign a <;> cases hb : sign b <;> grind
    rw [s]; exact zero_pack _
  · have z : toRat a - toRat b = 0 := by rw [ea, eb]; exact of_decide_eq_true h4
    unfold floatSub
    rw [ite_eq_right nn, ite_eq_right h, ite_eq_right h1, ite_eq_right h2]
    simp only [ite_eq_left z, sub_zero a b z h3]
    exact zero_pack false
  · refine (roundFloat_everyPath _ _).mono fun r hr => ?_
    have nz : ¬ va - vb = 0 := fun e => h4 (decide_eq_true e)
    unfold floatSub
    rw [ite_eq_right nn, ite_eq_right h, ite_eq_right h1, ite_eq_right h2]
    simp only [ea, eb, ite_eq_right nz]
    exact hr

end IsaWitness.Release.Export.FpValueSingle
end
