/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.FpValueSingleWords
public import IsaWitness.Release.Export.FpValueSingleUnpack
public import IsaWitness.Release.Export.FpValueSingleRound
public import IsaWitness.Release.Export.FpValueSingleOperands
import IsaWitness.ModelIface.Core.Export.SailLib
import IsaWitness.Release.Export.FpValueProduct

/-! Multiplication and division combine signs for zeros and infinities as well.
FPCR = 0 throughout. FPSR may change and is outside these results. -/
@[expose] public section
namespace IsaWitness.Release.Export.FpValueSingle
set_option autoImplicit false
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.ScalarFP
open FpValue (EveryPath everyPath_bind everyPath_dite everyPath_ite everyPath_map
  everyPath_pure everyPath_refine everyPath_sample everyPath_signal fpcr0_clear model_div
  model_mul ofBool_xor trapEnabled_zero)

/-- Every multiplication path returns the bits of the rounded product. -/
theorem floatMul_everyPath (a b : BitVec 32) :
    EveryPath (Forms.ScalarFP.fpMul (real := Rat) .single a b 0#64) (· = floatMul a b) := by
  unfold Forms.ScalarFP.fpMul fpMulPrefix
  simp only [everyPath_bind, everyPath_sample, everyPath_map]
  intros
  unfold fpMulBody
  simp only [everyPath_bind]
  refine everyPath_refine _ _ _ (unpack_everyPath a _ fun va ha hca => ?_)
  refine everyPath_refine _ _ _ (unpack_everyPath b _ fun vb hb hcb => ?_)
  refine everyPath_refine _ _ _ (selectNaN_everyPath a b _ ?_ ?_)
  · intro h _
    simp only [Bool.not_true, Bool.false_eq_true, dite_false, everyPath_pure]
    unfold floatMul
    rw [ite_eq_left h]
  intro na nb hn
  simp only [Bool.not_false, dite_true, everyPath_bind, everyPath_ite, everyPath_dite,
    everyPath_map, everyPath_pure, everyPath_signal, trapEnabled_zero, true_and, processDenorms_everyPath,
    classOf_inf, classOf_zero, ofBool_xor, fpcr0_clear, castWidth32,
    show rounding 0#64 = .FPRounding_TIEEVEN from rfl,
    model_mul]
  have nn : ¬ (isNaN a || isNaN b) = true := by simp [na, nb]
  refine ⟨fun h => ?_, fun h => ⟨fun h1 => ?_, fun h1 => ⟨fun h2 => ?_, fun h2 => ?_⟩⟩⟩
  · refine (defaultNaN_everyPath _).mpr ?_
    unfold floatMul; rw [ite_eq_right nn, isFloatZero, isFloatZero, ite_eq_left h]
  · unfold floatMul; rw [ite_eq_right nn, isFloatZero, isFloatZero, ite_eq_right h, ite_eq_left h1]
    exact inf_pack_signed _
  · unfold floatMul; rw [ite_eq_right nn, isFloatZero, isFloatZero, ite_eq_right h, ite_eq_right h1, ite_eq_left h2]
    exact zero_pack _
  · have ii : isInf a = false ∧ isInf b = false := by
      cases ia : isInf a <;> cases ib : isInf b <;> simp [ia, ib] at h1 ⊢
    refine (roundFloat_everyPath _ _).mono fun r hr => ?_
    unfold floatMul
    rw [ite_eq_right nn, isFloatZero, isFloatZero, ite_eq_right h, ite_eq_right h1, ite_eq_right h2,
      finite_value ha na ii.1, finite_value hb nb ii.2]
    exact hr

/-- Every division path returns the bits of the rounded quotient, including division by zero. -/
theorem floatDiv_everyPath (a b : BitVec 32) :
    EveryPath (Forms.ScalarFP.fpDiv (real := Rat) .single a b 0#64) (· = floatDiv a b) := by
  unfold Forms.ScalarFP.fpDiv fpDivPrefix
  simp only [everyPath_bind, everyPath_sample, everyPath_map]
  intros
  unfold fpDivBody
  simp only [everyPath_bind]
  refine everyPath_refine _ _ _ (unpack_everyPath a _ fun va ha hca => ?_)
  refine everyPath_refine _ _ _ (unpack_everyPath b _ fun vb hb hcb => ?_)
  refine everyPath_refine _ _ _ (selectNaN_everyPath a b _ ?_ ?_)
  · intro h _
    simp only [Bool.not_true, Bool.false_eq_true, dite_false, everyPath_pure]
    unfold floatDiv
    rw [ite_eq_left h]
  intro na nb hn
  simp only [Bool.not_false, dite_true, everyPath_bind, everyPath_ite, everyPath_dite,
    everyPath_map, everyPath_pure, everyPath_signal, trapEnabled_zero, true_and, processDenorms_everyPath,
    classOf_inf, classOf_zero, ofBool_xor, fpcr0_clear, castWidth32,
    show rounding 0#64 = .FPRounding_TIEEVEN from rfl,
    model_div]
  have nn : ¬ (isNaN a || isNaN b) = true := by simp [na, nb]
  refine ⟨fun h => ?_, fun h => ⟨fun h1 => ?_, fun h1 => ⟨fun h2 => ?_, fun h2 => ?_⟩⟩⟩
  · refine (defaultNaN_everyPath _).mpr ?_
    unfold floatDiv; rw [ite_eq_right nn, isFloatZero, isFloatZero, ite_eq_left h]; exact ⟨fun _ => rfl, fun _ => rfl⟩
  · constructor <;> intro _ <;> unfold floatDiv <;>
      rw [ite_eq_right nn, isFloatZero, isFloatZero, ite_eq_right h, ite_eq_left h1] <;>
      exact ⟨fun _ => inf_pack_signed _, fun _ => inf_pack_signed _⟩
  · unfold floatDiv; rw [ite_eq_right nn, isFloatZero, isFloatZero, ite_eq_right h, ite_eq_right h1, ite_eq_left h2]
    exact ⟨fun _ => zero_pack _, fun _ => zero_pack _⟩
  · have ii : isInf a = false ∧ isInf b = false := by
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at h1 h2
      exact ⟨h1.1, h2.2⟩
    refine (roundFloat_everyPath _ _).mono fun r hr => ?_
    unfold floatDiv
    rw [ite_eq_right nn, isFloatZero, isFloatZero, ite_eq_right h, ite_eq_right h1, ite_eq_right h2,
      finite_value ha na ii.1, finite_value hb nb ii.2]
    exact ⟨fun _ => hr, fun _ => hr⟩

end IsaWitness.Release.Export.FpValueSingle
end
