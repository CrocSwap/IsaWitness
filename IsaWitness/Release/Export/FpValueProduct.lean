/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Core.Export.SailLib
public import IsaWitness.Release.Export.FpValueOperands

/-! For multiplication and division we prove the signs of zeros and infinities and the rounding of finite results.
FPCR is zero. FPSR may change and these results say nothing about it. -/
@[expose] public section
namespace IsaWitness.Release.Export.FpValue
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.ScalarFP

theorem ofBool_xor (s t : Bool) : BitVec.ofBool s ^^^ BitVec.ofBool t = BitVec.ofBool (s != t) := by
  cases s <;> cases t <;> rfl
theorem inf_pack_signed (s : Bool) :
    infinity Format.double (BitVec.ofBool s) = pack64 s BinaryFormat.double.top := by cases s <;> rfl

theorem model_div (a b : Rat) : ArmFull.div_real a b = a / b := by
  change a * b⁻¹ = a / b
  grind

/-- Every multiplication path returns the bits of the rounded product. -/
theorem doubleMul_everyPath (a b : BitVec 64) :
    EveryPath (Forms.ScalarFP.fpMul (real := Rat) .double a b 0#64) (· = doubleMul a b) := by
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
    unfold doubleMul
    rw [ite_eq_left h]
  intro na nb hn
  simp only [Bool.not_false, dite_true, everyPath_bind, everyPath_ite, everyPath_dite,
    everyPath_map, everyPath_pure, everyPath_signal, trapEnabled_zero, true_and, processDenorms_everyPath,
    classOf_inf, classOf_zero, ofBool_xor, fpcr0_clear, castWidth64,
    show rounding 0#64 = .FPRounding_TIEEVEN from rfl,
    model_mul]
  have nn : ¬ (isNaN a || isNaN b) = true := by simp [na, nb]
  refine ⟨fun h => ?_, fun h => ⟨fun h1 => ?_, fun h1 => ⟨fun h2 => ?_, fun h2 => ?_⟩⟩⟩
  · refine (defaultNaN_everyPath _).mpr ?_
    unfold doubleMul; rw [ite_eq_right nn, isDoubleZero, isDoubleZero, ite_eq_left h]
  · unfold doubleMul; rw [ite_eq_right nn, isDoubleZero, isDoubleZero, ite_eq_right h, ite_eq_left h1]
    exact inf_pack_signed _
  · unfold doubleMul; rw [ite_eq_right nn, isDoubleZero, isDoubleZero, ite_eq_right h, ite_eq_right h1, ite_eq_left h2]
    exact zero_pack _
  · have ii : isInf a = false ∧ isInf b = false := by
      cases ia : isInf a <;> cases ib : isInf b <;> simp [ia, ib] at h1 ⊢
    refine (roundDouble_everyPath _ _).mono fun r hr => ?_
    unfold doubleMul
    rw [ite_eq_right nn, isDoubleZero, isDoubleZero, ite_eq_right h, ite_eq_right h1, ite_eq_right h2,
      finite_value ha na ii.1, finite_value hb nb ii.2]
    exact hr

/-- Every division path returns the bits of the rounded quotient, including division by zero. -/
theorem doubleDiv_everyPath (a b : BitVec 64) :
    EveryPath (Forms.ScalarFP.fpDiv (real := Rat) .double a b 0#64) (· = doubleDiv a b) := by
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
    unfold doubleDiv
    rw [ite_eq_left h]
  intro na nb hn
  simp only [Bool.not_false, dite_true, everyPath_bind, everyPath_ite, everyPath_dite,
    everyPath_map, everyPath_pure, everyPath_signal, trapEnabled_zero, true_and, processDenorms_everyPath,
    classOf_inf, classOf_zero, ofBool_xor, fpcr0_clear, castWidth64,
    show rounding 0#64 = .FPRounding_TIEEVEN from rfl,
    model_div]
  have nn : ¬ (isNaN a || isNaN b) = true := by simp [na, nb]
  refine ⟨fun h => ?_, fun h => ⟨fun h1 => ?_, fun h1 => ⟨fun h2 => ?_, fun h2 => ?_⟩⟩⟩
  · refine (defaultNaN_everyPath _).mpr ?_
    unfold doubleDiv; rw [ite_eq_right nn, isDoubleZero, isDoubleZero, ite_eq_left h]; exact ⟨fun _ => rfl, fun _ => rfl⟩
  · constructor <;> intro _ <;> unfold doubleDiv <;>
      rw [ite_eq_right nn, isDoubleZero, isDoubleZero, ite_eq_right h, ite_eq_left h1] <;>
      exact ⟨fun _ => inf_pack_signed _, fun _ => inf_pack_signed _⟩
  · unfold doubleDiv; rw [ite_eq_right nn, isDoubleZero, isDoubleZero, ite_eq_right h, ite_eq_right h1, ite_eq_left h2]
    exact ⟨fun _ => zero_pack _, fun _ => zero_pack _⟩
  · have ii : isInf a = false ∧ isInf b = false := by
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at h1 h2
      exact ⟨h1.1, h2.2⟩
    refine (roundDouble_everyPath _ _).mono fun r hr => ?_
    unfold doubleDiv
    rw [ite_eq_right nn, isDoubleZero, isDoubleZero, ite_eq_right h, ite_eq_right h1, ite_eq_right h2,
      finite_value ha na ii.1, finite_value hb nb ii.2]
    exact ⟨fun _ => hr, fun _ => hr⟩

end IsaWitness.Release.Export.FpValue
end
