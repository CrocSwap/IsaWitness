/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.ScalarFpBridgeSpecial
public import IsaWitness.Release.FormsStep.ScalarFpBridgeRound

/-! # `Release.FormsStep.ScalarFpBridgeMinMax`: `EffectsEq` for FP arithmetic primitives (D1078) -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384

namespace IsaWitness.Release.FormsStep.ScalarFpBridgeMinMax
open IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.FormsStep
open IsaWitness.Release.FormsStep.ScalarFpKit
open IsaWitness.Release.FormsStep.ScalarFpBridgeUnpack
open IsaWitness.Release.FormsStep.ScalarFpBridgeSpecial
open IsaWitness.Release.FormsStep.ScalarFpBridgeRound

private theorem checkedOperand_iff {real : Type} [IsaWitness.ModelIface.Model.SailReal real]
    (a : ArmFull.FPType × BitVec 1 × real) :
    Forms.ScalarFP.checkedOperand (a.1, a.2.2) ↔
    FpUnpackBounds.checkedOperand (a.1, a.2.2) := by
  unfold Forms.ScalarFP.checkedOperand Forms.ScalarFP.withinFinite
    FpUnpackBounds.checkedOperand FpUnpackBounds.withinFinite
  constructor <;> intro ⟨h1, h2⟩ <;> refine ⟨fun hf => (h1 hf).elim fun b => ⟨?_⟩, h2⟩ <;>
    exact ⟨b.numerator, b.denominator, b.positive, b.numerator_fits, b.denominator_fits,
      b.represents⟩

local macro "solve_arith" : tactic => `(tactic|
  repeat (first
    | exact effectsEq_pure _
    | exact effectsEq_alternate
    | exact effectsEq_ask_aarch32
    | exact effectsEq_ask_streaming
    | exact effectsEq_ask_fullA64
    | exact effectsEq_markUnderflow
    | exact effectsEq_markTinyRound _
    | exact effectsEq_sample _ _ _ _ _
    | exact effectsEq_signal _ _
    | exact effectsEq_raise _
    | exact defaultNaN_eq _ _
    | exact unpack_eq _ _ _
    | exact unpackWithExceptions_eq _ _ _ _
    | exact processDenorms_eq _ _ _ _
    | exact processDenorms3_eq _ _ _ _ _
    | exact processNaNs_eq _ _ _ _ _ _ _
    | exact processNaNs3_eq _ _ _ _ _ _ _ _ _
    | exact round_eq _ _ _ _ _ _ _
    | apply effectsEq_refine_bind
    | exact checkedOperand_iff
    | exact fun _ => Iff.rfl
    | apply effectsEq_bind
    | apply effectsEq_seqRight
    | apply effectsEq_map
    | apply effectsEq_bump
    | apply effectsEq_ite
    | apply effectsEq_dite
    | apply effectsEq_prod_cases
    | apply effectsEq_option_cases
    | intro _))

private theorem bumpAll_eq {α : Type} (sites : List Nat)
    {m₁ : Forms.ScalarFP.Effects α} {m₂ : FpEffects.Effects α} (hm : EffectsEq m₁ m₂) :
    EffectsEq (Forms.ScalarFP.MinMax.bumpAll sites m₁) (ScalarFpMinMax.bumpAll sites m₂) := by
  induction sites with
  | nil => exact hm
  | cons s rest ih => exact effectsEq_bump s ih

private theorem minMaxFinish_eq {real : Type} [IsaWitness.ModelIface.Model.SailReal real]
    [IsaWitness.ModelIface.Model.SailReal.Laws real]
    (fmt : Forms.ScalarFP.Format) (minimum alt : Bool)
    (a : ArmFull.FPType × BitVec 1 × real) (b : ArmFull.FPType × BitVec 1 × real)
    (pa₁ : Forms.ScalarFP.checkedOperand (a.1, a.2.2))
    (pa₂ : FpUnpackBounds.checkedOperand (a.1, a.2.2))
    (pb₁ : Forms.ScalarFP.checkedOperand (b.1, b.2.2))
    (pb₂ : FpUnpackBounds.checkedOperand (b.1, b.2.2))
    (fpcr : BitVec 64)
    (h₁ : ¬Forms.ScalarFP.IsNaN a.1 ∧ ¬Forms.ScalarFP.IsNaN b.1)
    (h₂ : ¬FpSpecial.IsNaN a.1 ∧ ¬FpSpecial.IsNaN b.1) :
    ∀ k, (Forms.ScalarFP.MinMax.finish (real := real) fmt minimum alt
      ⟨a, pa₁⟩ ⟨b, pb₁⟩ fpcr h₁).lower k =
      (ScalarFpMinMax.finish (real := real) (toFormat fmt) minimum alt
        ⟨a, pa₂⟩ ⟨b, pb₂⟩ fpcr h₂).lower
        (fun v => k (cast (by cases fmt <;> rfl) v)) := by
  have hfin : Forms.ScalarFP.MinMax.finishSites minimum = ScalarFpMinMax.finishSites minimum := by
    cases minimum <;> rfl
  cases fmt <;> (
    intro k
    unfold Forms.ScalarFP.MinMax.finish ScalarFpMinMax.finish
      Forms.ScalarFP.MinMax.select ScalarFpMinMax.select toFormat
    rw [hfin]
    exact bumpAll_eq _ (by
      rcases Bool.eq_false_or_eq_true
        (ScalarFpMinMax.wins minimum a.2.2 b.2.2) with hsel | hsel <;>
        (simp only [show Forms.ScalarFP.MinMax.wins = ScalarFpMinMax.wins from rfl,
          hsel, Bool.false_eq_true, ↓reduceIte]; solve_arith)) k)

public theorem fpMaxMinBase_eq {real : Type} [IsaWitness.ModelIface.Model.SailReal real]
    [IsaWitness.ModelIface.Model.SailReal.Laws real]
    (fmt : Forms.ScalarFP.Format) (minimum alt : Bool)
    (op1 op2 : BitVec fmt.bits) (fpcr : BitVec 64) :
    ∀ k, (Forms.ScalarFP.MinMax.base (real := real) fmt minimum alt op1 op2 fpcr).lower k =
      (ScalarFpMinMax.base (real := real) (toFormat fmt) minimum alt
        (by cases fmt <;> exact op1) (by cases fmt <;> exact op2) fpcr).lower
        (fun v => k (cast (by cases fmt <;> rfl) v)) := by
  have hpre : Forms.ScalarFP.MinMax.prefixSites minimum = ScalarFpMinMax.prefixSites minimum := by
    cases minimum <;> rfl
  cases fmt
  · intro k
    unfold Forms.ScalarFP.MinMax.base ScalarFpMinMax.base toFormat
    rw [hpre]
    exact bumpAll_eq _ (by
      unfold Forms.ScalarFP.MinMax.afterUnpack ScalarFpMinMax.afterUnpack
      solve_arith
      · exact minMaxFinish_eq .half _ _ _ _ _ _ _ _ _ _ _ _
      · exact fun _ => effectsEq_pure _) k
  · intro k
    unfold Forms.ScalarFP.MinMax.base ScalarFpMinMax.base toFormat
    rw [hpre]
    exact bumpAll_eq _ (by
      unfold Forms.ScalarFP.MinMax.afterUnpack ScalarFpMinMax.afterUnpack
      solve_arith
      · exact minMaxFinish_eq .single _ _ _ _ _ _ _ _ _ _ _ _
      · exact fun _ => effectsEq_pure _) k
  · intro k
    unfold Forms.ScalarFP.MinMax.base ScalarFpMinMax.base toFormat
    rw [hpre]
    exact bumpAll_eq _ (by
      unfold Forms.ScalarFP.MinMax.afterUnpack ScalarFpMinMax.afterUnpack
      solve_arith
      · exact minMaxFinish_eq .double _ _ _ _ _ _ _ _ _ _ _ _
      · exact fun _ => effectsEq_pure _) k

public theorem fpMaxMin_eq {real : Type} [IsaWitness.ModelIface.Model.SailReal real]
    [IsaWitness.ModelIface.Model.SailReal.Laws real]
    (fmt : Forms.ScalarFP.Format) (minimum numeric : Bool)
    (op1 op2 : BitVec fmt.bits) (fpcr : BitVec 64) :
    ∀ k, (Forms.ScalarFP.MinMax.value (real := real) fmt minimum numeric op1 op2 fpcr).lower k =
      (ScalarFpMinMax.value (real := real) (toFormat fmt) minimum numeric
        (by cases fmt <;> exact op1) (by cases fmt <;> exact op2) fpcr).lower
        (fun v => k (cast (by cases fmt <;> rfl) v)) := by
  have hnum : Forms.ScalarFP.MinMax.numberSites minimum = ScalarFpMinMax.numberSites minimum := by
    cases minimum <;> rfl
  cases fmt <;> cases numeric
  all_goals
    intro k
    unfold Forms.ScalarFP.MinMax.value ScalarFpMinMax.value
      Forms.ScalarFP.MinMax.alternateControl ScalarFpMinMax.alternateControl toFormat
    dsimp only [Bool.false_eq_true, ↓reduceIte]
  · exact (by solve_arith; all_goals exact fpMaxMinBase_eq .half _ _ _ _ _ _ : EffectsEq _ _) k
  · rw [hnum]
    exact bumpAll_eq _ (by solve_arith; all_goals exact fpMaxMinBase_eq .half _ _ _ _ _ _) k
  · exact (by solve_arith; all_goals exact fpMaxMinBase_eq .single _ _ _ _ _ _ : EffectsEq _ _) k
  · rw [hnum]
    exact bumpAll_eq _ (by solve_arith; all_goals exact fpMaxMinBase_eq .single _ _ _ _ _ _) k
  · exact (by solve_arith; all_goals exact fpMaxMinBase_eq .double _ _ _ _ _ _ : EffectsEq _ _) k
  · rw [hnum]
    exact bumpAll_eq _ (by solve_arith; all_goals exact fpMaxMinBase_eq .double _ _ _ _ _ _) k

end IsaWitness.Release.FormsStep.ScalarFpBridgeMinMax
