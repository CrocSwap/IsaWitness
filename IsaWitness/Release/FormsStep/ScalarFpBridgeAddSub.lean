/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.ScalarFpBridgeSpecial
public import IsaWitness.Release.FormsStep.ScalarFpBridgeRound

/-! # `Release.FormsStep.ScalarFpBridgeAddSub`: `EffectsEq` for FP arithmetic primitives (D1078) -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384

namespace IsaWitness.Release.FormsStep.ScalarFpBridgeAddSub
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

public theorem fpAdd_eq {real : Type} [IsaWitness.ModelIface.Model.SailReal real]
    [IsaWitness.ModelIface.Model.SailReal.Laws real]
    (fmt : Forms.ScalarFP.Format) (op1 op2 : BitVec fmt.bits) (fpcr : BitVec 64) (fpexc : Bool) :
    ∀ k, (Forms.ScalarFP.fpAdd (real := real) fmt op1 op2 fpcr fpexc).lower k =
      (FpArithValue.fpAdd (real := real) (toFormat fmt) (by cases fmt <;> exact op1)
        (by cases fmt <;> exact op2) fpcr fpexc).lower
        (fun v => k (by cases fmt <;> exact v)) := by
  cases fmt <;> (
    unfold Forms.ScalarFP.fpAdd Forms.ScalarFP.fpAddPrefix Forms.ScalarFP.fpAddBody
      FpArithValue.fpAdd FpArithValue.fpAddPrefix FpArithValue.fpAddBody toFormat
    solve_arith)

public theorem fpSub_eq {real : Type} [IsaWitness.ModelIface.Model.SailReal real]
    [IsaWitness.ModelIface.Model.SailReal.Laws real]
    (fmt : Forms.ScalarFP.Format) (op1 op2 : BitVec fmt.bits) (fpcr : BitVec 64) (fpexc : Bool) :
    ∀ k, (Forms.ScalarFP.fpSub (real := real) fmt op1 op2 fpcr fpexc).lower k =
      (FpArithValue.fpSub (real := real) (toFormat fmt) (by cases fmt <;> exact op1)
        (by cases fmt <;> exact op2) fpcr fpexc).lower
        (fun v => k (by cases fmt <;> exact v)) := by
  cases fmt <;> (
    unfold Forms.ScalarFP.fpSub Forms.ScalarFP.fpSubPrefix Forms.ScalarFP.fpSubBody
      FpArithValue.fpSub FpArithValue.fpSubPrefix FpArithValue.fpSubBody toFormat
    solve_arith)

end IsaWitness.Release.FormsStep.ScalarFpBridgeAddSub
