/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.ScalarFpBridgeUnpack

/-! # `Release.FormsStep.ScalarFpBridgeSpecial`: `EffectsEq` for FP NaN/Denorm helpers (D1078) -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384

namespace IsaWitness.Release.FormsStep.ScalarFpBridgeSpecial
open IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.FormsStep
open IsaWitness.Release.FormsStep.ScalarFpKit
open IsaWitness.Release.FormsStep.ScalarFpBridgeUnpack

local macro "solve_effects" : tactic => `(tactic|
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
    | apply effectsEq_bind
    | apply effectsEq_seqRight
    | apply effectsEq_map
    | apply effectsEq_bump
    | apply effectsEq_ite
    | apply effectsEq_dite
    | apply effectsEq_prod_cases
    | apply effectsEq_option_cases
    | intro _))

public theorem processDenorms_eq (fmt : Forms.ScalarFP.Format) (t1 t2 : ArmFull.FPType)
    (fpcr : BitVec 64) :
    EffectsEq (Forms.ScalarFP.processDenorms fmt t1 t2 fpcr)
      (FpSpecial.processDenorms (toFormat fmt) t1 t2 fpcr) := by
  cases fmt <;> (
    unfold Forms.ScalarFP.processDenorms FpSpecial.processDenorms toFormat
    solve_effects)

public theorem processDenorms3_eq (fmt : Forms.ScalarFP.Format) (t1 t2 t3 : ArmFull.FPType)
    (fpcr : BitVec 64) :
    EffectsEq (Forms.ScalarFP.processDenorms3 fmt t1 t2 t3 fpcr)
      (FpSpecial.processDenorms3 (toFormat fmt) t1 t2 t3 fpcr) := by
  cases fmt <;> (
    unfold Forms.ScalarFP.processDenorms3 FpSpecial.processDenorms3 toFormat
    solve_effects)

public theorem processNaN_eq (fmt : Forms.ScalarFP.Format) (op : BitVec fmt.bits)
    (fpcr : BitVec 64) (fpexc : Bool) (kind : ArmFull.FPType)
    (hvalid : FpSpecial.IsNaN kind) :
    ∀ k, (Forms.ScalarFP.processNaN fmt op fpcr fpexc kind hvalid).lower k =
      (FpSpecial.processNaN (toFormat fmt) (by cases fmt <;> exact op) fpcr fpexc kind hvalid).lower
        (fun v => k (by cases fmt <;> exact v)) := by
  cases fmt <;> (
    unfold Forms.ScalarFP.processNaN FpSpecial.processNaN toFormat
    solve_effects
    all_goals exact defaultNaN_eq _ fpcr _)

public theorem processNaNs_eq (fmt : Forms.ScalarFP.Format) (t1 t2 : ArmFull.FPType)
    (op1 op2 : BitVec fmt.bits) (fpcr : BitVec 64) (fpexc : Bool) :
    ∀ k, (Forms.ScalarFP.processNaNs fmt t1 t2 op1 op2 fpcr fpexc).lower k =
      (FpSpecial.processNaNs (toFormat fmt) t1 t2 (by cases fmt <;> exact op1)
        (by cases fmt <;> exact op2) fpcr fpexc).lower
        (fun v => k (by cases fmt <;> exact v)) := by
  cases fmt <;> (
    unfold Forms.ScalarFP.processNaNs FpSpecial.processNaNs toFormat
    solve_effects
    all_goals first
      | exact processNaN_eq _ _ _ _ _ _ _
      | exact defaultNaN_eq _ _ _)

public theorem processNaNs3_eq (fmt : Forms.ScalarFP.Format) (t1 t2 t3 : ArmFull.FPType)
    (op1 op2 op3 : BitVec fmt.bits) (fpcr : BitVec 64) (fpexc : Bool) :
    ∀ k, (Forms.ScalarFP.processNaNs3 fmt t1 t2 t3 op1 op2 op3 fpcr fpexc).lower k =
      (FpSpecial.processNaNs3 (toFormat fmt) t1 t2 t3 (by cases fmt <;> exact op1)
        (by cases fmt <;> exact op2) (by cases fmt <;> exact op3) fpcr fpexc).lower
        (fun v => k (by cases fmt <;> exact v)) := by
  cases fmt <;> (
    unfold Forms.ScalarFP.processNaNs3 FpSpecial.processNaNs3 toFormat
    solve_effects
    all_goals first
      | exact processNaN_eq _ _ _ _ _ _ _
      | exact defaultNaN_eq _ _ _)

end IsaWitness.Release.FormsStep.ScalarFpBridgeSpecial
