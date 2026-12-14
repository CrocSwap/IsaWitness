/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.ScalarFpKit

/-! # `Release.FormsStep.ScalarFpBridgeUnpack`: `EffectsEq` for FP unpack helpers (D1078) -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384

namespace IsaWitness.Release.FormsStep.ScalarFpBridgeUnpack
open IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.FormsStep
open IsaWitness.Release.FormsStep.ScalarFpKit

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

public theorem defaultNaN_eq (fmt : Forms.ScalarFP.Format) (fpcr : BitVec 64) :
    ∀ k, (Forms.ScalarFP.defaultNaN fmt fpcr).lower k =
      (FpUnpack.defaultNaN (toFormat fmt) fpcr).lower (fun v => k (by cases fmt <;> exact v)) := by
  cases fmt <;> (unfold Forms.ScalarFP.defaultNaN FpUnpack.defaultNaN toFormat; solve_effects)

public theorem unpackBits_eq {real : Type} [IsaWitness.ModelIface.Model.SailReal real]
    (fmt : Forms.ScalarFP.Format) (fpval : BitVec fmt.bits) (fpcr : BitVec 64)
    (fpexc isbf16 : Bool) :
    EffectsEq (Forms.ScalarFP.unpackBits (real := real) fmt fpval fpcr fpexc isbf16)
      (FpUnpack.unpackBits (real := real) (toFormat fmt) (by cases fmt <;> exact fpval)
        fpcr fpexc isbf16) := by
  cases fmt <;> (
    unfold Forms.ScalarFP.unpackBits FpUnpack.unpackBits toFormat
    solve_effects)

public theorem unpackBase_eq {real : Type} [IsaWitness.ModelIface.Model.SailReal real]
    (fmt : Forms.ScalarFP.Format) (fpval : BitVec fmt.bits) (fpcr : BitVec 64) (fpexc : Bool) :
    EffectsEq (Forms.ScalarFP.unpackBase (real := real) fmt fpval fpcr fpexc)
      (FpUnpack.unpackBase (real := real) (toFormat fmt) (by cases fmt <;> exact fpval)
        fpcr fpexc) := by
  cases fmt <;> (
    unfold Forms.ScalarFP.unpackBase FpUnpack.unpackBase toFormat
    solve_effects
    all_goals exact unpackBits_eq _ _ _ _ _)

public theorem unpack_eq {real : Type} [IsaWitness.ModelIface.Model.SailReal real]
    (fmt : Forms.ScalarFP.Format) (fpval : BitVec fmt.bits) (fpcr : BitVec 64) :
    EffectsEq (Forms.ScalarFP.unpack (real := real) fmt fpval fpcr)
      (FpUnpack.unpack (real := real) (toFormat fmt) (by cases fmt <;> exact fpval) fpcr) := by
  cases fmt <;> (
    unfold Forms.ScalarFP.unpack FpUnpack.unpack toFormat
    solve_effects
    all_goals exact unpackBase_eq _ _ _ _)

public theorem unpackWithExceptions_eq {real : Type} [IsaWitness.ModelIface.Model.SailReal real]
    (fmt : Forms.ScalarFP.Format) (fpval : BitVec fmt.bits) (fpcr : BitVec 64) (fpexc : Bool) :
    EffectsEq (Forms.ScalarFP.unpackWithExceptions (real := real) fmt fpval fpcr fpexc)
      (FpUnpack.unpackWithExceptions (real := real) (toFormat fmt)
        (by cases fmt <;> exact fpval) fpcr fpexc) := by
  cases fmt <;> (
    unfold Forms.ScalarFP.unpackWithExceptions FpUnpack.unpackWithExceptions toFormat
    solve_effects
    all_goals exact unpackBase_eq _ _ _ _)

end IsaWitness.Release.FormsStep.ScalarFpBridgeUnpack
