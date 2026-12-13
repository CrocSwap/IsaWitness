/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.ScalarFpSafeRaises
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.ScalarFpEffectNoME
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.ScalarFpSafeRaises
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.ScalarFpEffectNoME
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Forms.ScalarFP

namespace IsaWitness.Std.UserView.Decode.ScalarFpSafety
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 4000000

local macro "fp_safe_step" : tactic => `(tactic|
  first
    | assumption
    | exact safeRaises_pure _
    | exact True.intro
    | apply safeRaises_map
    | apply safeRaises_bind
    | apply safeRaises_refine
    | (intro)
    | (split)
    | dsimp (config := { failIfUnchanged := true }) only
    | simp (config := { failIfUnchanged := true }) only [SafeRaises, Bind.bind, Functor.map,
                                                         Pure.pure,
        IsaWitness.Std.Forms.ScalarFP.Effects.signal,
        IsaWitness.Std.Forms.ScalarFP.Effects.alternateFP,
        IsaWitness.Std.Forms.ScalarFP.Effects.markTinyRound,
        IsaWitness.Std.Forms.ScalarFP.Effects.markUnderflow,
        IsaWitness.Std.Forms.ScalarFP.Effects.ask,
        IsaWitness.Std.Forms.ScalarFP.Effects.sample])

local macro "fp_safe" : tactic => `(tactic| iterate 125 (try fp_safe_step))

variable {real : Type} [SailReal real]

private theorem unpackBits_safe (fmt : Format) (op : BitVec fmt.bits)
    (ctrl : BitVec 64) (except bfloat : Bool) :
    SafeRaises (unpackBits (real := real) fmt op ctrl except bfloat) := by
  unfold unpackBits
  fp_safe

theorem unpackBase_safe (fmt : Format) (op : BitVec fmt.bits)
    (ctrl : BitVec 64) (except : Bool) :
    SafeRaises (unpackBase (real := real) fmt op ctrl except) := by
  unfold unpackBase
  iterate 60 (try first | exact unpackBits_safe _ _ _ _ _ | fp_safe_step)

theorem unpack_safe (fmt : Format) (op : BitVec fmt.bits) (ctrl : BitVec 64) :
    SafeRaises (unpack (real := real) fmt op ctrl) := by
  unfold unpack
  iterate 60 (try first | exact unpackBase_safe _ _ _ _ | fp_safe_step)

theorem unpackWithExceptions_safe (fmt : Format) (op : BitVec fmt.bits)
    (ctrl : BitVec 64) (except : Bool) :
    SafeRaises (unpackWithExceptions (real := real) fmt op ctrl except) := by
  unfold unpackWithExceptions
  iterate 60 (try first | exact unpackBase_safe _ _ _ _ | fp_safe_step)


theorem sign_safe (real : Type) [SailReal real] (neg : Bool) (fmt : Format)
    (operand : BitVec fmt.bits) (ctrl : BitVec 64) :
    SafeRaises (Sign.value real neg fmt operand ctrl) := by
  unfold Sign.value
  iterate 60 (try first | exact unpackWithExceptions_safe _ _ _ _ | fp_safe_step)

theorem denorms_safe (fmt : Format) (a b : FPType) (ctrl : BitVec 64) :
    SafeRaises (processDenorms fmt a b ctrl) := by
  unfold processDenorms
  fp_safe

private theorem compareResult_safe {real : Type} [SailReal real] (fmt : Format)
    (a b : FPType × BitVec 1 × real) (signalAll : Bool) (ctrl : BitVec 64) :
    SafeRaises (Compare.result fmt a b signalAll ctrl) := by
  unfold Compare.result
  iterate 90 (try first | exact denorms_safe _ _ _ _ | fp_safe_step)

theorem compareValue_safe {real : Type} [SailReal real] (fmt : Format)
    (a b : BitVec fmt.bits) (signalAll : Bool) (ctrl : BitVec 64) :
    SafeRaises (Compare.value (real := real) fmt a b signalAll ctrl) := by
  unfold Compare.value
  iterate 90 (try first
      | exact unpack_safe _ _ _
      | exact compareResult_safe _ _ _ _ _
      | fp_safe_step)

end IsaWitness.Std.UserView.Decode.ScalarFpSafety
end
