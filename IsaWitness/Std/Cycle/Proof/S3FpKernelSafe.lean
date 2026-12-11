/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Decode.Forms.Internal.ScalarFpToIntRaises
public import IsaWitness.Std.UserView.Decode.Forms.Internal.ScalarFpConvertRaises
public import IsaWitness.Std.UserView.Decode.Forms.Internal.ScalarFpRoundRaises
public import IsaWitness.Std.Forms.ScalarFP.RoundIntegralValue
public import IsaWitness.Std.Forms.ScalarFP.RoundIntegralNValue
public import IsaWitness.Std.Forms.ScalarFP.SimdFromFixed
public import IsaWitness.Std.Forms.ScalarFP.ToIntValue
import all IsaWitness.Std.UserView.Decode.Forms.Internal.ScalarFpSafeRaises
import all IsaWitness.Std.UserView.Decode.Forms.Internal.ScalarFpUnpackRaises
import all IsaWitness.Std.UserView.Decode.Forms.Internal.ScalarFpNaNRaises
import all IsaWitness.Std.UserView.Decode.Forms.Internal.ScalarFpToIntRaises
import all IsaWitness.Std.UserView.Decode.Forms.Internal.ScalarFpRoundedNoME
import all IsaWitness.Std.Forms.ScalarFP.RoundIntegralValue
import all IsaWitness.Std.Forms.ScalarFP.RoundIntegralNValue

/-!
# `SafeRaises` for the FP round-to-integral, fixed-point and to-integer kernels

Every `Effects.raise` in these kernels is `Error_Undefined`: they raise nothing themselves. FP exceptions are
`fpException` nodes, and unpacking and rounding reuse the library lemmas (`unpackWithExceptions_safe`,
`floatToInteger_safe`, `intToFloatAt_safe`). Used by the S3 raise-kind census (`S3RaisesMore.safeRule`).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull IsaWitness.Std IsaWitness.Std.Forms.ScalarFP

namespace IsaWitness.Std.UserView.Decode.ScalarFpSafety
set_option autoImplicit false

public section

variable {real : Type} [SailReal real] [SailReal.Laws real]

/-- A fold of choice-site bumps keeps raise safety. -/
theorem foldr_bump_safe {α : Type} (sites : List Nat) (tail : Effects α) (safe : SafeRaises tail) :
    SafeRaises (sites.foldr Effects.bump tail) := by
  induction sites with
  | nil => exact safe
  | cons k ks ih => exact ih

theorem toInt_convertAt_safe (fmt : Format) (size : Convert.IntSize) (unsigned : Bool) (op : BitVec fmt.bits)
    (fpcr : BitVec 64) (mode : ToFixed.Rounding) (fraction : Nat) :
    SafeRaises (ToInt.convertAt (real := real) fmt size unsigned op fpcr mode fraction) := by
  cases size
  · exact floatToInteger_safe _ _ _ _ _ _ _
  · exact floatToInteger_safe _ _ _ _ _ _ _

theorem simdFromFixed_compute_safe (fmt : Format) (unsigned : Bool) (frac : SimdFromFixed.Fraction fmt)
    (op : BitVec fmt.bits) (fpcr : BitVec 64) :
    SafeRaises (SimdFromFixed.compute (real := real) fmt unsigned frac op fpcr) :=
  intToFloatAt_safe _ _ _ _ _ _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem roundIntegral_compute_safe (fmt : Format) (mode : ToFixed.Rounding) (exactInexact : Bool)
    (op : BitVec fmt.bits) (fpcr : BitVec 64) :
    SafeRaises (RoundIntegral.compute (real := real) fmt mode exactInexact op fpcr) := by
  unfold RoundIntegral.compute RoundIntegral.computeTail RoundIntegral.complete RoundIntegral.finiteResult
    RoundIntegral.repack
  iterate 600 (try first | apply foldr_bump_safe | exact unpackWithExceptions_safe _ _ _ _ | exact processNaN_safe _ _ _ _ _ _ | (intro _) | fp_value_safe_step | exact trivial | (simp only [ExceptT.bindCont]; split) | (dsimp only))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem roundIntegralN_compute_safe (width size : RoundIntegralN.Width) (mode : ToFixed.Rounding)
    (op : BitVec width.format.bits) (fpcr : BitVec 64) :
    SafeRaises (RoundIntegralN.compute (real := real) width size mode op fpcr) := by
  unfold RoundIntegralN.compute RoundIntegralN.complete RoundIntegralN.finite RoundIntegralN.invalid
    RoundIntegralN.zeroOrRound RoundIntegralN.entrySites
  iterate 600 (try first | apply foldr_bump_safe | exact unpackWithExceptions_safe _ _ _ _ | exact processNaN_safe _ _ _ _ _ _ | (intro _) | fp_value_safe_step | exact trivial | (simp only [ExceptT.bindCont]; split) | (dsimp only))

end

#print axioms foldr_bump_safe
#print axioms toInt_convertAt_safe
#print axioms simdFromFixed_compute_safe
#print axioms roundIntegral_compute_safe
#print axioms roundIntegralN_compute_safe

end IsaWitness.Std.UserView.Decode.ScalarFpSafety
