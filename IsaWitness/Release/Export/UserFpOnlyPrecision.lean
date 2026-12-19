/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.UserFpOnlyArithmetic

/-! # User L2 (M9) FP effects without explicit raises. -/

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.ScalarFP
namespace IsaWitness.Release.Export.UserAccess
set_option autoImplicit false

section
variable {real : Type} [SailReal real] [SailReal.Laws real]

-- CORE: structural checks through arithmetic and dependent rounding inputs.
open Forms.ScalarFP.Precision

theorem FpOnly.bump {α : Type} {m : Effects α} {site : Nat} (h : FpOnly m) :
    FpOnly (.bump site m) := h

theorem FpOnly.convertNaN (src dst : Format) (op : BitVec src.bits) :
    FpOnly (Precision.convertNaN src dst op) := trivial

theorem FpOnly.convertWithMode (src dst : Format) (op : BitVec src.bits)
    (ctrl : BitVec 64) (mode : Mode) :
    FpOnly (Precision.convertWithMode (real := real) src dst op ctrl mode) := by
  unfold Precision.convertWithMode convertBody afterUnpack unpackCV
  with_reducible repeat' first
    | (intro)
    | apply FpOnly.bind
    | apply FpOnly.map
    | apply FpOnly.sample
    | apply FpOnly.pure
    | apply FpOnly.ite
    | apply FpOnly.signal
    | apply FpOnly.alt
    | apply FpOnly.dite
    | apply FpOnly.refineResult
    | apply FpOnly.unpackWithExceptions
    | apply FpOnly.unpack
    | apply FpOnly.processNaNs
    | apply FpOnly.processNaNs3
    | apply FpOnly.defaultNaN
    | apply FpOnly.processDenorms
    | apply FpOnly.processDenorms3
    | apply FpOnly.round
    | apply FpOnly.bump
    | apply FpOnly.convertNaN
    | apply FpOnly.unpackBase
  apply FpOnly.refineResult
  exact FpOnly.unpackBase (real := real) src op (clearFZ16 ctrl) true

theorem FpOnly.convertPrecision (src dst : Format) (op : BitVec src.bits) (ctrl : BitVec 64) :
    FpOnly (Precision.convert (real := real) src dst op ctrl) :=
  FpOnly.convertWithMode (real := real) src dst op ctrl .fpcr
end

section
variable {real : Type} [SailReal real] [SailReal.Laws real]

-- CORE: structural checks through arithmetic and dependent rounding inputs.

theorem FpOnly.pureCtor {α : Type} (a : α) : FpOnly (.pure a) := trivial

theorem FpOnly.bumps {α : Type} (sites : List Nat) {m : Effects α} (hm : FpOnly m) :
    FpOnly (sites.foldr Effects.bump m) := by
  induction sites with
  | nil => exact hm
  | cons _ _ ih => exact FpOnly.bump ih

theorem FpOnly.integral (fmt : Format) (mode : ToFixed.Rounding) (exc : Bool)
    (op : BitVec fmt.bits) (fpcr : BitVec 64) :
    FpOnly (RoundIntegral.compute (real := real) fmt mode exc op fpcr) := by
  unfold RoundIntegral.compute RoundIntegral.computeTail RoundIntegral.complete
    RoundIntegral.finiteResult RoundIntegral.repack
  with_reducible repeat' first
    | (intro)
    | apply FpOnly.bind
    | apply FpOnly.map
    | apply FpOnly.sample
    | apply FpOnly.pure
    | apply FpOnly.ite
    | apply FpOnly.signal
    | apply FpOnly.alt
    | apply FpOnly.dite
    | apply FpOnly.refineResult
    | apply FpOnly.unpackWithExceptions
    | apply FpOnly.unpack
    | apply FpOnly.processNaNs
    | apply FpOnly.processNaNs3
    | apply FpOnly.defaultNaN
    | apply FpOnly.processDenorms
    | apply FpOnly.processDenorms3
    | apply FpOnly.round
    | apply FpOnly.bump
    | apply FpOnly.processNaN
    | apply FpOnly.pureCtor

theorem FpOnly.integralN (width size : RoundIntegralN.Width) (mode : ToFixed.Rounding)
    (op : BitVec width.format.bits) (ctrl : BitVec 64) :
    FpOnly (RoundIntegralN.compute (real := real) width size mode op ctrl) := by
  unfold RoundIntegralN.compute
  apply FpOnly.bumps
  unfold RoundIntegralN.complete RoundIntegralN.finite RoundIntegralN.zeroOrRound
    RoundIntegralN.invalid
  with_reducible repeat' first
    | (intro)
    | apply FpOnly.bind
    | apply FpOnly.map
    | apply FpOnly.sample
    | apply FpOnly.pure
    | apply FpOnly.ite
    | apply FpOnly.signal
    | apply FpOnly.alt
    | apply FpOnly.dite
    | apply FpOnly.refineResult
    | apply FpOnly.unpackWithExceptions
    | apply FpOnly.unpack
    | apply FpOnly.processNaNs
    | apply FpOnly.processNaNs3
    | apply FpOnly.defaultNaN
    | apply FpOnly.processDenorms
    | apply FpOnly.processDenorms3
    | apply FpOnly.round
    | apply FpOnly.bump
    | apply FpOnly.processNaN
    | apply FpOnly.pureCtor
end

end IsaWitness.Release.Export.UserAccess
