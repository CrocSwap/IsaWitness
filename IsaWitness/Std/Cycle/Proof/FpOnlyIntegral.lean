/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.FpOnlyBind
public import IsaWitness.Std.Forms.ScalarFP.RoundIntegralValue
public import IsaWitness.Std.Cycle.Proof.FpOnlyPrecision
public import IsaWitness.Std.Cycle.Proof.FpOnlyArithmetic
public import IsaWitness.Std.Cycle.Proof.FpOnlySpecial
public import IsaWitness.Std.Cycle.Proof.FpOnlyRound
open Sail ArmFull IsaWitness.Std.Forms.ScalarFP
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
public section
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
  with_reducible repeat' first | (intro) | apply FpOnly.bind | apply FpOnly.map | apply FpOnly.sample | apply FpOnly.pure | apply FpOnly.ite | apply FpOnly.signal | apply FpOnly.alt | apply FpOnly.dite | apply FpOnly.refineResult | apply FpOnly.unpackWithExceptions | apply FpOnly.unpack | apply FpOnly.processNaNs | apply FpOnly.processNaNs3 | apply FpOnly.defaultNaN | apply FpOnly.processDenorms | apply FpOnly.processDenorms3 | apply FpOnly.round | apply FpOnly.bump | apply FpOnly.processNaN | apply FpOnly.pureCtor

theorem FpOnly.integralN (width size : RoundIntegralN.Width) (mode : ToFixed.Rounding)
    (op : BitVec width.format.bits) (ctrl : BitVec 64) :
    FpOnly (RoundIntegralN.compute (real := real) width size mode op ctrl) := by
  unfold RoundIntegralN.compute
  apply FpOnly.bumps
  unfold RoundIntegralN.complete RoundIntegralN.finite RoundIntegralN.zeroOrRound RoundIntegralN.invalid
  with_reducible repeat' first | (intro) | apply FpOnly.bind | apply FpOnly.map | apply FpOnly.sample | apply FpOnly.pure | apply FpOnly.ite | apply FpOnly.signal | apply FpOnly.alt | apply FpOnly.dite | apply FpOnly.refineResult | apply FpOnly.unpackWithExceptions | apply FpOnly.unpack | apply FpOnly.processNaNs | apply FpOnly.processNaNs3 | apply FpOnly.defaultNaN | apply FpOnly.processDenorms | apply FpOnly.processDenorms3 | apply FpOnly.round | apply FpOnly.bump | apply FpOnly.processNaN | apply FpOnly.pureCtor

end
end IsaWitness.Std.Cycle.Proof

