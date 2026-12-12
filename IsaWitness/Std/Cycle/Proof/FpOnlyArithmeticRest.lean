/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.FpOnlyBind
public import IsaWitness.Std.Forms.ScalarFP.Arithmetic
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
theorem FpOnly.fpSub (fmt : Format) (a b : BitVec fmt.bits) (fpcr : BitVec 64) (exc : Bool) :
    FpOnly (Forms.ScalarFP.fpSub (real := real) fmt a b fpcr exc) := by
  unfold Forms.ScalarFP.fpSub fpSubPrefix fpSubBody
  with_reducible repeat' first | (intro) | apply FpOnly.bind | apply FpOnly.map | apply FpOnly.sample | apply FpOnly.pure | apply FpOnly.ite | apply FpOnly.signal | apply FpOnly.alt | apply FpOnly.dite | apply FpOnly.refineResult | apply FpOnly.unpackWithExceptions | apply FpOnly.unpack | apply FpOnly.processNaNs | apply FpOnly.processNaNs3 | apply FpOnly.defaultNaN | apply FpOnly.processDenorms | apply FpOnly.processDenorms3 | apply FpOnly.round
  all_goals exact fun _ => trivial

theorem FpOnly.fpMul (fmt : Format) (a b : BitVec fmt.bits) (fpcr : BitVec 64) :
    FpOnly (Forms.ScalarFP.fpMul (real := real) fmt a b fpcr) := by
  unfold Forms.ScalarFP.fpMul fpMulPrefix fpMulBody
  with_reducible repeat' first | (intro) | apply FpOnly.bind | apply FpOnly.map | apply FpOnly.sample | apply FpOnly.pure | apply FpOnly.ite | apply FpOnly.signal | apply FpOnly.alt | apply FpOnly.dite | apply FpOnly.refineResult | apply FpOnly.unpackWithExceptions | apply FpOnly.unpack | apply FpOnly.processNaNs | apply FpOnly.processNaNs3 | apply FpOnly.defaultNaN | apply FpOnly.processDenorms | apply FpOnly.processDenorms3 | apply FpOnly.round
  all_goals exact fun _ => trivial

theorem FpOnly.fpDiv (fmt : Format) (a b : BitVec fmt.bits) (fpcr : BitVec 64) :
    FpOnly (Forms.ScalarFP.fpDiv (real := real) fmt a b fpcr) := by
  unfold Forms.ScalarFP.fpDiv fpDivPrefix fpDivBody
  with_reducible repeat' first | (intro) | apply FpOnly.bind | apply FpOnly.map | apply FpOnly.sample | apply FpOnly.pure | apply FpOnly.ite | apply FpOnly.signal | apply FpOnly.alt | apply FpOnly.dite | apply FpOnly.refineResult | apply FpOnly.unpackWithExceptions | apply FpOnly.unpack | apply FpOnly.processNaNs | apply FpOnly.processNaNs3 | apply FpOnly.defaultNaN | apply FpOnly.processDenorms | apply FpOnly.processDenorms3 | apply FpOnly.round
  all_goals exact fun _ => trivial

theorem FpOnly.fpMulAdd (fmt : Format) (a b c : BitVec fmt.bits) (fpcr : BitVec 64) (exc : Bool) :
    FpOnly (Forms.ScalarFP.fpMulAdd (real := real) fmt a b c fpcr exc) := by
  unfold Forms.ScalarFP.fpMulAdd fpMulAddPrefix fpMulAddBody
  with_reducible repeat' first | (intro) | apply FpOnly.bind | apply FpOnly.map | apply FpOnly.sample | apply FpOnly.pure | apply FpOnly.ite | apply FpOnly.signal | apply FpOnly.alt | apply FpOnly.dite | apply FpOnly.refineResult | apply FpOnly.unpackWithExceptions | apply FpOnly.unpack | apply FpOnly.processNaNs | apply FpOnly.processNaNs3 | apply FpOnly.defaultNaN | apply FpOnly.processDenorms | apply FpOnly.processDenorms3 | apply FpOnly.round
  all_goals exact fun _ => trivial

end
end IsaWitness.Std.Cycle.Proof

