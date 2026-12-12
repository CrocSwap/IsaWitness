/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.FpOnlyBind
public import IsaWitness.Std.Forms.ScalarFP.PrecisionValue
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
open Forms.ScalarFP.Precision

theorem FpOnly.bump {α : Type} {m : Effects α} {site : Nat} (h : FpOnly m) :
    FpOnly (.bump site m) := h

theorem FpOnly.convertNaN (src dst : Format) (op : BitVec src.bits) :
    FpOnly (Precision.convertNaN src dst op) := trivial

theorem FpOnly.convertWithMode (src dst : Format) (op : BitVec src.bits)
    (ctrl : BitVec 64) (mode : Mode) :
    FpOnly (Precision.convertWithMode (real := real) src dst op ctrl mode) := by
  unfold Precision.convertWithMode convertBody afterUnpack unpackCV
  with_reducible repeat' first | (intro) | apply FpOnly.bind | apply FpOnly.map | apply FpOnly.sample | apply FpOnly.pure | apply FpOnly.ite | apply FpOnly.signal | apply FpOnly.alt | apply FpOnly.dite | apply FpOnly.refineResult | apply FpOnly.unpackWithExceptions | apply FpOnly.unpack | apply FpOnly.processNaNs | apply FpOnly.processNaNs3 | apply FpOnly.defaultNaN | apply FpOnly.processDenorms | apply FpOnly.processDenorms3 | apply FpOnly.round | apply FpOnly.bump | apply FpOnly.convertNaN | apply FpOnly.unpackBase
  apply FpOnly.refineResult
  exact FpOnly.unpackBase (real := real) src op (clearFZ16 ctrl) true

theorem FpOnly.convertPrecision (src dst : Format) (op : BitVec src.bits) (ctrl : BitVec 64) :
    FpOnly (Precision.convert (real := real) src dst op ctrl) :=
  FpOnly.convertWithMode (real := real) src dst op ctrl .fpcr

end
end IsaWitness.Std.Cycle.Proof

