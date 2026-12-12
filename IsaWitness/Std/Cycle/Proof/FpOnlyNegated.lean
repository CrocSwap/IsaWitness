/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.FpOnlyArithmeticRest
public import IsaWitness.Std.Cycle.Proof.EffectsTerminal
public import IsaWitness.Std.Forms.ScalarFP.NegatedArithmeticValue
import all IsaWitness.Std.Model.SimdAccess.Defs

open Sail ArmFull IsaWitness.Std.Forms.ScalarFP IsaWitness.Std.Forms.ScalarFP.NegatedArithmetic
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

-- CORE: sign operations compose on either side of the arithmetic trap point.
variable {real : Type} [SailReal real]

theorem FpOnly.sign (neg : Bool) (fmt : Format) (op : BitVec fmt.bits) (ctrl : BitVec 64) :
    FpOnly (Sign.value real neg fmt op ctrl) := by
  unfold Sign.value
  rw [FpOnly]
  with_reducible repeat' first | (intro) | apply FpOnly.bind | apply FpOnly.map | apply FpOnly.sample | apply FpOnly.pure | apply FpOnly.ite | apply FpOnly.signal | apply FpOnly.alt | apply FpOnly.unpackWithExceptions

theorem FpStop.negate (fmt : Format) (b : Bool) (op : BitVec fmt.bits)
    {k : BitVec fmt.bits → Prog} (hk : ∀ a, FpStop (k a)) :
    FpStop (negateProg (real := real) fmt b op k) := by
  unfold negateProg
  split
  · apply FpStop.peek
    intro ctrl
    exact (FpOnly.sign (real := real) true fmt op ctrl).lower hk
  · exact hk op

variable [SailReal.Laws real]

theorem FpStop.fusedCore (fmt : Format) (negN negA : Bool) (d : Fin 32)
    (a n m : BitVec fmt.bits) (ctrl : BitVec 64) (seed : BitVec 128) :
    FpStop (fusedProgCore (real := real) fmt negN negA d a n m ctrl seed) := by
  unfold fusedProgCore
  apply FpStop.negate
  intro x
  apply FpStop.negate
  intro y
  exact (FpOnly.fpMulAdd (real := real) fmt x y m ctrl true).lower (FpStop.finish fmt d seed)

theorem FpStop.mulCore (fmt : Format) (d : Fin 32) (n m : BitVec fmt.bits)
    (ctrl : BitVec 64) (seed : BitVec 128) :
    FpStop (mulProgCore (real := real) fmt d n m ctrl seed) := by
  unfold mulProgCore
  apply (FpOnly.fpMul (real := real) fmt n m ctrl).lower
  intro v
  exact FpStop.negate (real := real) fmt true v (FpStop.finish fmt d seed)

theorem FpStop.merging (ctrl : Regs → BitVec 64) {k : Bool → Prog}
    (hk : ∀ b, FpStop (k b)) : FpStop (askMerging ctrl k) := by
  unfold askMerging SimdAccess.testRegs
  apply FpStop.control.test
  · apply SimdControlFacts.askFullA64 FpStop.control
    intro b
    exact FpStop.control.test (hk true) (hk false)
  · exact FpStop.control.test (hk true) (hk false)

theorem FpStop.accumulate (fmt : Format) (d : Fin 32) (ctrl : BitVec 64) (src : Fin 32)
    {arith : BitVec 64 → Effects (BitVec fmt.bits)} (ha : ∀ r, FpOnly (arith r)) :
    FpStop (Forms.ScalarFP.accumulate fmt d ctrl src arith) := by
  unfold Forms.ScalarFP.accumulate
  apply FpStop.merging
  intro b
  cases b
  · apply FpStop.peek
    intro r
    exact (ha r).lower (FpStop.finish fmt d _)
  · apply FpStop.peek
    intro seed
    apply FpStop.peek
    intro r
    exact (ha r).lower (FpStop.finish fmt d seed)

end
end IsaWitness.Std.Cycle.Proof

