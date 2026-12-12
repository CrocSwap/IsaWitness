/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.FpOnlyUnpack
public import IsaWitness.Std.Cycle.Proof.FpOnlySpecial
public import IsaWitness.Std.Cycle.Proof.EffectsTerminal
import all IsaWitness.Std.Forms.ScalarFP.CompareValue.Defs
import all IsaWitness.Std.Forms.ScalarFP.CompareValue
open Sail ArmFull IsaWitness.Std.Forms.ScalarFP
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section
variable {real : Type} [SailReal real]

theorem FpOnly.compareResult (fmt : Format) (a b : FPType × BitVec 1 × real)
    (signalAll : Bool) (fpcr : BitVec 64) :
    FpOnly (Compare.result fmt a b signalAll fpcr) := by
  unfold Compare.result
  with_reducible repeat' first
    | (intro)
    | apply FpOnly.ite
    | apply FpOnly.bind
    | apply FpOnly.signal
    | apply FpOnly.processDenorms
    | apply FpOnly.pure

theorem FpOnly.compareValue (fmt : Format) (a b : BitVec fmt.bits)
    (signalAll : Bool) (fpcr : BitVec 64) :
    FpOnly (Compare.value (real := real) fmt a b signalAll fpcr) := by
  unfold Compare.value
  simp only [FpOnly]
  refine FpOnly.bind (FpOnly.unpack _ _ _) fun x =>
    FpOnly.bind (FpOnly.unpack _ _ _) fun y => ?_
  exact FpOnly.compareResult fmt x y signalAll fpcr

theorem FpStop.compareCalculate (fmt : Format) (n m : Fin 32)
    (compareZero signalAll : Bool) (sample : Option Bool) :
    FpStop (Compare.calculate (real := real) fmt n m compareZero signalAll sample) := by
  unfold Compare.calculate
  exact FpStop.peek fun a => FpStop.peek fun b => FpStop.peek fun fpcr =>
    FpOnly.lower (FpOnly.compareValue (real := real) fmt a b signalAll fpcr) (FpStop.compare sample)

end
end IsaWitness.Std.Cycle.Proof
