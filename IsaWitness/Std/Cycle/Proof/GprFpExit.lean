/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.AccessOrdering
public import IsaWitness.Std.Cycle.Proof.FpOnlyNegated
public import IsaWitness.Std.Cycle.Proof.FpOnlyFromInt
public import IsaWitness.Std.Cycle.Proof.FpOnlyFixed
public import IsaWitness.Std.Cycle.Proof.FpOnlyJS
public import IsaWitness.Std.Forms.ScalarFP.JavaScriptToIntValue
import all IsaWitness.Std.Forms.ScalarFP.JavaScriptToIntValue
import all IsaWitness.Std.Forms.ScalarFP.ToIntValue
import all IsaWitness.Std.Forms.ScalarFP.ConvertValue
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Forms.ScalarFP
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section
namespace AccessExit
variable {W : Footprint} {x : State} {real : Type} [SailReal real]

theorem toIntCore (fmt : Format) (size : Convert.IntSize) (d : BitVec 5) (n : Fin 32)
    (unsigned : Bool) (mode : ToFixed.Rounding) (first last fraction : Nat) :
    AccessExit W x (Forms.ScalarFP.ToInt.programCore (real := real) fmt size d n unsigned mode first last fraction) := by
  unfold Forms.ScalarFP.ToInt.programCore
  exact checkFpen (of_fpStop (FpStop.peek fun fpcr => FpStop.merging (fun _ => fpcr) fun _ =>
    FpStop.toIntTransfer (real := real) fmt size d n unsigned fpcr mode first last fraction))

theorem fromInt [SailReal.Laws real] (fmt : Format) (size : Convert.IntSize) (d : Fin 32) (n : BitVec 5)
    (unsigned : Bool) (first last : Nat) (fraction : Convert.Fraction size) :
    AccessExit W x (Convert.programAt (real := real) fmt size d n unsigned first last fraction) := by
  unfold Convert.programAt
  exact checkFpen (of_fpStop (FpStop.peek fun fpcr => FpStop.merging (fun _ => fpcr) fun merge =>
    FpStop.fromIntTransfer (real := real) fmt size d n unsigned merge fpcr first last fraction))

theorem javascript (d : BitVec 5) (n : Fin 32) :
    AccessExit W x (JavaScriptToInt.program (real := real) d n) := by
  unfold JavaScriptToInt.program
  exact checkAdvSimd (of_fpStop (FpStop.peek fun fpcr => FpStop.merging (fun _ => fpcr) fun _ =>
    FpStop.javascriptTransfer (real := real) d n fpcr))

end AccessExit
end
end IsaWitness.Std.Cycle.Proof
