/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.FpOnlyUnpack
public import IsaWitness.Std.Cycle.Proof.FpOnlySpecial
public import IsaWitness.Std.Cycle.Proof.EffectsTerminal
import all IsaWitness.Std.Forms.ScalarFP.JavaScriptToIntValue.Defs
import all IsaWitness.Std.Forms.ScalarFP.JavaScriptToIntValue
open Sail ArmFull IsaWitness.Std.Forms.ScalarFP
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section
variable {real : Type} [SailReal real]

theorem FpOnly.javascriptComplete (op fpcr : BitVec 64)
    (x : JavaScriptToInt.Unpacked (real := real)) :
    FpOnly (JavaScriptToInt.complete op fpcr x) := by
  unfold JavaScriptToInt.complete
  dsimp only
  repeat' first | apply FpOnly.ite | (rw [FpOnly]) | trivial

theorem FpOnly.javascript (op fpcr : BitVec 64) :
    FpOnly (JavaScriptToInt.computation (real := real) op fpcr) := by
  unfold JavaScriptToInt.computation
  simp only [FpOnly]
  refine FpOnly.bind FpOnly.alt fun alternative => ?_
  exact FpOnly.bind (FpOnly.unpackWithExceptions _ _ _ _) fun x => FpOnly.javascriptComplete op fpcr x

theorem FpStop.javascriptTransfer (d : BitVec 5) (n : Fin 32) (fpcr : BitVec 64) :
    FpStop (JavaScriptToInt.transfer (real := real) d n fpcr) := by
  unfold JavaScriptToInt.transfer
  exact FpStop.control.bumps _ (FpStop.peek fun x =>
    FpOnly.lower (FpOnly.javascript (real := real) x fpcr) (FpStop.javascript d))

end
end IsaWitness.Std.Cycle.Proof
