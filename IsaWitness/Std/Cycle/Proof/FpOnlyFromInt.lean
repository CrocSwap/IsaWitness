/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.FpOnlyRound
public import IsaWitness.Std.Cycle.Proof.FpOnlySpecial
public import IsaWitness.Std.Cycle.Proof.EffectsTerminal
public import IsaWitness.Std.Forms.ScalarFP.ConvertValue
open Sail ArmFull IsaWitness.Std.Forms.ScalarFP
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section
variable {real : Type} [SailReal real] [SailReal.Laws real]

theorem FpOnly.integerToFloatAt (fmt : Format) (size : Convert.IntSize) (unsigned : Bool)
    (x : BitVec size.bits) (fpcr : BitVec 64) (fraction : Convert.Fraction size) :
    FpOnly (Convert.integerToFloatAt (real := real) fmt size unsigned x fpcr fraction) := by
  unfold Convert.integerToFloatAt
  simp only [FpOnly]
  apply FpOnly.dite
  · intro; trivial
  · intro; apply FpOnly.round

theorem FpOnly.integerToFloat (fmt : Format) (size : Convert.IntSize) (unsigned : Bool)
    (x : BitVec size.bits) (fpcr : BitVec 64) :
    FpOnly (Convert.integerToFloat (real := real) fmt size unsigned x fpcr) :=
  FpOnly.integerToFloatAt (real := real) fmt size unsigned x fpcr (Convert.zeroFraction size)

theorem FpStop.fromIntTransfer (fmt : Format) (size : Convert.IntSize) (d : Fin 32)
    (n : BitVec 5) (unsigned merge : Bool) (fpcr : BitVec 64) (first last : Nat)
    (fraction : Convert.Fraction size) :
    FpStop (Convert.transfer (real := real) fmt size d n unsigned merge fpcr first last fraction) := by
  unfold Convert.transfer
  exact FpStop.control.bumps _ (FpStop.peek fun x => FpStop.peek fun seed =>
    FpOnly.lower (FpOnly.integerToFloatAt (real := real) fmt size unsigned x fpcr fraction)
      (FpStop.convert fmt d merge seed))

end
end IsaWitness.Std.Cycle.Proof
