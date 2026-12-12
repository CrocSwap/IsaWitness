/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Kit.SimdLengthQuery

@[expose] public section
namespace IsaWitness.Std.Forms.Sve
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std SimdAccess SimdLength
set_option autoImplicit false

/-- The SVE decoder reads VL before testing feature availability. -/
def withVL (k : Nat → Prog) : Prog :=
  let next := Prog.peek (fun r => (lengthAt r).toNat) k
  testRegs streaming (lengthSetup true next) (lengthSetup false next)

end IsaWitness.Std.Forms.Sve
end
