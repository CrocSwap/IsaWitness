/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Kit.SimdReg
public import IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Std.Kit.SimdLengthQuery

@[expose] public section
namespace IsaWitness.Std.Forms.Sve.Write
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false
open IsaWitness.Std.SimdAccess IsaWitness.Std.SimdLength

def writeZ {n : Nat} (i : Fin 32) (v : BitVec n) : Prog :=
  let store := SimdReg.store i (fun _ => v) n
  testRegs streaming (lengthSetup true store) (lengthSetup false store)

end IsaWitness.Std.Forms.Sve.Write
end
