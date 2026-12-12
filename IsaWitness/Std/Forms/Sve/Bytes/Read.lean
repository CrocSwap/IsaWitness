/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Std.Kit.SimdLengthQuery

@[expose] public section
namespace IsaWitness.Std.Forms.Sve.Bytes
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false

open SimdAccess SimdLength

def pValue (pg : Fin 16) (p : Nat) (r : Regs) : BitVec p :=
  Sail.BitVec.castWidth (Sail.BitVec.extractLsb r._P[pg] (Sail.Int.toNatChecked (p -i 1)) 0)

def zValue (zt : Fin 32) (vl : Nat) (r : Regs) : BitVec vl :=
  Sail.BitVec.castWidth (Sail.BitVec.extractLsb r._Z[zt] (Sail.Int.toNatChecked (vl -i 1)) 0)

def readSized {α : Type} (value : Regs → α) (k : α → Prog) : Prog :=
  testRegs streaming (lengthSetup true (.peek value k)) (lengthSetup false (.peek value k))

end IsaWitness.Std.Forms.Sve.Bytes
end
