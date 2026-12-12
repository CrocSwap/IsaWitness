/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Base.Schema.Defs

@[expose] public section
namespace IsaWitness.Std.Forms.Sve.Write
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false

def updateP (i : Fin 16) (v : BitVec 256) (r : Regs) : Regs :=
  { r with _P := r._P.set i v }

def predicateValue {n : Nat} (old : BitVec 256) (v : BitVec n) (zeroUpper : Bool) : BitVec 256 :=
  if zeroUpper then v.zeroExtend 256
  else Sail.BitVec.castWidth (Sail.BitVec.updateSubrange old
    (Sail.Int.toNatChecked ((n -i 1))) 0 (Sail.BitVec.castWidth v))

end IsaWitness.Std.Forms.Sve.Write
end
