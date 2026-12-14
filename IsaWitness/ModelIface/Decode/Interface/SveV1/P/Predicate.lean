/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.Interface.SveV1.P.Vector

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
namespace IsaWitness.Std.SveV1

namespace Write
def updateP (i : Fin 16) (v : BitVec 256) (r : Regs) : Regs :=
  { r with _P := r._P.set i v }

def predicateValue {n : Nat} (old : BitVec 256) (v : BitVec n) (zeroUpper : Bool) : BitVec 256 :=
  if zeroUpper then v.zeroExtend 256
  else Sail.BitVec.castWidth (Sail.BitVec.updateSubrange old
    (Sail.Int.toNatChecked ((n -i 1))) 0 (Sail.BitVec.castWidth v))
end Write

namespace Ptrue
structure Fields where
  size : BitVec 2
  pattern : BitVec 5
  pd : BitVec 4

def encode (x : Fields) : BitVec 32 :=
  37#8 +++ x.size +++ 1592#12 +++ x.pattern +++ 0#1 +++ x.pd
def width (x : Fields) : Nat := Sail.Int.toNatChecked (Int.shiftl 8 x.size.toNat)

def destination (x : Fields) : Fin 16 := ⟨x.pd.toNat, x.pd.isLt⟩
def pbit (size : Nat) (count i : Int) : BitVec size :=
  Sail.BitVec.castWidth (Sail.BitVec.zeroExtend (if (i <b count) then 1#1 else 0#1) size)
end Ptrue

end IsaWitness.Std.SveV1
