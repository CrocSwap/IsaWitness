/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Interface.SveV1.P
public import ArmFull

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
namespace IsaWitness.Std.SveV1

namespace Fill
def put {n size : Nat} (i : Nat) (v : BitVec size) (acc : BitVec n) : BitVec n :=
  Sail.BitVec.castWidth (Sail.BitVec.updateSubrange acc
    (Sail.Int.toNatChecked ((((i : Int) +i 1) *i size) -i 1))
    (Sail.Int.toNatChecked ((i : Int) *i size)) (Sail.BitVec.castWidth v))

def fill {n size : Nat} (elements : Nat) (value : Int → BitVec size) (init : BitVec n) : BitVec n :=
  (List.range' 0 elements).foldl (fun acc i => put i (value i) acc) init
end Fill

namespace Dup
structure Fields where
  size : BitVec 2
  rn : BitVec 5
  zd : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  5#8 +++ x.size +++ 2062#12 +++ x.rn +++ x.zd
def width (x : Fields) : Nat := Sail.Int.toNatChecked (Int.shiftl 8 x.size.toNat)
def destination (x : Fields) : Fin 32 := ⟨x.zd.toNat, x.zd.isLt⟩

/-- Unlike a zero-register operand, register 31 in DUP selects SP. -/
def operand (rn : BitVec 5) (r : Regs) : BitVec 64 :=
  if rn.toNat = 31 then r.SP_EL0 else (r.gpr[rn.toNat]?).getD 0

def element (w : Nat) (v : BitVec 64) : BitVec w :=
  Sail.BitVec.castWidth (Sail.BitVec.extractLsb v (Sail.Int.toNatChecked ((w -i 1))) 0)
def checkedLanes (vl w : Nat) := Sail.Int.toNatChecked (Int.ediv vl w)
end Dup

end IsaWitness.Std.SveV1
