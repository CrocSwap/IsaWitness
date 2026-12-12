/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Kit.RangeFold.Defs

@[expose] public section
namespace IsaWitness.Std.Forms.Sve.Fill
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false

/-- Replace element i of an accumulator, retaining every other bit. -/
def put {n size : Nat} (i : Nat) (v : BitVec size) (acc : BitVec n) : BitVec n :=
  Sail.BitVec.castWidth (Sail.BitVec.updateSubrange acc
    (Sail.Int.toNatChecked ((((i : Int) +i 1) *i size) -i 1))
    (Sail.Int.toNatChecked ((i : Int) *i size)) (Sail.BitVec.castWidth v))

def fill {n size : Nat} (elements : Nat) (value : Int → BitVec size) (init : BitVec n) : BitVec n :=
  (List.range' 0 elements).foldl (fun acc i => put i (value i) acc) init

end IsaWitness.Std.Forms.Sve.Fill
end
