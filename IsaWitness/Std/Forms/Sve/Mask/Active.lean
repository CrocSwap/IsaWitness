/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Mask.Defs

@[expose] public section
namespace IsaWitness.Std.Forms.Sve.Mask
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false

def active {p : Nat} (mask : BitVec p) (w i : Int) : Bool := atBit mask w i == 1#1

def activeIndex {p : Nat} (mask : BitVec p) (w i : Int) : Option Int :=
  if active mask w i then some i else none

def anyActive {p : Nat} (mask : BitVec p) (w : Int) : Bool :=
  let n := (fdiv_int (Sail.BitVec.length mask) (fdiv_int w 8)).toNat
  let d := direction n true
  (scan (activeIndex mask w) d.step n d.start).getD (-1) ≥b 0

end IsaWitness.Std.Forms.Sve.Mask
end
