/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Mask.Defs

@[expose] public section
namespace IsaWitness.Std.Forms.Sve.Whilelo
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false

open Mask

def findBit (test : Int → Option (BitVec 1)) (n : Nat) (rev : Bool) (fallback : BitVec 1) : BitVec 1 :=
  let d := direction n rev
  (scan test d.step n d.start).getD fallback

def select {p : Nat} (mask x : BitVec p) (w i : Int) : Option (BitVec 1) :=
  if atBit mask w i == 1#1 then some (atBit x w i) else none

def nonzero {p : Nat} (mask x : BitVec p) (w i : Int) : Option (BitVec 1) :=
  if (atBit mask w i == 1#1 && atBit x w i == 1#1) then some 0#1 else none

def flags {p : Nat} (mask x : BitVec p) (w : Int) : BitVec 4 :=
  let n := (fdiv_int (Sail.BitVec.length x) (fdiv_int w 8)).toNat
  let first := findBit (select mask x w) n false 0#1
  let zero := findBit (nonzero mask x w) n false 1#1
  let last := findBit (select mask x w) n true 0#1
  first +++ zero +++ (Complement.complement last) +++ 0#1

end IsaWitness.Std.Forms.Sve.Whilelo
end
