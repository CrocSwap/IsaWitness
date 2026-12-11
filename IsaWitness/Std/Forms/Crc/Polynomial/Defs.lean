/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.Reversal.Bit
public import IsaWitness.Std.Kit.RangeFoldDown

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.Crc

def polyStep {w : Nat} (poly : BitVec 32) (i : Int) (data : BitVec w) : BitVec w :=
  let hi := Sail.Int.toNatChecked (i - 1)
  let test := BitVec.setWidth 1 (Sail.BitVec.join1 [Sail.BitVec.access data (Sail.Int.toNatChecked i)])
  if test == 1#1 then
    let low : BitVec i.toNat := Sail.BitVec.castWidth (Sail.BitVec.extractLsb data hi 0)
    let divisor : BitVec i.toNat := Sail.BitVec.castWidth (poly +++ Zeros (n := Sail.Int.toNatChecked (i - 32)))
    Sail.BitVec.updateSubrange data hi 0 (Sail.BitVec.castWidth (low ^^^ divisor))
  else data

def remainder {w : Nat} (poly : BitVec 32) (data : BitVec w) : BitVec 32 :=
  let indices : List Nat := (List.range (w - 32)).reverse.map (fun i => 32 + i)
  let final := indices.foldl (fun v (i : Nat) => polyStep poly (i : Int) v) data
  final.extractLsb' 0 32

end IsaWitness.Std.Forms.Crc
