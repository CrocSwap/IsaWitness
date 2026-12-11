/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Model.EndOfDecode

public section

-- CORE: Bounds make the model rotations and lane projections total pure bitvector operations.
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false

namespace IsaWitness.Std.VectorLanes

@[expose]
def rotateLeft {w : Nat} (x : BitVec w) (amount : Nat) : BitVec w :=
  if amount == 0 then x else ROR x (w - amount)

@[expose]
def element {w : Nat} (x : BitVec w) (lane : Nat) (size : Nat) : BitVec size :=
  Sail.BitVec.castWidth (Sail.BitVec.extractLsb x
    (Sail.Int.toNatChecked ((lane : Int) * size + size - 1))
    (Sail.Int.toNatChecked ((lane : Int) * size)))

@[expose]
def insert {w : Nat} (x : BitVec w) (lane size : Nat) (value : BitVec size) : BitVec w :=
  Sail.BitVec.updateSubrange x (Sail.Int.toNatChecked (((lane : Int) + 1) * size - 1))
    (Sail.Int.toNatChecked ((lane : Int) * size)) (Sail.BitVec.castWidth value)

end IsaWitness.Std.VectorLanes
