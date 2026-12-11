/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.RangeFold

@[expose] public section

-- CORE: a complete byte write has no dependency on the destination's initialization draw.
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false

namespace IsaWitness.Std.PackedBytes

def writeByte {width : Nat} (value : Nat → BitVec 8) (i : Nat) (acc : BitVec width) : BitVec width :=
  Sail.set_slice 8 acc (8 * i) (value i)

def fold {width : Nat} (count : Nat) (value : Nat → BitVec 8) (init : BitVec width) : BitVec width :=
  (List.range' 0 count).foldl (fun acc i => writeByte value i acc) init

end IsaWitness.Std.PackedBytes
