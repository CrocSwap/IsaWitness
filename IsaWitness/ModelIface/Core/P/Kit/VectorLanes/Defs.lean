/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorLanes.Defs
public import IsaWitness.ModelIface.Core.P.Model.EndOfDecode

@[expose] public noncomputable section

-- CORE: Bounds make the model rotations and lane projections total pure bitvector operations.
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false

namespace IsaWitness.Std.VectorLanes

@[expose]
def rotateLeft {w : Nat} (x : BitVec w) (amount : Nat) : BitVec w :=
  if amount == 0 then x else ROR x (w - amount)



end IsaWitness.Std.VectorLanes
