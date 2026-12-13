/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Form
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Features
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Core [F] (D617, H6): the definitions of v10 `IsaWitness.Std.Kit.VectorLanes.Defs` that ModelFacts statements mention
(closure), verbatim; split out by splitDefs.py. The theorems stay in `Core.P` beside them. -/

namespace IsaWitness.Std.VectorLanes
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false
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
