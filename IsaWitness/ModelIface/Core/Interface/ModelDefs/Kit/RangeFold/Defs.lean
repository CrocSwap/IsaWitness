/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Core [F] (D617, H6): the definitions of v10 `IsaWitness.Std.Kit.RangeFold.Defs` that ModelFacts
statements mention
(closure), verbatim; split out by splitDefs.py. The theorems stay in `Core.P` beside them. -/

namespace IsaWitness.Std.RangeFold
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false
@[expose]
def bounds (n : Nat) : IntRange := { start := 0, stop := (n : Int) - 1, step := 1 }

@[expose]
def boundsFrom (first size : Nat) : IntRange :=
  { start := first, stop := (first : Int) + size - 1, step := 1 }

end IsaWitness.Std.RangeFold
