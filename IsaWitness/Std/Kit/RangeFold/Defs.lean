/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Base.Regs.GPR

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false

namespace IsaWitness.Std.RangeFold

@[expose]
def bounds (n : Nat) : IntRange := { start := 0, stop := (n : Int) - 1, step := 1 }

@[expose]
def boundsFrom (first size : Nat) : IntRange :=
  { start := first, stop := (first : Int) + size - 1, step := 1 }

end IsaWitness.Std.RangeFold
