/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.RangeFold

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.RangeFold

def downBounds (low count : Nat) : IntRange :=
  { start := (low : Int) + (count : Int) - 1, stop := low, step := -1, step_pos := by decide }

end IsaWitness.Std.RangeFold
