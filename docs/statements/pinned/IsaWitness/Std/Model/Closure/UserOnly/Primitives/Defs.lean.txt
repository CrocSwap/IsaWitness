/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Model.Closure.UserOnly.Contracts

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.Kit.Closure.UserOnly
set_option autoImplicit false

/-- Every byte read is backed by the memory actually used by this action. -/
def ReadBacked (size address : Nat) (state : St) : Prop :=
  ∀ i, i < size → ∃ byte, state.mem.get? (address + i) = some byte

end IsaWitness.Std.Kit.Closure.UserOnly
end
