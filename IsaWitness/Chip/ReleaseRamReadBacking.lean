/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip
public import IsaWitness.Std.Model.Closure.UserOnly.Primitives

public section
open IsaWitness.Std.Kit.Closure.UserOnly

namespace IsaWitness.Chip
set_option autoImplicit false

/-- At an actual ordinary physical read, the profile identifies the RAM range
and the release Sail-state loader supplies the bytes of the model request.
Authority: L2 signed chip memory-map rows supply RAM membership. L4 user-page mappings and the deployment's release Sail-state loader supply physical byte backing at the read boundary. -/
def ReleaseRamReadBacking (chip : ChipProfile) (state : IsaWitness.Std.State) (size address : Nat) : Prop :=
  (∀ i, i < size → InRam chip (address + i)) ∧ ReadBacked size address state

theorem releaseRamReadBacking_iff (chip : ChipProfile) (state : IsaWitness.Std.State) (size address : Nat) :
    ReleaseRamReadBacking chip state size address ↔
      (∀ i, i < size → InRam chip (address + i)) ∧ ReadBacked size address state := Iff.rfl

end IsaWitness.Chip
end
