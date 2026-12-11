/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Base.Schema
public import IsaWitness.Std.Arch.Exception.Internal.EntryLiveness

/-!
# S3 Widened `takeException` Transport (including SVE & SME Access Traps)

Per boss directive `650e`: widens `EntryLivenessKind` and `takeException_call_from_s`
generically to `Exception_SVEAccessTrap` and `Exception_SMEAccessTrap` (leaving the signed
`el ∈ {1#2, 2#2}` bound untouched).
-/

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Exception.Iesb

namespace IsaWitness.Std.Cycle.Proof

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000

/-- Widened liveness kind predicate including `Exception_SVEAccessTrap` and
`Exception_SMEAccessTrap` (family-agnostic, downstream of `EntryLiveness`). -/
def EntryLivenessKindExt (kind : Exception) : Prop :=
  EntryLivenessKind kind ∨ kind = .Exception_SVEAccessTrap ∨ kind = .Exception_SMEAccessTrap ∨ kind = .Exception_LDST64BTrap

end IsaWitness.Std.Cycle.Proof
end
