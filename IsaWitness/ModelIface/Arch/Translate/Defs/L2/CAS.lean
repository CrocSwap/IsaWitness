module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Defs.Loop1

/-! Definitions of `IsaWitness.Std.Arch.Translate.Internal.L2.CAS` (charter H6: definition-only
  module; the proofs stay in `IsaWitness.Std.Arch.Translate.Internal.L2.CAS`). -/

@[expose] public noncomputable section

-- CORE: connect Sail byte stores and the descriptor compare-and-swap to
-- the walk specification's endian-aware map update and event trace.
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate

/-- A descriptor write of the eight bytes at the descriptor address. -/
def IsDescWrite (a : Nat) (ev : Event) : Prop :=
  ∃ va ak value tag, ev = .memWrite a 8 va ak value tag

end IsaWitness.Std.Translate.Proof
