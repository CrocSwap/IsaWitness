module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreCross
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Memory.Internal.StoreUnaligned

/-! Definitions of `IsaWitness.Std.Arch.Memory.Internal.StoreCross` (charter H6: definition-only
  module; the proofs stay in `IsaWitness.Std.Arch.Memory.Internal.StoreCross`). -/

@[expose] public noncomputable section

namespace IsaWitness.Std.Mem.Store
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
    IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof

set_option maxHeartbeats 400000


/-- The leaf updates of the first `k` plan entries. -/
def pus (P : Nat → Nat × Option LeafUpdate) (k : Nat) : List LeafUpdate :=
  (List.range k).filterMap fun i => (P i).2

end IsaWitness.Std.Mem.Store
