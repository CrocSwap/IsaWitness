module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.LoadChunk
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Memory.Defs.StoreProof

/-! Definitions of `IsaWitness.Std.Arch.Memory.Internal.LoadChunk` (charter H6: definition-only
  module; the proofs stay in `IsaWitness.Std.Arch.Memory.Internal.LoadChunk`). -/

@[expose] public noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof

set_option autoImplicit false

namespace IsaWitness.Std.Mem.Store


/-- The physical address and data read after a successful translation. -/
def PhysicalReadPost {n : Nat} (s : State) (pa : Nat) (v : BitVec (n * 8)) (t : State) : Prop :=
  DataReadFrame s t ∧
    ∀ i < n, s.mem.get? (pa + i) = some (v.extractLsb' (8 * i) 8)





-- CORE: two adjacent successful physical chunks yield the byte sequence of the pair.
end IsaWitness.Std.Mem.Store
