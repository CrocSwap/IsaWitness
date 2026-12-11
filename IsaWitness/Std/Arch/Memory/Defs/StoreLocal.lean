module
public import IsaWitness.Std.Arch.Memory.Defs.StorePair

/-! Definitions of `IsaWitness.Std.Arch.Memory.Internal.StoreLocal` (charter H6: definition-only module; the proofs stay in `IsaWitness.Std.Arch.Memory.Internal.StoreLocal`). -/

@[expose] public section

namespace IsaWitness.Std.Mem.Store
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof

/-- Memory after writing the new descriptors of `us`, in order. -/
def applyUs (ee : Bool) (m : PhysMem) (us : List LeafUpdate) : PhysMem :=
  us.foldl (fun m u => writeDesc m ee u.addr u.new) m

end IsaWitness.Std.Mem.Store
