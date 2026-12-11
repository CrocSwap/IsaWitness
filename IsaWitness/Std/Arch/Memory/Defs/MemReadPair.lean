module
public import IsaWitness.Std.Arch.Memory.Internal.ReadPlanCore
public import IsaWitness.Std.Arch.Memory.Internal.StoreUnaligned

/-! Definitions of `IsaWitness.Std.Arch.Memory.Internal.MemReadPair` (charter H6: definition-only module; the proofs stay in `IsaWitness.Std.Arch.Memory.Internal.MemReadPair`). -/

@[expose] public section

namespace IsaWitness.Std.Mem.Store
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof

set_option maxHeartbeats 800000

abbrev readHalf (n : Nat) : Nat := Int.toNatChecked ((n : Int).ediv 2)

end IsaWitness.Std.Mem.Store
