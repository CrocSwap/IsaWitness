module
public import IsaWitness.Std.Arch.Exception.Defs.RestoreCompose

/-! Definitions of `IsaWitness.Std.Arch.Exception.Internal.SveRestore` (charter H6: definition-only module; the proofs stay in `IsaWitness.Std.Arch.Exception.Internal.SveRestore`). -/

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.Exception

open IsaWitness.Std

def sveFp : Footprint :=
  (List.finRange 32).map .z ++ (List.finRange 16).map .p ++ [.field ._FFR, .field ._ZA]

end IsaWitness.Std.Exception
