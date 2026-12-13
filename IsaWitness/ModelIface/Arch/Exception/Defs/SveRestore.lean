module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.Arch.Interface.Exception.SveRestore
public import IsaWitness.ModelIface.Arch.Exception.Defs.RestoreCompose

/-! Definitions of `IsaWitness.Std.Arch.Exception.Internal.SveRestore` (charter H6: definition-only
  module; the proofs stay in `IsaWitness.Std.Arch.Exception.Internal.SveRestore`). -/

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.Exception

open IsaWitness.Std

end IsaWitness.Std.Exception
