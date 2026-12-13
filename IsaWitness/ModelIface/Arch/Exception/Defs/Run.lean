module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Run
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Feat

/-! Definitions of `IsaWitness.Std.Arch.Exception.Internal.Run` (charter H6: definition-only module;
  the proofs stay in `IsaWitness.Std.Arch.Exception.Internal.Run`). -/

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false




end IsaWitness.Std.Exception
