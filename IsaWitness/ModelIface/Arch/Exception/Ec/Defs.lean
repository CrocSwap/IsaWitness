module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Ec.Defs
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.Stmts
public import IsaWitness.ModelIface.Arch.Exception.Defs.Drive

/-! Definitions of `IsaWitness.Std.Arch.Exception.Ec` (charter H6: definition-only module; the
  proofs stay in `IsaWitness.Std.Arch.Exception.Ec`). -/

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Exception.Drive
namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option maxHeartbeats 200000


end IsaWitness.Std.Exception
