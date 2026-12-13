module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.Interface.Defs.Shadow.DebugLimit.Defs
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Tools.Pilot.Driver
public import IsaWitness.Base.Interface.Readiness

/-! Definitions of `IsaWitness.Std.Arch.Shadow.DebugLimit` (charter H6: definition-only module; the
  proofs stay in `IsaWitness.Std.Arch.Shadow.DebugLimit`). -/

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.Register
namespace IsaWitness.Std.Shadow
set_option autoImplicit false


end IsaWitness.Std.Shadow
