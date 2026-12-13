module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.ExclusiveMonitor
public import IsaWitness.ModelIface.Core.Interface.Roots

/-! Definitions of `IsaWitness.Std.Arch.Memory.Internal.ExclusiveMonitor` (charter H6:
  definition-only module; the proofs stay in
  `IsaWitness.Std.Arch.Memory.Internal.ExclusiveMonitor`). -/

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std

set_option autoImplicit false

namespace IsaWitness.Std.Mem.ExclusiveMonitor

noncomputable section





end

end IsaWitness.Std.Mem.ExclusiveMonitor
