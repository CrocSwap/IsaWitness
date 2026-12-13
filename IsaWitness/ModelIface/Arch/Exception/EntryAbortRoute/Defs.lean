module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.EntryAbortRoute.Defs
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.AbortHandoff

/-! Definitions of `IsaWitness.Std.Arch.Exception.EntryAbortRoute` (charter H6: definition-only
  module; the proofs stay in `IsaWitness.Std.Arch.Exception.EntryAbortRoute`). -/

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Exception.Drive

namespace IsaWitness.Std.Exception

set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false


end IsaWitness.Std.Exception
