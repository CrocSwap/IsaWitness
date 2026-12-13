module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.EntryInterruptRoutes
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Defs.EntryLiveness
public import IsaWitness.ModelIface.Arch.Exception.Defs.IntHook
import IsaWitness.ModelIface.Arch.Exception.Internal.EntryProfileOwner
import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
import IsaWitness.ModelIface.Arch.Exception.Defs.EntryLiveness
import IsaWitness.ModelIface.Arch.Exception.Defs.IntHook

/-! Definitions of `IsaWitness.Std.Arch.Exception.Internal.EntryInterruptRoutes` (charter H6:
  definition-only module; the proofs stay in
  `IsaWitness.Std.Arch.Exception.Internal.EntryInterruptRoutes`). -/

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.Register
open IsaWitness.Std IsaWitness.Std.Regime
open IsaWitness.Std.Kit.Core.ObservationFrame

namespace IsaWitness.Std.Exception

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 700000
set_option linter.unusedSimpArgs false

















end IsaWitness.Std.Exception
