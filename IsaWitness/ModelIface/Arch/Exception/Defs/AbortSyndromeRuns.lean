module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.AbortSyndromeRuns
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.AbtP
public import IsaWitness.ModelIface.Arch.Debug.Defs.Off.Base

/-! Definitions of `IsaWitness.Std.Arch.Exception.Internal.AbortSyndromeRuns` (charter H6:
  definition-only module; the proofs stay in
  `IsaWitness.Std.Arch.Exception.Internal.AbortSyndromeRuns`). -/

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.StepRuntime IsaWitness.Std.Debug.Off

namespace IsaWitness.Std.Exception
set_option maxRecDepth 100000


end IsaWitness.Std.Exception
