module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.EntryReportRuns
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Arch.Exception.Defs.EntryReportRuns
public import IsaWitness.ModelIface.Arch.Exception.Defs.RepSplit
import IsaWitness.ModelIface.Arch.Exception.Internal.Irq
import IsaWitness.ModelIface.Arch.Exception.Defs.Svc
import IsaWitness.ModelIface.Arch.Exception.Internal.EntryCatchRuns
import IsaWitness.ModelIface.Arch.Exception.Internal.EntrySecurityState

/-! Definitions of `IsaWitness.Std.Arch.Exception.Internal.EntryReportRuns` (charter H6:
  definition-only module; the proofs stay in
  `IsaWitness.Std.Arch.Exception.Internal.EntryReportRuns`). -/

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime
open IsaWitness.Std.Exception.Drive (Keeps)

namespace IsaWitness.Std.Exception

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false



end IsaWitness.Std.Exception
end
