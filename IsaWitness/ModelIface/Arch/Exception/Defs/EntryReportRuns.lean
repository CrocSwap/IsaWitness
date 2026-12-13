/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.EntryReportRuns
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Arch.Exception.Defs.EntryReportRuns
public import IsaWitness.ModelIface.Arch.Exception.Defs.RepSplit
public import IsaWitness.ModelIface.Arch.Exception.Internal.Irq
public import IsaWitness.ModelIface.Arch.Exception.Defs.Svc
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryCatchRuns
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntrySecurityState

/-! Definitions of `IsaWitness.Std.Arch.Exception.Internal.EntryReportRuns` (charter H6:
  definition-only module; the proofs stay in
  `IsaWitness.Std.Arch.Exception.Internal.EntryReportRuns`). -/

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime
open IsaWitness.Std.Exception.Drive (Keeps)

namespace IsaWitness.Std.Exception

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false



end IsaWitness.Std.Exception
end
