/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.EntryLiveness
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Arch.Exception.Defs.EntryLiveness
public import IsaWitness.Arch.Interface.Exception.EntryLiveness
import IsaWitness.ModelIface.Arch.Exception.Internal.EntryIesb
import IsaWitness.ModelIface.Arch.Exception.Internal.EntryHeadRuns
import IsaWitness.ModelIface.Arch.Exception.Internal.AbortHandoff
import IsaWitness.ModelIface.Arch.Exception.Internal.EntryCatchRuns
import IsaWitness.ModelIface.Arch.Exception.Internal.EntrySErrorRuns
import IsaWitness.ModelIface.Arch.Exception.Internal.EntryVectorRuns
import IsaWitness.ModelIface.Arch.Exception.Internal.EntrySyncRuns
public import IsaWitness.ModelIface.Arch.Exception.Defs.EntryReportRuns
import IsaWitness.ModelIface.Arch.Exception.Internal.EntryReadRuns
import IsaWitness.ModelIface.Arch.Exception.Internal.EntrySveRuns
import IsaWitness.ModelIface.Arch.Exception.Internal.EntryVectorOffsetFrame
import IsaWitness.ModelIface.Arch.Exception.Internal.EntrySpsrFrame
public import IsaWitness.ModelIface.Arch.Exception.Defs.Trace
import IsaWitness.ModelIface.Arch.Exception.Internal.EntryPostPstate
public import IsaWitness.ModelIface.Arch.Exception.Defs.RdFrames
import IsaWitness.ModelIface.Arch.Exception.Internal.EntryReportEl1Frame
import IsaWitness.ModelIface.Arch.Exception.Internal.EntryReportEl2Frame
import IsaWitness.ModelIface.Arch.Exception.Internal.EntryReportEl3Frame
import IsaWitness.ModelIface.Arch.Exception.Internal.EntrySaveFrame
import IsaWitness.ModelIface.Arch.Exception.Internal.EntrySveFrame
public import IsaWitness.ModelIface.Core.Tools.ReadCongr
import IsaWitness.ModelIface.Arch.Exception.Internal.EntryPostRuns
import IsaWitness.ModelIface.Arch.Exception.Internal.EntryIesbSuffix
import IsaWitness.ModelIface.Arch.Exception.Internal.EntryIesbObserved

/-! Definitions of `IsaWitness.Std.Arch.Exception.Internal.EntryLiveness` (charter H6:
  definition-only module; the proofs stay in
  `IsaWitness.Std.Arch.Exception.Internal.EntryLiveness`). -/

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Regime
open IsaWitness.Std.Kit.Core.ObservationFrame IsaWitness.Std.UserView.LocAlg
open IsaWitness.Std.Exception.Iesb IsaWitness.Std.SimdAccess IsaWitness.Std.Mem
    IsaWitness.Std.Kit.StepRuntime
namespace IsaWitness.Std.Exception

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false



end IsaWitness.Std.Exception
