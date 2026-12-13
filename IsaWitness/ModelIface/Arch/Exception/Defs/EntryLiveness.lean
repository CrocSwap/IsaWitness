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
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryIesb
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryHeadRuns
public import IsaWitness.ModelIface.Arch.Exception.Internal.AbortHandoff
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryCatchRuns
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntrySErrorRuns
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryVectorRuns
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntrySyncRuns
public import IsaWitness.ModelIface.Arch.Exception.Defs.EntryReportRuns
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryReadRuns
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntrySveRuns
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryVectorOffsetFrame
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntrySpsrFrame
public import IsaWitness.ModelIface.Arch.Exception.Defs.Trace
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryPostPstate
public import IsaWitness.ModelIface.Arch.Exception.Defs.RdFrames
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryReportEl1Frame
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryReportEl2Frame
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryReportEl3Frame
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntrySaveFrame
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntrySveFrame
public import IsaWitness.ModelIface.Core.Tools.ReadCongr
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryPostRuns
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryIesbSuffix
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryIesbObserved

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
