/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryProfileOwner
import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
noncomputable section

/-! Register frame for the profiling-buffer enable query. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Core.ObservationFrame
namespace IsaWitness.Std.Exception.Iesb
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 300000

set_option isawitness.sourceFrame.projectionFacts
    "IsaWitness.Std.Exception.Iesb.effectiveNs_regs,IsaWitness.Std.Exception.Iesb.profilingOwner_r\
    egs" in
source_projection_frame profilingBuffer_regs : ProfilingBufferEnabled () using (fun s : State =>
    s.regs)

end IsaWitness.Std.Exception.Iesb
