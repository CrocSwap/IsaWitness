/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Seg4Split
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Head5
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Only
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEventsBase
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkEventsBase
public import IsaWitness.ModelIface.Step.Shims
variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Leak
namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
set_option isawitness.sourceFrame.projectionFacts "IsaWitness.Std.Leak.occLabel_events"

source_projection_frame seg4pre_log : fun (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64)
    (vo : Int) =>
  seg4pre el rec ret vo using eventsObs
end IsaWitness.Std.Exception
end
