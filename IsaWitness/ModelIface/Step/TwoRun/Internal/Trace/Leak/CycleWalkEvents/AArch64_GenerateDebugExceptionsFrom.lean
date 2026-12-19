/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.CycleWalkEventsBase
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.CycleWalkEventsBase
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section
namespace IsaWitness.Std.Leak
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Core.ObservationFrame
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

set_option isawitness.sourceFrame.projectionFacts "IsaWitness.Std.Leak.occLabel_events" in
source_projection_frame WalkEvents.ArmFull.Functions.AArch64_GenerateDebugExceptionsFrom :
  (fun (a0 : BitVec 2) (a1 : SecurityState) (a2 : BitVec 1) => AArch64_GenerateDebugExceptionsFrom
   a0 a1 a2)
      using eventsObs

end IsaWitness.Std.Leak
end
