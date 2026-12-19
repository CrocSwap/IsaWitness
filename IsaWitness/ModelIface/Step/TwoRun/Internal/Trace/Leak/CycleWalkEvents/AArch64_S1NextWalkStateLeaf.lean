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
source_projection_frame WalkEvents.ArmFull.Functions.AArch64_S1NextWalkStateLeaf :
  (fun (a0 : Nat) (a1 : TTWState) (a2 : Bool) (a3 : Regime) (a4 : SecurityState) (a5 : S1TTWParams)
   (a6 : BitVec a0) => @AArch64_S1NextWalkStateLeaf a0 a1 a2 a3 a4 a5 a6)
      using eventsObs

end IsaWitness.Std.Leak
end
