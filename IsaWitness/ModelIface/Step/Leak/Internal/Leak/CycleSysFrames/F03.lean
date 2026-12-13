/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak
import ArmFull
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
namespace IsaWitness.Std.Leak
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Core.ObservationFrame
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

source_success_projection_frame sysFrame_newAccDesc :
  (fun (acctype : AccessType) => NewAccDesc acctype)
  using (fun s : State => (s.regs, s.mem, s.events, s.cycleCount, s.sailOutput))

end IsaWitness.Std.Leak
end
