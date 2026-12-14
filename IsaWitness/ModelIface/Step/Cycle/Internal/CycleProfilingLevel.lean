/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Core.SuccessFrame (State)

namespace IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000
set_option Elab.async false

source_projection_frame profileEndLevel : SPEPostExecution ()
  using (fun state : State => state.regs.PSTATE.EL)


end IsaWitness.Std.UserView
end
