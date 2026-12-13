/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section

open Sail ArmFull ArmFull.Functions

namespace IsaWitness.Std.UserView.CycleReads
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

source_projection_frame sp_keep : fun (_ : Unit) => StatisticalProfilingEnabled ()
    using IsaWitness.Std.Exception.rmte
end IsaWitness.Std.UserView.CycleReads
end
