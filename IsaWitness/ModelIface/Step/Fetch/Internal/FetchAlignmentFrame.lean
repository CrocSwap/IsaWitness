/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Fetch.Internal.FetchReadGuards
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Tools.NoUser
namespace IsaWitness.Std.Exception

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 22000
set_option maxHeartbeats 4000000

source_success_projection_frame guardAfterAlign : AArch64_CheckPCAlignment () using fetchGuards

end IsaWitness.Std.Exception
end
