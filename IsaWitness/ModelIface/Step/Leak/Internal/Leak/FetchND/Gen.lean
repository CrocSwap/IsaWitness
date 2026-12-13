/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.FetchND.Defs
public import IsaWitness.ModelIface.Step.Shims

/-! Generated `NoData` lemmas (`NdAuto.*`) for the fetch's fault entries: the PC-alignment fault and
    the
instruction abort, with every non-memory callee (exception entry included). -/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
namespace IsaWitness.Std.Leak.FetchND
public section
#nd_gen ArmFull.Functions.AArch64_PCAlignmentFault
#nd_gen ArmFull.Functions.AArch64_Abort
end
end IsaWitness.Std.Leak.FetchND
