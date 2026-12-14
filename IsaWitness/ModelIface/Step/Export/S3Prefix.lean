/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Interface.S3Prefix
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Run
import IsaWitness.ModelIface.Step.Cycle.Internal.S3Prefix

public section
/-! [X] (D903): exports `ModelIface.Step.S3Prefix.Facts` (closed instance). -/
set_option autoImplicit false

namespace IsaWitness.Export.S3Prefix

instance facts
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Run.Facts] :
    IsaWitness.ModelIface.Step.S3Prefix.Facts where
  partPrefix_step := IsaWitness.ModelIface.Step.S3Prefix.partPrefix_step_pf

end IsaWitness.Export.S3Prefix
