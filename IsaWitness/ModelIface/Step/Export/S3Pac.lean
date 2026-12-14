/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Interface.S3Pac
public import IsaWitness.ModelIface.Arch.Interface.S3PacWpDet
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Step.Interface.S3DataAbort
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.RestoreComposeMono
import IsaWitness.ModelIface.Step.Cycle.Internal.S3Pac.Dispatch

public section
/-! [X] (D1026): exports `ModelIface.Step.S3Pac.Facts`. -/
set_option autoImplicit false

namespace IsaWitness.ModelIface.Step.Export.S3Pac

instance facts [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.Step.S3DataAbort.Facts]
    [IsaWitness.ModelIface.Arch.S3PacWpDet.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts] :
    IsaWitness.ModelIface.Step.S3Pac.Facts where
  pac_step := IsaWitness.ModelIface.Step.S3Pac.pac_step_pf

end IsaWitness.ModelIface.Step.Export.S3Pac
