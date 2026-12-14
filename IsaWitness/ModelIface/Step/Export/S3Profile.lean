/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Interface.S3Profile
public import IsaWitness.ModelIface.Arch.Interface.S3ProfileOff
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.RestoreComposeMono
import IsaWitness.ModelIface.Step.Cycle.Internal.S3Profile

public section
/-! [X] (D1026): exports `ModelIface.Step.S3Profile.Facts`. -/
set_option autoImplicit false

namespace IsaWitness.ModelIface.Step.Export.S3Profile

instance facts [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.Arch.S3ProfileOff.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts] :
    IsaWitness.ModelIface.Step.S3Profile.Facts where
  profile_ok := IsaWitness.ModelIface.Step.S3Profile.profile_ok_pf

end IsaWitness.ModelIface.Step.Export.S3Profile
