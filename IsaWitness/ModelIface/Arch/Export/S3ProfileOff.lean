/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Interface.S3ProfileOff
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Debug.Internal.IsbProfileRun
import IsaWitness.ModelIface.Arch.Debug.Internal.Off.Profile

public section
/-! [X] (D1026): exports `ModelIface.Arch.S3ProfileOff.Facts`. -/
set_option autoImplicit false

namespace IsaWitness.Export.S3ProfileOff

instance facts [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.ModelFacts.Kit.Debug.Internal.IsbProfileRun.Facts] :
    IsaWitness.ModelIface.Arch.S3ProfileOff.Facts where
  profileOff := IsaWitness.Std.Debug.Off.profileOff_pf
  call_profile_readinessDebug_of_off :=
    IsaWitness.Std.Debug.Off.call_profile_readinessDebug_of_off_pf

end IsaWitness.Export.S3ProfileOff
