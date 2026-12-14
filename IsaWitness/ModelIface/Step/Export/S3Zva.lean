/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Interface.S3Zva
public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.Cycle.Internal.S3DcVa.Zva

/-! # Export `[X]` for `ModelIface.Step.S3Zva.Facts` (D899) -/

namespace IsaWitness.ModelIface.Step.Export.S3Zva
set_option autoImplicit false

public theorem facts [IsaWitness.ModelIface.Step.StepFacts] :
    IsaWitness.ModelIface.Step.S3Zva.Facts where
  zva_leaf := IsaWitness.ModelIface.Step.S3Zva.zva_leaf_pf

end IsaWitness.ModelIface.Step.Export.S3Zva
