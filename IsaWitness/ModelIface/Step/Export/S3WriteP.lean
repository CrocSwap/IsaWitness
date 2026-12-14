/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Interface.S3WriteP
public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.Cycle.Internal.S3WriteP

public section
/-! [X] (D903): closed `Step.S3WriteP.Facts` instance for `Cycle.Proof.S3V2`. -/
set_option autoImplicit false

namespace IsaWitness.Export.StepS3WriteP
variable [IsaWitness.ModelIface.Step.StepFacts]

instance : IsaWitness.ModelIface.Step.S3WriteP.Facts where
  memSet1Pair_tags := IsaWitness.ModelIface.Step.S3WriteP.memSet1Pair_tags_pf

end IsaWitness.Export.StepS3WriteP
