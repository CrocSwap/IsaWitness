/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Interface.S3MemSet
public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.Cycle.Internal.S3MemSet

public section
/-! [X] (D903): closed `Step.S3MemSet.Facts` instance for `Cycle.Proof.S3V2`. -/
set_option autoImplicit false

namespace IsaWitness.Export.StepS3MemSet
variable [IsaWitness.ModelIface.Step.StepFacts]

instance : IsaWitness.ModelIface.Step.S3MemSet.Facts where
  memSet_normal_or_taken := IsaWitness.ModelIface.Step.S3MemSet.memSet_normal_or_taken_pf

end IsaWitness.Export.StepS3MemSet
