/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Interface.S3CallSub
public import IsaWitness.ModelIface.Arch.Interface.S3TakeExcSveSme
public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.Cycle.Internal.S3CallSub.Exclusive
import IsaWitness.ModelIface.Step.Cycle.Internal.S3CallSub.Atomic
import IsaWitness.ModelIface.Step.Cycle.Internal.S3CallSub.Exc
import IsaWitness.ModelIface.Step.Cycle.Internal.S3CallSub.WriteP
import IsaWitness.ModelIface.Step.Cycle.Internal.S3CallSub.Read

/-! # Export `[X]` for `ModelIface.Step.S3CallSub.Facts` (D1029) -/

namespace IsaWitness.ModelIface.Step.Export.S3CallSub
set_option autoImplicit false

public noncomputable instance [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.Arch.S3TakeExcSveSme.Facts] :
    IsaWitness.ModelIface.Step.S3CallSub.Facts where
  exclusivePass_step := IsaWitness.ModelIface.Step.S3CallSub.exclusivePass_step
  setExclusive_step := IsaWitness.ModelIface.Step.S3CallSub.setExclusive_step
  memAtomic_step := IsaWitness.ModelIface.Step.S3CallSub.memAtomic_step
  exc_step := IsaWitness.ModelIface.Step.S3CallSub.exc_step
  memSet2_normal_or_taken := IsaWitness.ModelIface.Step.S3CallSub.memSet2_normal_or_taken
  memSet1_normal_or_taken := IsaWitness.ModelIface.Step.S3CallSub.memSet1_normal_or_taken
  memRead1_normal_or_taken := IsaWitness.ModelIface.Step.S3CallSub.memRead1_normal_or_taken
  memRead_normal_or_taken := IsaWitness.ModelIface.Step.S3CallSub.memRead_normal_or_taken

end IsaWitness.ModelIface.Step.Export.S3CallSub
