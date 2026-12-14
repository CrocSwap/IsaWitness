/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Interface.S3TimedWait
public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.Cycle.Internal.S3TimedWait.Wfi

/-! # Export `[X]` for `ModelIface.Step.S3TimedWait.Facts` (D899) -/

namespace IsaWitness.ModelIface.Step.Export.S3TimedWait
set_option autoImplicit false

public noncomputable instance [IsaWitness.ModelIface.Step.StepFacts] :
    IsaWitness.ModelIface.Step.S3TimedWait.Facts where
  timedWait_el3_step := IsaWitness.ModelIface.Step.S3TimedWait.timedWait_el3_step_pf

end IsaWitness.ModelIface.Step.Export.S3TimedWait
