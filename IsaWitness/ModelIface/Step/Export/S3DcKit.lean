/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Interface.S3DcKit
public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.Cycle.Internal.S3DcVa.Base

/-! # Export `[X]` for `ModelIface.Step.S3DcKit.Facts` (D1009) -/

namespace IsaWitness.ModelIface.Step.Export.S3DcKit
set_option autoImplicit false

public noncomputable instance [IsaWitness.ModelIface.Step.StepFacts] :
    IsaWitness.ModelIface.Step.S3DcKit.Facts where
  execInvW_same_regs := fun hr hti h =>
    IsaWitness.ModelIface.Step.S3DcVa.sI_same_regs _ _ hr hti h

end IsaWitness.ModelIface.Step.Export.S3DcKit
