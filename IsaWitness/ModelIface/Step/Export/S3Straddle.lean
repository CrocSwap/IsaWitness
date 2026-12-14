/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Interface.S3Straddle
public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.Cycle.Internal.S3Straddle

public section
/-! [X] (D903): closed Step-layer straddle, BigEndian, and debug helpers for `S3V2`. -/
set_option autoImplicit false

namespace IsaWitness.Export.StepS3Straddle
variable [IsaWitness.ModelIface.Step.StepFacts]

instance : IsaWitness.ModelIface.Step.S3Straddle.Facts where
  el0_regime_e0pd1 := IsaWitness.ModelIface.Step.S3Straddle.el0_regime_e0pd1_pf
  bigEndian_eq_of_regs := IsaWitness.ModelIface.Step.S3Straddle.bigEndian_eq_of_regs_pf
  el0_scope_debug_of_regs := IsaWitness.ModelIface.Step.S3Straddle.el0_scope_debug_of_regs_pf

end IsaWitness.Export.StepS3Straddle
