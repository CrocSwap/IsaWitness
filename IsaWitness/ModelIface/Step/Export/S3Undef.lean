/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Interface.S3Undef
public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.Cycle.Internal.S3Undef

public section
/-! [X] (D903): closed Step-layer undefined/BTI entry helpers for `Cycle.Proof.S3V2`. -/
set_option autoImplicit false

namespace IsaWitness.Export.S3Undef
variable [IsaWitness.ModelIface.Step.StepFacts]

instance : IsaWitness.ModelIface.Step.S3Undef.Facts where
  undef_take := IsaWitness.ModelIface.Step.S3Undef.undef_take_pf
  bti_take := IsaWitness.ModelIface.Step.S3Undef.bti_take_pf
  see_ready := IsaWitness.ModelIface.Step.S3Undef.see_ready_pf
  see_cfgAt := IsaWitness.ModelIface.Step.S3Undef.see_cfgAt_pf
  see_same_ready := IsaWitness.ModelIface.Step.S3Undef.see_same_ready_pf
  see_same_cfgAt := IsaWitness.ModelIface.Step.S3Undef.see_same_cfgAt_pf

end IsaWitness.Export.S3Undef
