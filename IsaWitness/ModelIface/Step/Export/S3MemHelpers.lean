/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Interface.S3MemHelpers
public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.Cycle.Internal.S3MemHelpers

public section
/-! [X] (D903): closed Step-layer memory/scope helper facts for `Cycle.Proof.S3V2`. -/
set_option autoImplicit false

namespace IsaWitness.Export.S3MemHelpers
variable [IsaWitness.ModelIface.Step.StepFacts]

instance : IsaWitness.ModelIface.Step.S3MemHelpers.Facts where
  el0_scope_debug := IsaWitness.ModelIface.Step.S3MemHelpers.el0_scope_debug_pf
  alignmentEnforced_of_regime :=
    IsaWitness.ModelIface.Step.S3MemHelpers.alignmentEnforced_of_regime_pf
  monitorSet_ready := IsaWitness.ModelIface.Step.S3MemHelpers.monitorSet_ready_pf
  monitorSet_cfgAt := IsaWitness.ModelIface.Step.S3MemHelpers.monitorSet_cfgAt_pf

end IsaWitness.Export.S3MemHelpers
