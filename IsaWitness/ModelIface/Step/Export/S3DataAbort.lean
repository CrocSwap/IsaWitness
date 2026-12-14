/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Interface.S3DataAbort
public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.Cycle.Internal.S3ReadyRegs
import IsaWitness.ModelIface.Step.Cycle.Internal.S3DataAbort

public section
/-! [X] (D903): closed `Step.S3DataAbort.Facts` instance for `Cycle.Proof.S3V2`. -/
set_option autoImplicit false

namespace IsaWitness.Export.StepS3DataAbort
variable [IsaWitness.ModelIface.Step.StepFacts]

instance : IsaWitness.ModelIface.Step.S3DataAbort.Facts where
  cycleExecReady_sameRegs := IsaWitness.ModelIface.Step.S3ReadyRegs.cycleExecReady_sameRegs_pf
  dataAbort_take := IsaWitness.ModelIface.Step.S3DataAbort.dataAbort_take_pf
  alignmentAbort_take := IsaWitness.ModelIface.Step.S3DataAbort.alignmentAbort_take_pf

end IsaWitness.Export.StepS3DataAbort
