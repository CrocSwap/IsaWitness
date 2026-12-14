/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Interface.L6Bti
public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.Cycle.Internal.S3Undef

public section
namespace IsaWitness.Export.L6Bti
instance facts [IsaWitness.ModelIface.Step.StepFacts] : IsaWitness.ModelIface.Step.L6Bti.Facts :=
  ⟨IsaWitness.ModelIface.Step.S3Undef.bti_take_at_pf⟩
end IsaWitness.Export.L6Bti
