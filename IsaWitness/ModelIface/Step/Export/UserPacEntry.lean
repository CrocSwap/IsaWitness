/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Interface.UserPacEntry
public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.Cycle.Internal.S3Undef

public section
namespace IsaWitness.Export.UserPacEntry
instance facts [IsaWitness.ModelIface.Step.StepFacts] :
    IsaWitness.ModelIface.Step.UserPacEntry.Facts :=
  ⟨IsaWitness.ModelIface.Step.S3Undef.pac_take_pf⟩
end IsaWitness.Export.UserPacEntry
