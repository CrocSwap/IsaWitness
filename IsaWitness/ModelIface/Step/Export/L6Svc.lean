/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Interface.L6Svc
public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.Cycle.Internal.L6Svc

public noncomputable section

namespace IsaWitness.Export.L6Svc

instance facts [IsaWitness.ModelIface.Step.StepFacts] :
    IsaWitness.ModelIface.Step.L6Svc.Facts :=
  IsaWitness.ModelIface.Step.Cycle.Internal.L6Svc.facts_inst

end IsaWitness.Export.L6Svc
