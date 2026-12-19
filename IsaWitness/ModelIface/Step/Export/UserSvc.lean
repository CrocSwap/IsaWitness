/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Interface.UserSvc
public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.Cycle.Internal.UserSvc

public noncomputable section

namespace IsaWitness.Export.UserSvc

instance facts [IsaWitness.ModelIface.Step.StepFacts] :
    IsaWitness.ModelIface.Step.UserSvc.Facts :=
  IsaWitness.ModelIface.Step.Cycle.Internal.UserSvc.facts_inst

end IsaWitness.Export.UserSvc
