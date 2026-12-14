/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Interface.L6SyncEnd
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.Off.SpePost
import IsaWitness.ModelIface.Step.Cycle.Internal.L6SyncEnd

public noncomputable section

namespace IsaWitness.Export.L6SyncEnd

instance facts
    [IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.SpePost.Facts] :
    IsaWitness.ModelIface.Step.L6SyncEnd.Facts :=
  IsaWitness.ModelIface.Step.Cycle.Internal.L6SyncEnd.facts_inst

end IsaWitness.Export.L6SyncEnd
