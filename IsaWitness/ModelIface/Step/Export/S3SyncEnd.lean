/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Interface.S3SyncEnd
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.Off.SpePost
import IsaWitness.ModelIface.Step.Cycle.Internal.S3SyncEnd

public section
/-! [X] (D903): exports `ModelIface.Step.S3SyncEnd.Facts` (closed instance). -/
set_option autoImplicit false

namespace IsaWitness.Export.S3SyncEnd

instance facts
    [IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.SpePost.Facts] :
    IsaWitness.ModelIface.Step.S3SyncEnd.Facts where
  syncEnd_of_epilogueReady := IsaWitness.ModelIface.Step.S3SyncEnd.syncEnd_of_epilogueReady_pf
  pmu_edscr := IsaWitness.ModelIface.Step.S3SyncEnd.pmu_edscr_pf
  edscrOk_of_off := IsaWitness.ModelIface.Step.S3SyncEnd.edscrOk_of_off_pf

end IsaWitness.Export.S3SyncEnd
