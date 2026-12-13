/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Cycle.Proof.S3V2.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.Off.SpePost
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.Off.Pmu
import IsaWitness.Cycle.Proof.S3V2.TopLevelEq
import IsaWitness.Cycle.Proof.S3V2.EarlyEnd
import IsaWitness.Cycle.Proof.S3V2.Retire

public section
/-! [X] (D903, S3V2 surge-a slice 1) Proves 3 of the 11 assigned `S3V2Top.Leaves` fields
(`topLevel_eq`, `earlyEndDone_of_execW`, `retire_of_ready`). -/
set_option autoImplicit false

namespace IsaWitness.Export.S3V2Surge
open IsaWitness.Std.Cycle.Proof

theorem topLevel_eq [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts] :
    S3V2F.topLevel_eq :=
  S3V2Surge.topLevel_eq

theorem earlyEndDone_of_execW
    [IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.SpePost.Facts] :
    S3V2F.earlyEndDone_of_execW :=
  S3V2Surge.earlyEndDone_of_execW

theorem retire_of_ready
    [IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.SpePost.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts] :
    S3V2F.retire_of_ready :=
  S3V2Surge.retire_of_ready

end IsaWitness.Export.S3V2Surge
