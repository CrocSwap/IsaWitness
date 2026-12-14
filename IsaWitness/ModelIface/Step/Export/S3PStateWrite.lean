/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Interface.S3PStateWrite
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.Config
import IsaWitness.ModelIface.Step.Cycle.Internal.S3PStateWrite

public section
/-! [X] (D899): exports `ModelIface.Step.S3PStateWrite.Facts` (closed instance). -/
set_option autoImplicit false

namespace IsaWitness.Export.S3PStateWrite

instance facts
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts] :
    IsaWitness.ModelIface.Step.S3PStateWrite.Facts where
  pstate_data_keeps_debugOff :=
    IsaWitness.ModelIface.Step.S3PStateWrite.pstate_data_keeps_debugOff_pf
  pstate_data_keeps_cfgAt :=
    IsaWitness.ModelIface.Step.S3PStateWrite.pstate_data_keeps_cfgAt_pf
  cpsr_allowed_run :=
    IsaWitness.ModelIface.Step.S3PStateWrite.cpsr_allowed_run_pf

end IsaWitness.Export.S3PStateWrite
