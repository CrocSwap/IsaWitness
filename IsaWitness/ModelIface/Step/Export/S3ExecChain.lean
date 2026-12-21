/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.RestoreComposeMono
public import IsaWitness.ModelIface.Step.Interface.S3ExecChain
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.Config
import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.Off.Pmu
import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.Off.SpePre
import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Run
import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.RestoreAlg
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.RestoreCompose
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.RestoreComposeMono
public import IsaWitness.ModelIface.Arch.Interface.Open.FetchCongr
import IsaWitness.ModelIface.Step.Cycle.Internal.S3ExecChain
import IsaWitness.ModelIface.Step.Cycle.Internal.S3UserMid

public section
/-! [X] (D903): exports `ModelIface.Step.S3ExecChain.Facts` (closed instance). -/
set_option autoImplicit false

namespace IsaWitness.Export.S3ExecChain

instance facts
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.SpePre.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Run.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open] :
    IsaWitness.ModelIface.Step.S3ExecChain.Facts where
  reachFetch_step := IsaWitness.ModelIface.Step.S3ExecChain.reachFetch_step_pf
  ifetchAcc_scoped_step := IsaWitness.ModelIface.Step.S3ExecChain.ifetchAcc_scoped_step_pf
  fetch_mapped_regs_step := IsaWitness.ModelIface.Step.S3ExecChain.fetch_mapped_regs_step_pf
  userMid_step := IsaWitness.ModelIface.Step.S3ExecChain.userMid_step_pf

end IsaWitness.Export.S3ExecChain
