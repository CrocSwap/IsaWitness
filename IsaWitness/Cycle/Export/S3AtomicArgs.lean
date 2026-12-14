/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Cycle.Proof.S3V2.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.PropsWalk
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Facts
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.RestoreCompose
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Security
public import IsaWitness.ModelIface.Step.Interface.S3MemHelpers
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.BigEndian
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.LoadStore.Pair
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StorePair
public import IsaWitness.ModelIface.Arch.Interface.Open.DcTranslate
import IsaWitness.Cycle.Proof.S3V2.AtomicArgs

public section
/-! [X] (D971, l4-fidelity) Proves `S3V2Top.Facts.memAtomicArgs_of_gapCtx`. -/
set_option autoImplicit false

namespace IsaWitness.Export.S3AtomicArgs
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof

theorem memAtomicArgs_of_gapCtx
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.BigEndian.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.LoadStore.Pair.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.DcTranslate.Open]
    {canon : InventoryWitnesses}
    (hMR : S3V2F.memPremises_reachExec canon)
    (hRE : S3V2F.reachExec_execInv canon) :
    S3V2F.memAtomicArgs_of_gapCtx canon :=
  IsaWitness.Std.Cycle.Proof.S3V2Atomic.memAtomicArgs_of_gapCtx hMR hRE

end IsaWitness.Export.S3AtomicArgs
