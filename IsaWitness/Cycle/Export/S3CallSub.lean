/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Cycle.Proof.S3V2.CallDispatch
public import IsaWitness.Cycle.Proof.S3V2.CallSub

/-! # Export `[X]` for `CallSubDispatchers` (D1029) -/

@[expose] public noncomputable section
namespace IsaWitness.Cycle.Export.S3CallSub
set_option autoImplicit false

/-- D1029: proves `CallSubDispatchers` (all 9 fields), closing `S3V2LeavesRemaining`. -/
theorem callSub
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.S3Straddle.Facts]
    [IsaWitness.ModelIface.Arch.S3El3Traps.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts]
    [IsaWitness.ModelIface.Step.S3WriteP.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.Internal.Receipt.Transport.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [IsaWitness.ModelIface.Step.S3Straddle.Facts]
    [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
    [IsaWitness.ModelIface.Step.S3DataAbort.Facts]
    [IsaWitness.ModelIface.Step.S3CallSub.Facts] :
    IsaWitness.Std.Cycle.Proof.S3V2CallDispatch.CallSubDispatchers :=
  IsaWitness.Std.Cycle.Proof.S3V2CallSub.callSub_proved

end IsaWitness.Cycle.Export.S3CallSub
