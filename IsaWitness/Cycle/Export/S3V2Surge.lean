/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Cycle.Proof.S3V2.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.ModelIface.Arch.Interface.S3Straddle
public import IsaWitness.ModelIface.Step.Interface.S3SyncEnd
public import IsaWitness.ModelIface.Step.Interface.S3MemHelpers
public import IsaWitness.ModelIface.Step.Interface.S3Undef
public import IsaWitness.ModelIface.Step.Interface.S3Straddle
public import IsaWitness.ModelIface.Step.Interface.S3WriteP
public import IsaWitness.ModelIface.Step.Interface.S3DataAbort
public import IsaWitness.ModelIface.Step.Interface.S3MemSet
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.RestoreAlg
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.RestoreComposeMono
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.Off.Pmu
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.PropsWalk
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Facts
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.RestoreCompose
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchTransport
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.Internal.Receipt.Transport
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StorePair
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StoreProof
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StoreUnaligned
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Security
import IsaWitness.Cycle.Proof.S3V2.TopLevelEq
import IsaWitness.Cycle.Proof.S3V2.EarlyEnd
import IsaWitness.Cycle.Proof.S3V2.Retire
import IsaWitness.Cycle.Proof.S3V2.MemArgs
import IsaWitness.Cycle.Proof.S3V2.UndefRetry
import IsaWitness.Cycle.Proof.S3V2.StraddleRead
import IsaWitness.Cycle.Proof.S3V2.StraddleWriteP
import IsaWitness.Cycle.Proof.S3V2.WriteV2

public section
/-! [X] (D903, S3V2 surge-a) Proves assigned `S3V2Top.Leaves` fields
(`topLevel_eq`, `earlyEndDone_of_execW`, `retire_of_ready`, `writePQ_of`,
`memExclusiveArgs_gap`, `undefined_entryV2`, `retryRun`,
`memReadPremise_of_readQ_any`, `memReadPPremise_of_readPQ_any`,
`memWritePPremise_of_writePQ_any`, `memWrite_runOK2_of_writeV2`). -/
set_option autoImplicit false

namespace IsaWitness.Export.S3V2Surge
open IsaWitness.Std.Cycle.Proof

theorem topLevel_eq [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts] :
    S3V2F.topLevel_eq :=
  IsaWitness.Std.Cycle.Proof.S3V2Surge.topLevel_eq

theorem earlyEndDone_of_execW [IsaWitness.ModelIface.Step.S3SyncEnd.Facts] :
    S3V2F.earlyEndDone_of_execW :=
  IsaWitness.Std.Cycle.Proof.S3V2Surge.earlyEndDone_of_execW

theorem retire_of_ready
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts]
    [IsaWitness.ModelIface.Step.S3SyncEnd.Facts] :
    S3V2F.retire_of_ready :=
  IsaWitness.Std.Cycle.Proof.S3V2Surge.retire_of_ready

theorem writePQ_of : S3V2F.writePQ_of :=
  IsaWitness.Std.Cycle.Proof.S3V2Surge.writePQ_of

theorem memExclusiveArgs_gap
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts] :
    S3V2F.memExclusiveArgs_gap :=
  IsaWitness.Std.Cycle.Proof.S3V2Surge.memExclusiveArgs_gap

theorem undefined_entryV2
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.Internal.Receipt.Transport.Facts]
    [IsaWitness.ModelIface.Step.S3Undef.Facts] :
    S3V2F.undefined_entryV2 :=
  IsaWitness.Std.Cycle.Proof.S3V2Surge.undefined_entryV2

theorem retryRun
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.Internal.Receipt.Transport.Facts]
    [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
    [IsaWitness.ModelIface.Step.S3Undef.Facts] :
    S3V2F.retryRun :=
  IsaWitness.Std.Cycle.Proof.S3V2Surge.retryRun

theorem memReadPremise_of_readQ_any
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.S3Straddle.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [IsaWitness.ModelIface.Step.S3Straddle.Facts] :
    S3V2F.memReadPremise_of_readQ_any :=
  IsaWitness.Std.Cycle.Proof.S3V2Surge.memReadPremise_of_readQ_any_pf

theorem memReadPPremise_of_readPQ_any
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.S3Straddle.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [IsaWitness.ModelIface.Step.S3Straddle.Facts] :
    S3V2F.memReadPPremise_of_readPQ_any :=
  IsaWitness.Std.Cycle.Proof.S3V2Surge.memReadPPremise_of_readPQ_any_pf


theorem memWritePPremise_of_writePQ_any
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.S3Straddle.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [IsaWitness.ModelIface.Step.S3Straddle.Facts]
    [IsaWitness.ModelIface.Step.S3WriteP.Facts] :
    S3V2F.memWritePPremise_of_writePQ_any :=
  IsaWitness.Std.Cycle.Proof.S3V2Surge.memWritePPremise_of_writePQ_any_pf


theorem memWrite_runOK2_of_writeV2
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.S3Straddle.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.Internal.Receipt.Transport.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [IsaWitness.ModelIface.Step.S3Straddle.Facts]
    [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
    [IsaWitness.ModelIface.Step.S3WriteP.Facts]
    [IsaWitness.ModelIface.Step.S3DataAbort.Facts]
    [IsaWitness.ModelIface.Step.S3MemSet.Facts] :
    S3V2F.memWrite_runOK2_of_writeV2 :=
  IsaWitness.Std.Cycle.Proof.S3V2Surge.memWrite_runOK2_of_writeV2_pf

end IsaWitness.Export.S3V2Surge
