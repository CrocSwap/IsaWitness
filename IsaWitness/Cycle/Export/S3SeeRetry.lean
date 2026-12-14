/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.S3V2.SeeRetry
public import IsaWitness.Cycle.Proof.S3V2.SeeRetryTarget
public import IsaWitness.Cycle.Proof.S3V2.SeeRetryRaisers

/-!
# [X] S3 V2 `s3_partSeeRetryV2_proved` export (D879 CP3 / D1009)

Exports `SeeRetry.s3_partSeeRetryV2_proved`, `SeeRetryTarget.fetchRetryTarget_proved`,
and the fully discharged `SeeRetryRaisers.s3_partSeeRetryV2_proved_full` for `Release`
consumption (C8/C14).
-/

set_option autoImplicit false
namespace IsaWitness.Export.S3SeeRetry
open Sail ArmFull
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Cycle.Proof.S3V2.SeeRetry
open IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Cycle.Proof.S3V2.SeeRetryTarget
open IsaWitness.Cycle.Proof.S3V2.SeeRetryRaisers

public section

theorem s3_partSeeRetryV2 {canon : InventoryWitnesses}
    [IsaWitness.Cycle.Proof.S3V2Top.Facts canon]
    [NonRaiserNoSee canon] [FetchRetryTarget canon] [SeeRetryRaisers canon] :
    SeeRetryV2F.S3V2F.s3_partSeeRetryV2_proved canon :=
  s3_partSeeRetryV2_proved

theorem fetchRetryTarget (canon : InventoryWitnesses)
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    (hCtl : ArchFacts.CfgAtControlLocal)
    (hLen : ∀ (c : IsaWitness.Std.Translate.Cfg) (mem : IsaWitness.Std.Translate.PhysMem)
      (acc : IsaWitness.Std.Translate.Access) (va : BitVec 64),
      (IsaWitness.Std.Translate.translate c mem acc va).residuals = [] →
      (IsaWitness.Std.Translate.translate c mem acc va).alts.length = 1)
    (hFI : s4_fetchInstr_stmt) :
    FetchRetryTarget canon :=
  fetchRetryTarget_proved canon hCtl hLen hFI

theorem s3_partSeeRetryV2_full
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Run.Facts]
    [IsaWitness.ModelIface.Decode.SimdFallthrough.Facts]
    [IsaWitness.ModelIface.Step.SeeRetryDecode.Facts]
    {canon : InventoryWitnesses}
    [IsaWitness.Cycle.Proof.S3V2Top.Facts canon]
    [NonRaiserNoSee canon]
    [FetchRetryTarget canon]
    (hOff : SeeFramesDebugOff)
    (hP : PrimNoSee)
    (hSh : RaiserShapes canon)
    (hDS_canon : ∀ (real : Type) [SailReal real] [SailReal.Laws real]
      (f : Form) (W : FormWitness f), canon f = some W →
      ∀ (c : Case W.spec.Fields), c ∈ W.spec.cases → ∀ x, (c.prog real x).DrawsSafe) :
    SeeRetryV2F.S3V2F.s3_partSeeRetryV2_proved canon :=
  s3_partSeeRetryV2_proved_full hOff hP hSh hDS_canon

theorem s3_partSeeRetryV2_direct
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Run.Facts]
    [IsaWitness.ModelIface.Decode.SimdFallthrough.Facts]
    [IsaWitness.ModelIface.Step.SeeRetryDecode.Facts]
    {canon : InventoryWitnesses}
    [NonRaiserNoSee canon]
    [FetchRetryTarget canon]
    (hReady : S3V2F.s3_partReadyExec canon)
    (hDS_free : S3PartTakenCensusV2.S3V2F.drawsSafe_s3_free canon)
    (hOff : SeeFramesDebugOff)
    (hP : PrimNoSee)
    (hSh : RaiserShapes canon)
    (hDS_canon : ∀ (real : Type) [SailReal real] [SailReal.Laws real]
      (f : Form) (W : FormWitness f), canon f = some W →
      ∀ (c : Case W.spec.Fields), c ∈ W.spec.cases → ∀ x, (c.prog real x).DrawsSafe) :
    SeeRetryV2F.S3V2F.s3_partSeeRetryV2_proved canon :=
  s3_partSeeRetryV2_proved_direct hReady hDS_free hOff hP hSh hDS_canon

end

end IsaWitness.Export.S3SeeRetry
