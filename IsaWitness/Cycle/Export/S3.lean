/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Cycle.Interface.S3.V2
public import IsaWitness.Cycle.Interface.S4
public import IsaWitness.Forms.Api
public import IsaWitness.Cycle.Proof.S3V2.Defs
public import IsaWitness.Cycle.Proof.S3V2.Class
public import IsaWitness.Arch.Interface.Facts
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Run
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.RestoreAlg
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.RestoreCompose
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.RestoreComposeMono
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchTransport
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchWord
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Facts
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.PropsWalk
public import IsaWitness.ModelIface.Step.Interface.S3ExecSet
public import IsaWitness.ModelIface.Step.Interface.S3Prefix
public import IsaWitness.ModelIface.Step.Interface.S3ExecChain
public import IsaWitness.ModelIface.Step.Interface.S3MemHelpers
import IsaWitness.Cycle.Proof.S3V2.Card
import IsaWitness.Cycle.Proof.S3V2.FormsBridge
import IsaWitness.Cycle.Proof.S3V2.RunOK
import IsaWitness.Cycle.Proof.S3V2.ExecSet
import IsaWitness.Cycle.Proof.S3V2.PartPrefix
import IsaWitness.Cycle.Proof.S3V2.PartMid
import IsaWitness.Cycle.Proof.S3V2.ReachExec
import IsaWitness.Cycle.Proof.S3WitnessedFull

public section

/-! [X] (D869/D872, Release input) The thin S3 V2 classification (`S3ClassifiedV2G`, the `s3` card
field without its inventory witness) from cycle-design `S3V2.Card.s3ClassifiedV2G_of_classes` over
the OPEN classes `S3V2Top.Leaves` / `S3V2Top.Facts canon`, plus the generic `Forms.Api.Instance`
bridges for `drawsSafe_s3_free` and `census_enc_v2`, and the discharged S3 V2 fields. Imported only
by Release (C8). -/
set_option autoImplicit false

namespace IsaWitness.Export.S3
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof

theorem s3Classified (canon : InventoryWitnesses) [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
    [IsaWitness.Cycle.Proof.S3V2Top.Leaves] [IsaWitness.Cycle.Proof.S3V2Top.Facts canon] :
    S3ClassifiedV2G canon @LandScopeQ357S :=
  s3ClassifiedV2G_of_classes (canon := canon)

/-- Unconditional `S3V2F.drawsSafe_s3_free` for any `Forms.Api.Instance`. -/
theorem drawsSafe_of_instance {Q : ∀ {α : Type}, IsaWitness.Std.State → Call α → Prop}
    {V : Prog → Prop} (I : IsaWitness.Forms.Api.Instance Q V) :
    S3PartTakenCensusV2.S3V2F.drawsSafe_s3_free I.inventory :=
  IsaWitness.Std.Cycle.Proof.S3V2.drawsSafe_of_instance I

/-- Unconditional `S3V2F.framesOk_s3_free` (D882) for any `Forms.Api.Instance`. -/
theorem framesOk_of_instance {Q : ∀ {α : Type}, IsaWitness.Std.State → Call α → Prop}
    {V : Prog → Prop} (I : IsaWitness.Forms.Api.Instance Q V) :
    S3PartTakenCensusV2.S3V2F.framesOk_s3_free I.inventory :=
  IsaWitness.Std.Cycle.Proof.S3V2.framesOk_of_instance I

/-- `S3V2F.census_enc_v2` bridge from a `Forms.Api.Instance` at `@CensusEncQV2` and
`ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm`. -/
theorem census_of_instance
    (I : IsaWitness.Forms.Api.Instance @CensusEncQV2
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm))
    (hFp : ∀ (f : Form) (d : FormData f) (hd : I.data f = some d),
      CensusFpOK (I.valid f d hd).toWitness)
    (hRk : ∀ (f : Form) (d : FormData f), I.data f = some d →
      ∀ k ∈ d.raiseKinds,
        k ∈ ([.undefined, .see, .exceptionTaken, .unpredictable] : List RaiseKind))
    (hLs64 : ∀ (f : Form) (d : FormData f), I.data f = some d →
      ∀ k ∈ ([CallKind.load64B, .store64B, .store64BRet] : List CallKind),
        k ∈ d.calls → f ∈ ls64Forms) :
    S3PartTakenCensusV2.S3V2F.census_enc_v2 I.inventory :=
  IsaWitness.Std.Cycle.Proof.S3V2.census_of_instance I hFp hRk hLs64

/-- **D886 (`s3Retry`)**: every existing retry target has a witness in any total inventory
(port of v10 `S3WitnessedFull.witnessedRetry_full`). -/
theorem witnessedRetry (canon : InventoryWitnesses)
    (htot : ∀ g, g ∉ excludedForms → (canon g).isSome)
    (s : State) (c : Translate.Cfg) (acc : IsaWitness.ModelIface.Model.AccessDescriptor) :
    WitnessedRetry canon s c acc :=
  witnessedRetry_full canon htot s c acc

/-- Discharged `S3V2Top.Leaves.execInvW_featureAt_eq` (`ExecInvW` preserves `featureAt`). -/
theorem execInvW_featureAt_eq : S3V2F.execInvW_featureAt_eq :=
  IsaWitness.Std.Cycle.Proof.S3V2.execInvW_featureAt_eq

/-- Discharged `S3V2Top.Leaves.prog_runOK_execInvTS_sets` (D882/D903). -/
theorem prog_runOK_execInvTS_sets [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal) :
    S3V2F.prog_runOK_execInvTS_sets :=
  IsaWitness.Std.Cycle.Proof.S3V2.prog_runOK_execInvTS_sets hCL

/-- Discharged `S3V2Top.Facts.s3_partPrefix` (D903 3/11). -/
theorem s3_partPrefix (canon : InventoryWitnesses)
    [IsaWitness.ModelIface.Step.S3Prefix.Facts] :
    S3V2F.s3_partPrefix canon :=
  IsaWitness.Std.Cycle.Proof.S3V2.s3_partPrefix canon

/-- Discharged `S3V2Top.Facts.s3_partMid` (D903/D998). -/
theorem s3_partMid (canon : InventoryWitnesses)
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
    (hSA : ∀ c mem acc va, (Translate.translate c mem acc va).residuals = [] →
      (Translate.translate c mem acc va).alts.length = 1)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt) :
    S3V2F.s3_partMid canon :=
  IsaWitness.Std.Cycle.Proof.S3V2.s3_partMid canon hCL hSA hS4

/-- Discharged `S3V2Top.Facts.reachExec_execInv` (D903/D998). -/
theorem reachExec_execInv (canon : InventoryWitnesses)
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Run.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
    (hSA : ∀ c mem acc va, (Translate.translate c mem acc va).residuals = [] →
      (Translate.translate c mem acc va).alts.length = 1)
    (hWUF : IsaWitness.Std.ArchFacts.WalkUpdateIsFlags)
    (hSWC : IsaWitness.Std.ArchFacts.CfgAtSharedWalkControls)
    (hRA8 : ∀ c mem acc va, ∀ d ∈ (Translate.translate c mem acc va).reads, d % 8 = 0)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt) :
    S3V2F.reachExec_execInv canon :=
  IsaWitness.Std.Cycle.Proof.S3V2.reachExec_execInv canon hCL hSA hWUF hSWC hRA8 hS4

/-- Discharged `S3V2Top.Facts.memPremises_reachExec` (D903/D998). -/
theorem memPremises_reachExec (canon : InventoryWitnesses)
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Run.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
    (hSA : ∀ c mem acc va, (Translate.translate c mem acc va).residuals = [] →
      (Translate.translate c mem acc va).alts.length = 1)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt) :
    S3V2F.memPremises_reachExec canon :=
  IsaWitness.Std.Cycle.Proof.S3V2.memPremises_reachExec canon hCL hSA hS4

/-- Discharged `S3V2Top.Facts.s3_partReadyExec` (D903/D998). -/
theorem s3_partReadyExec (canon : InventoryWitnesses)
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Run.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
    (hSA : ∀ c mem acc va, (Translate.translate c mem acc va).residuals = [] →
      (Translate.translate c mem acc va).alts.length = 1)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt) :
    S3V2F.s3_partReadyExec canon :=
  IsaWitness.Std.Cycle.Proof.S3V2.s3_partReadyExec canon hCL hSA hS4

end IsaWitness.Export.S3
