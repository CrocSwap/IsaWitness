/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IsaWitness.Cycle.Proof.S3V2.SeeRetryInv

/-!
# [X] S3 V2 `seeRetryInv_of_link` export (D981)

Exports `SeeRetryInv.seeRetryInv_of_link_proved`, `SeeRetryInv.seeRetryInv_of_instance`, and
`SeeRetryInv.nonRaiserNoSee_of_instance` for `Release` consumption (C8/C14).
-/

set_option autoImplicit false
namespace IsaWitness.Export.S3SeeRetryInv
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Cycle.Proof.S3V2.SeeRetryInv

public section

theorem seeRetryInv_of_link (canon : InventoryWitnesses)
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
    (hC2 : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
    (hOff : SeeFramesDebugOff)
    (hP : PrimNoSee)
    (hClean : CanonSeeClean canon) :
    IsaWitness.Std.Cycle.Proof.S3SeeRetryFinal.S3V2F.seeRetryInv_of_link canon :=
  seeRetryInv_of_link_proved canon hC2 hOff hP hClean

theorem seeRetryInv_of_instance {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    (I : IsaWitness.Forms.Api.Instance Q V)
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
    (hC2 : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
    (hOff : SeeFramesDebugOff)
    (hP : PrimNoSee)
    (hSeeFree : ∀ f d, I.data f = some d → f ∉ IsaWitness.Cycle.Proof.S3V2.SeeRetry.seeRaiserForms →
      ∀ k ∈ d.raiseKinds, k ∈ IsaWitness.Cycle.Proof.CensusSee.seeFreeKinds)
    (hNoQuery : ∀ f d, I.data f = some d → f ∉ IsaWitness.Cycle.Proof.S3V2.SeeRetry.seeRaiserForms →
      CallKind.query ∉ d.calls)
    (hRaisers : RaiserSeeClean I.inventory) :
    IsaWitness.Std.Cycle.Proof.S3SeeRetryFinal.S3V2F.seeRetryInv_of_link I.inventory :=
  IsaWitness.Cycle.Proof.S3V2.SeeRetryInv.seeRetryInv_of_instance I hC2 hOff hP hSeeFree hNoQuery
    hRaisers

theorem nonRaiserNoSee_of_instance {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    (I : IsaWitness.Forms.Api.Instance Q V)
    (hP : PrimNoSee)
    (hSeeFree : ∀ f d, I.data f = some d → f ∉ IsaWitness.Cycle.Proof.S3V2.SeeRetry.seeRaiserForms →
      ∀ k ∈ d.raiseKinds, k ∈ IsaWitness.Cycle.Proof.CensusSee.seeFreeKinds)
    (hNoQuery : ∀ f d, I.data f = some d → f ∉ IsaWitness.Cycle.Proof.S3V2.SeeRetry.seeRaiserForms →
      CallKind.query ∉ d.calls) :
    IsaWitness.Cycle.Proof.S3V2.SeeRetry.NonRaiserNoSee I.inventory :=
  IsaWitness.Cycle.Proof.S3V2.SeeRetryInv.nonRaiserNoSee_of_instance I hP hSeeFree hNoQuery

end

end IsaWitness.Export.S3SeeRetryInv
