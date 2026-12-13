/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.S3V2.CensusFp
public import IsaWitness.Cycle.Proof.V2CensusInst
public import IsaWitness.Cycle.Proof.CensusSee

/-!
# [X] S3 V2 census & draw-safety export (D879)

Exports `drawsSafe_s3_free_of_instance`, `census_enc_v2_of_instance`, `V2CensusInst.facts`, and
`CensusSee` for `Release` consumption (C8/C14).
-/

set_option autoImplicit false
namespace IsaWitness.Export.S3Census
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Cycle.Proof.Census IsaWitness.Cycle.Proof.CensusPT
open IsaWitness.Cycle.Proof.S3V2.CensusFp
open IsaWitness.Forms.Api

public section

theorem drawsSafe_s3_free {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    (I : Instance Q V) :
    S3PartTakenCensusV2.S3V2F.drawsSafe_s3_free (fullInventory I) :=
  drawsSafe_s3_free_of_instance I

theorem census_enc_v2
    (I : Instance @CensusEncQV2
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm))
    (hk : ∀ (f : Form) (d : FormData f), I.data f = some d →
      ∀ k ∈ d.raiseKinds, k ∈ partTakenKinds)
    (hLs : ∀ (f : Form) (w : FormWitness f), fullInventory I f = some w →
      ∀ k ∈ ([CallKind.load64B, .store64B, .store64BRet] : List CallKind),
        k ∈ w.effects.calls → f ∈ ls64Forms)
    (hCallLocs : ∀ (f : Form) (w : FormWitness f), fullInventory I f = some w →
      ∀ l ∈ callWrites w.effects.calls, l ∈ censusCallLocs)
    (hDisj : ∀ (f : Form) (w : FormWitness f), fullInventory I f = some w →
      (censusWritesFp w).Pairwise Exception.Disj)
    (hNodup : ∀ (f : Form) (w : FormWitness f), fullInventory I f = some w →
      (censusWritesFp w).Nodup)
    (hSets : ∀ (f : Form) (w : FormWitness f), fullInventory I f = some w →
      (∀ l ∈ w.effects.writes, l ∈ s3DataLocs) ∨
      ((∀ l ∈ w.effects.writes, l ∈ censusLocs) ∧
       (∀ (real : Type) [SailReal real] [SailReal.Laws real] (cs : Case w.spec.Fields),
         cs ∈ w.spec.cases → ∀ fields, ProgSetsSat ReadySet (cs.prog real fields)) ∧
       (∀ k ∈ execFrameLocs, ∀ l ∈ w.effects.writes, LocAlg.overlap k l = false) ∧
       (∀ k ∈ kmcLocs, ∀ l ∈ w.effects.writes, LocAlg.overlap k l = false) ∧
       (∀ k ∈ ArchFacts.translationControlLocs,
         ∀ l ∈ w.effects.writes, LocAlg.overlap k l = false) ∧
       (∀ l ∈ w.effects.writes, LocAlg.overlap (.field .ShouldAdvanceIT) l = false))) :
    S3PartTakenCensusV2.S3V2F.census_enc_v2 (fullInventory I) :=
  census_enc_v2_of_instance I hk hLs hCallLocs hDisj hNodup hSets

end

end IsaWitness.Export.S3Census
