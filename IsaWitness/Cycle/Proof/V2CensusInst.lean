/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.S3.V2Census
public import IsaWitness.Cycle.Proof.CensusV2

/-!
# `V2Census.Facts` from a Forms instance (D793, lane-c)

The census-side premises of the S3 V2 top hold for the inventory of any Forms instance whose
condition implies `CensusQ` and whose data meets the census data facts (`CensusFpOK`, LS64).
-/

set_option autoImplicit false
namespace IsaWitness.Cycle.Proof.V2CensusInst
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Forms.Api
open IsaWitness.Cycle.Proof.Census IsaWitness.Cycle.Proof.CensusPT IsaWitness.Cycle.Proof.CensusV2

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}

public section

/-- **The V2 census facts of a Forms instance.** -/
theorem facts (I : Instance Q V)
    (hQ : ∀ {α : Type} (u : State) (c : Call α), Q u c → CensusQ u c)
    (hV : ∀ p, V p → p.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm)
    (hk : ∀ (f : Form) (d : FormData f), I.data f = some d → ∀ k ∈ d.raiseKinds,
      k ∈ partTakenKinds)
    (hFp : ∀ (f : Form) (w : FormWitness f), Census.fullInventory I f = some w → CensusFpOK w)
    (hLs : ∀ (f : Form) (w : FormWitness f), Census.fullInventory I f = some w →
      ∀ k, k ∈ ([CallKind.load64B, .store64B, .store64BRet] : List CallKind) →
        k ∈ w.effects.calls → f ∈ ls64Forms) :
    IsaWitness.Cycle.Interface.S3.V2Census.Facts (Census.fullInventory I) where
  census := census2_of_hyp I (partTakenCensus2 I hQ hV hk hFp hLs)
  drawsSafe := drawsSafe_of_hyp I

end

end IsaWitness.Cycle.Proof.V2CensusInst
