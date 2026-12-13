/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.S3.CensusDefs
public import IsaWitness.Cycle.Proof.CensusPT

/-!
# The V2 part-taken census over a Forms instance (D739 stream C, lane-c; D793 V2Census)

`PartTakenInventoryCensus2 Q' (fullInventory I)` from the instance's `FormValid` fields. The three
program fields come from `CensusPT`. The two data fields (`CensusFpOK`, the LS64 call clause) are
per-witness facts about the instance's data and stay explicit premises (`hFp`, `hLs`).
-/

set_option autoImplicit false
namespace IsaWitness.Cycle.Proof.CensusV2
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Forms.Api
open IsaWitness.Cycle.Proof.Census IsaWitness.Cycle.Proof.CensusPT

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}

public section

/-- **V2 census over a Forms instance.** -/
theorem partTakenCensus2 (I : Instance Q V) {Q' : ∀ {α : Type}, State → Call α → Prop}
    (hQ : ∀ {α : Type} (u : State) (c : Call α), Q u c → Q' u c)
    (hV : ∀ p, V p → p.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm)
    (hk : ∀ (f : Form) (d : FormData f), I.data f = some d → ∀ k ∈ d.raiseKinds,
      k ∈ partTakenKinds)
    (hFp : ∀ (f : Form) (w : FormWitness f), Census.fullInventory I f = some w → CensusFpOK w)
    (hLs : ∀ (f : Form) (w : FormWitness f), Census.fullInventory I f = some w →
      ∀ k, k ∈ ([CallKind.load64B, .store64B, .store64BRet] : List CallKind) →
        k ∈ w.effects.calls → f ∈ ls64Forms) :
    PartTakenInventoryCensus2 Q' (Census.fullInventory I) :=
  fun f w hw =>
    ⟨hFp f w hw,
     fun real _ _ cs hcs x => census_viewQuietTS I hV hw cs hcs real x,
     fun real _ _ cs hcs x => census_raises I hk hw cs hcs real x,
     fun real _ _ cs hcs x => census_callArgs_at I hQ hw cs hcs real x,
     hLs f w hw⟩

/-- The same census at `CensusEncQV2`, the condition of the v10 S3 V2 top. -/
theorem partTakenCensus2_encV2 (I : Instance Q V)
    (hQ : ∀ {α : Type} (u : State) (c : Call α), Q u c → CensusEncQV2 u c)
    (hV : ∀ p, V p → p.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm)
    (hk : ∀ (f : Form) (d : FormData f), I.data f = some d → ∀ k ∈ d.raiseKinds,
      k ∈ partTakenKinds)
    (hFp : ∀ (f : Form) (w : FormWitness f), Census.fullInventory I f = some w → CensusFpOK w)
    (hLs : ∀ (f : Form) (w : FormWitness f), Census.fullInventory I f = some w →
      ∀ k, k ∈ ([CallKind.load64B, .store64B, .store64BRet] : List CallKind) →
        k ∈ w.effects.calls → f ∈ ls64Forms) :
    PartTakenInventoryCensus2 @CensusEncQV2 (Census.fullInventory I) :=
  partTakenCensus2 I hQ hV hk hFp hLs

/-- A census on `canon` restricts to any inventory that agrees with `canon` where present. -/
theorem census2_restrict {Q' : ∀ {α : Type}, State → Call α → Prop}
    {canon inv : InventoryWitnesses}
    (h : PartTakenInventoryCensus2 Q' canon)
    (hsub : ∀ (f : Form) (w : FormWitness f), inv f = some w → canon f = some w) :
    PartTakenInventoryCensus2 Q' inv :=
  fun f w hw => h f w (hsub f w hw)

/-- The census premise in the v10 top's shape: for every `S3HypG` inventory over the instance. -/
theorem census2_of_hyp (I : Instance Q V)
    {Q' : ∀ {α : Type}, State → Call α → Prop}
    (h : PartTakenInventoryCensus2 Q' (Census.fullInventory I)) :
    ∀ (inv : InventoryWitnesses) (s : State) (c : Translate.Cfg)
      (acc : IsaWitness.ModelIface.Model.AccessDescriptor),
      S3HypG (Census.fullInventory I) inv s c acc → PartTakenInventoryCensus2 Q' inv :=
  fun _ _ _ _ H => census2_restrict h H.invCanon

/-- Draw safety in the v10 top's shape (`drawsSafe` premise), for every `S3HypG` inventory. -/
theorem drawsSafe_of_hyp (I : Instance Q V) :
    ∀ (inv : InventoryWitnesses) (s : State) (c : Translate.Cfg)
      (acc : IsaWitness.ModelIface.Model.AccessDescriptor),
      S3HypG (Census.fullInventory I) inv s c acc →
      ∀ (f : Form) (w : FormWitness f), inv f = some w →
      ∀ (real : Type) [IsaWitness.ModelIface.Model.SailReal real]
        [IsaWitness.ModelIface.Model.SailReal.Laws real] (cs : Case w.spec.Fields),
        cs ∈ w.spec.cases → ∀ fields, (cs.prog real fields).DrawsSafe :=
  fun _ _ _ _ H f w hw real _ _ cs hcs x =>
    census_drawsSafe I (H.invCanon f w hw) cs hcs real x

end

end IsaWitness.Cycle.Proof.CensusV2
