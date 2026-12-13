/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.S3.Calls
public import IsaWitness.Cycle.Proof.Census
public import IsaWitness.Cycle.Proof.CensusMono

/-!
# The program fields of the part-taken census from FormValid (D739 stream C, lane-c; D654)

v10 `PartTakenCensusOK2 Q w` has three per-case program fields:
`ViewQuietTS entryReadLocs PartTakenTerm`,
`Raises [undefined, see, exceptionTaken, unpredictable]` and `CallArgs Q`.
Each is a generic consequence of a `FormValid` field of a Forms instance
(`viewQuiet_ok`, `raiseKinds_ok`, `callArgs_ok`), given that the instance's `V`, raise kinds
and `Q` are at least as strong.
-/

set_option autoImplicit false
namespace IsaWitness.Cycle.Proof.CensusPT
open IsaWitness.Std IsaWitness.Std.Cycle.Proof IsaWitness.Forms.Api IsaWitness.Cycle.Proof.Census

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}

public section

/-- The raise kinds the part-taken census allows. -/
abbrev partTakenKinds : List RaiseKind := [.undefined, .see, .exceptionTaken, .unpredictable]

/-- View field. -/
theorem census_viewQuietTS (I : Instance Q V)
    (hV : ∀ p, V p → p.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm)
    {f : Form} {w : FormWitness f} (hw : Census.fullInventory I f = some w) :
    ∀ c ∈ w.spec.cases,
        ∀ (real : Type) [IsaWitness.ModelIface.Model.SailReal real] (x : w.spec.Fields),
      (c.prog real x).ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm :=
  census_of_field I _ (fun _ _ h c hc real _ x => hV _ (h.viewQuiet_ok c hc real x)) hw

/-- Raise-kind field. -/
theorem census_raises (I : Instance Q V)
    (hk : ∀ (f : Form) (d : FormData f), I.data f = some d → ∀ k ∈ d.raiseKinds,
      k ∈ partTakenKinds)
    {f : Form} {w : FormWitness f} (hw : Census.fullInventory I f = some w) :
    ∀ c ∈ w.spec.cases,
        ∀ (real : Type) [IsaWitness.ModelIface.Model.SailReal real] (x : w.spec.Fields),
      (c.prog real x).Raises partTakenKinds :=
  Census.census_of_valid I _ (fun f d hd h c hc real _ x =>
    CensusMono.raises_mono (hk f d hd) (h.raiseKinds_ok c hc real x)) hw

/-- Call-argument field, at any condition `Q'` that `Q` implies. -/
theorem census_callArgs_at (I : Instance Q V) {Q' : ∀ {α : Type}, State → Call α → Prop}
    (hQ : ∀ {α : Type} (u : State) (c : Call α), Q u c → Q' u c)
    {f : Form} {w : FormWitness f} (hw : Census.fullInventory I f = some w) :
    ∀ c ∈ w.spec.cases,
        ∀ (real : Type) [IsaWitness.ModelIface.Model.SailReal real] (x : w.spec.Fields),
      (c.prog real x).CallArgs Q' (fun _ => True) :=
  census_of_field I _ (fun _ _ h c hc real _ x =>
    CensusMono.callArgs_mono hQ _ _ (h.callArgs_ok c hc real x)) hw

end

end IsaWitness.Cycle.Proof.CensusPT
