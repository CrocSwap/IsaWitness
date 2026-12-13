/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.CensusPT

/-!
# Raise kinds of a Forms instance at any kind list (D739 stream C, lane-c; D793 V2Census)

`census_raises` (`CensusPT`) at an arbitrary kind list `K`, per form. For a heavy form
whose `raiseKinds` avoid `.see` this gives v10's `HeavyFormsSeeFree` field
`Raises seeFreeKinds` from the instance's data (`raiseKinds_ok`), not from a kernel walk.
-/

set_option autoImplicit false
namespace IsaWitness.Cycle.Proof.CensusSee
open IsaWitness.Std IsaWitness.Std.Cycle.Proof IsaWitness.Forms.Api IsaWitness.Cycle.Proof.Census

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}

public section

/-- v10 `seeFreeKinds` (`S3SeeClean`): the raise kinds without `.see`. -/
abbrev seeFreeKinds : List RaiseKind := [.undefined, .exceptionTaken, .unpredictable]

/-- **Raise kinds of one form at `K`**, from its data's `raiseKinds ⊆ K`. -/
theorem form_raises (I : Instance Q V) (K : List RaiseKind) {f : Form} {d : FormData f}
    (hd : I.data f = some d) (hk : ∀ k ∈ d.raiseKinds, k ∈ K)
    {w : FormWitness f} (hw : Census.fullInventory I f = some w) :
    ∀ c ∈ w.spec.cases,
        ∀ (real : Type) [IsaWitness.ModelIface.Model.SailReal real] (x : w.spec.Fields),
      (c.prog real x).Raises K :=
  Census.census_of_data I _ hd
    (fun hv c hc real _ x => CensusMono.raises_mono hk (hv.raiseKinds_ok c hc real x)) hw

/-- A form whose data raises no `.see` is see-free (v10 `HeavyFormsSeeFree` field shape). -/
theorem form_seeFree (I : Instance Q V) {f : Form} {d : FormData f}
    (hd : I.data f = some d) (hk : ∀ k ∈ d.raiseKinds, k ∈ seeFreeKinds)
    {w : FormWitness f} (hw : Census.fullInventory I f = some w) :
    ∀ c ∈ w.spec.cases,
        ∀ (real : Type) [IsaWitness.ModelIface.Model.SailReal real] (x : w.spec.Fields),
      (c.prog real x).Raises seeFreeKinds :=
  form_raises I seeFreeKinds hd hk hw

end

end IsaWitness.Cycle.Proof.CensusSee
