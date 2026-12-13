/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Api
public import IsaWitness.Forms.Family

/-!
# Cycle census from FormValid fields (D739 stream C, lane-c; D654)

Every census fact over the inventory of a Forms instance is one generic lemma:
a per-case program fact `P` that every `FormValid` gives (`AllProgs P`) holds for
every case program of every present inventory entry. No per-form work.
-/

set_option autoImplicit false
namespace IsaWitness.Cycle.Proof.Census
open IsaWitness.Std IsaWitness.Forms.Api

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}

public section

/-- The inventory of `I` (D697: stated over the instance variable). -/
def fullInventory (I : Instance Q V) : (f : Form) → Option (FormWitness f) :=
  I.inventory

/-- The generic census: a `FormValid`-derived per-case fact holds on every inventory witness. -/
theorem census_of_field (I : Instance Q V) (P : Prog → Prop)
    (hP : ∀ (f : Form) (d : FormData f), FormValid d Q V → d.AllProgs P)
    {f : Form} {w : FormWitness f} (hw : fullInventory I f = some w) :
    ∀ c ∈ w.spec.cases,
        ∀ (real : Type) [IsaWitness.ModelIface.Model.SailReal real] (x : w.spec.Fields),
      P (c.prog real x) := by
  unfold fullInventory Instance.inventory at hw
  split at hw
  · rename_i d hd
    cases hw
    exact hP f d (I.valid f d hd)
  · cases hw

/-- Census with access to the entry's data: a per-case fact derived from `FormValid` and the
form's own data holds on every inventory witness. -/
theorem census_of_valid (I : Instance Q V) (P : Prog → Prop)
    (hP : ∀ (f : Form) (d : FormData f), I.data f = some d → FormValid d Q V → d.AllProgs P)
    {f : Form} {w : FormWitness f} (hw : fullInventory I f = some w) :
    ∀ c ∈ w.spec.cases,
        ∀ (real : Type) [IsaWitness.ModelIface.Model.SailReal real] (x : w.spec.Fields),
      P (c.prog real x) := by
  unfold fullInventory Instance.inventory at hw
  split at hw
  · rename_i d hd
    cases hw
    exact hP f d hd (I.valid f d hd)
  · cases hw

/-- Census for one form whose data is known: a per-case fact derived from that form's
`FormValid` holds on its inventory witness. -/
theorem census_of_data (I : Instance Q V) (P : Prog → Prop) {f : Form} {d : FormData f}
    (hd : I.data f = some d) (hP : FormValid d Q V → d.AllProgs P)
    {w : FormWitness f} (hw : fullInventory I f = some w) :
    ∀ c ∈ w.spec.cases,
        ∀ (real : Type) [IsaWitness.ModelIface.Model.SailReal real] (x : w.spec.Fields),
      P (c.prog real x) := by
  unfold fullInventory Instance.inventory at hw
  split at hw
  · rename_i d' hd'
    rw [hd] at hd'
    cases hd'
    cases hw
    exact hP (I.valid f d hd)
  · cases hw

/-- Call-argument census (FormValid.callArgs_ok). -/
theorem census_callArgs (I : Instance Q V) {f : Form} {w : FormWitness f}
    (hw : fullInventory I f = some w) :
    ∀ c ∈ w.spec.cases,
        ∀ (real : Type) [IsaWitness.ModelIface.Model.SailReal real] (x : w.spec.Fields),
      (c.prog real x).CallArgs Q (fun _ => True) :=
  census_of_field I _ (fun _ _ h => h.callArgs_ok) hw

/-- Draw-safety census (FormValid.drawsSafe_ok). -/
theorem census_drawsSafe (I : Instance Q V) {f : Form} {w : FormWitness f}
    (hw : fullInventory I f = some w) :
    ∀ c ∈ w.spec.cases,
        ∀ (real : Type) [IsaWitness.ModelIface.Model.SailReal real] (x : w.spec.Fields),
      (c.prog real x).DrawsSafe :=
  census_of_field I _ (fun _ _ h => h.drawsSafe_ok) hw

/-- Frames census (FormValid.framesOk). -/
theorem census_framesOk (I : Instance Q V) {f : Form} {w : FormWitness f}
    (hw : fullInventory I f = some w) :
    ∀ c ∈ w.spec.cases,
        ∀ (real : Type) [IsaWitness.ModelIface.Model.SailReal real] (x : w.spec.Fields),
      (c.prog real x).FramesOK :=
  census_of_field I _ (fun _ _ h => h.framesOk) hw

/-- View census (FormValid.viewQuiet_ok). -/
theorem census_viewQuiet (I : Instance Q V) {f : Form} {w : FormWitness f}
    (hw : fullInventory I f = some w) :
    ∀ c ∈ w.spec.cases,
        ∀ (real : Type) [IsaWitness.ModelIface.Model.SailReal real] (x : w.spec.Fields),
            V (c.prog real x) :=
  census_of_field I _ (fun _ _ h => h.viewQuiet_ok) hw

end

end IsaWitness.Cycle.Proof.Census
