/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Faults.CensusConditions
public import IsaWitness.Cycle.Proof.User.Faults.SimpleCallKinds
public import IsaWitness.Cycle.Proof.User.Faults.ProfileOrderDefs

@[expose] public noncomputable section

/-! # User Lane L5B (`M3`): `CensusFaultDefs` — `CensusFaultForm` & `CheckedCensus` algebra -/

open Sail ArmFull
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof

namespace IsaWitness.Cycle.Proof.User.Faults
set_option autoImplicit false

/-- Every `CensusFaultForm` with `DrawsSafe` cases is a `ProfileFaultForm`. -/
theorem ProfileFaultForm.of_census {f : Form} {w : FormWitness f}
    (hc : CensusFaultForm w)
    (hsafe : ∀ cs ∈ w.spec.cases, ∀ (real : Type) [SailReal real] x, (cs.prog real x).DrawsSafe) :
    ProfileFaultForm w :=
  ⟨hc.1, hc.2.1, fun cs hcs real _ x => profileOrder_of_errorOrder (hc.2.2 cs hcs real x)
    (hsafe cs hcs real x)⟩

theorem CheckedCensus.nil {inv : InventoryWitnesses} : CheckedCensus inv [] := by
  intro _ h; cases h

theorem CheckedCensus.cons {inv : InventoryWitnesses} {f : Form} {fs : List Form}
    (h1 : ∀ w : FormWitness f, inv f = some w → CensusFaultForm w)
    (h2 : CheckedCensus inv fs) : CheckedCensus inv (f :: fs) := by
  intro g hg w hw
  rcases List.mem_cons.1 hg with rfl | hrest
  · exact h1 w hw
  · exact h2 g hrest w hw

theorem CheckedCensus.append {inv : InventoryWitnesses} {fs1 fs2 : List Form}
    (h1 : CheckedCensus inv fs1) (h2 : CheckedCensus inv fs2) :
    CheckedCensus inv (fs1 ++ fs2) := by
  intro g hg w hw
  rcases List.mem_append.1 hg with h | h
  · exact h1 g h w hw
  · exact h2 g h w hw

theorem CheckedProfile.nil {inv : InventoryWitnesses} : CheckedProfile inv [] := by
  intro _ h; cases h

theorem CheckedProfile.cons {inv : InventoryWitnesses} {f : Form} {fs : List Form}
    (h1 : ∀ w : FormWitness f, inv f = some w → ProfileFaultForm w)
    (h2 : CheckedProfile inv fs) : CheckedProfile inv (f :: fs) := by
  intro g hg w hw
  rcases List.mem_cons.1 hg with rfl | hrest
  · exact h1 w hw
  · exact h2 g hrest w hw

theorem CheckedProfile.append {inv : InventoryWitnesses} {fs1 fs2 : List Form}
    (h1 : CheckedProfile inv fs1) (h2 : CheckedProfile inv fs2) :
    CheckedProfile inv (fs1 ++ fs2) := by
  intro g hg w hw
  rcases List.mem_append.1 hg with h | h
  · exact h1 g h w hw
  · exact h2 g h w hw

end IsaWitness.Cycle.Proof.User.Faults
