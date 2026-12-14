/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.L6.L5B.SimpleErrorCalls
public import IsaWitness.Cycle.Proof.L6.L5B.SysErrorCalls
public import IsaWitness.Cycle.Proof.L6.L5B.ErrorCensusCore
public import IsaWitness.Cycle.Proof.L6.L5B.ProfileCensusCore
public import IsaWitness.Cycle.Proof.L6.L5B.FormErrorBridge
public import IsaWitness.Cycle.Proof.L6.L5B.StructureStoreCycle

@[expose] public noncomputable section

/-! # L6 Lane L5B (`M3`): `L5BCensusSummary` — unified L5B Cycle census & store summary -/

open Sail ArmFull
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle
open IsaWitness.Std.Cycle.Proof

namespace IsaWitness.Cycle.Proof.L6.L5B
set_option autoImplicit false

/-- Unified summary of L5B form count and disjointness from L5A structure loads. -/
theorem l5b_store_summary :
    formsStructureStores.length = 16 ∧
    (∀ f ∈ formsStructureStores, f ∉ L5A.formsStructureLoads) :=
  ⟨formsStructureStores_length, formsStructureStores_disjoint_loads⟩

/-- Any `SimpleErrorForm` with `DrawsSafe` cases is automatically a `ProfileFaultForm`. -/
theorem simpleErrorForm_to_profile {f : Form} {w : FormWitness f}
    (h : SimpleErrorForm w)
    (hsafe : ∀ cs ∈ w.spec.cases, ∀ (real : Type) [SailReal real] x, (cs.prog real x).DrawsSafe) :
    ProfileFaultForm w :=
  ProfileFaultForm.of_census (simpleErrorForm_to_census h) hsafe

end IsaWitness.Cycle.Proof.L6.L5B
