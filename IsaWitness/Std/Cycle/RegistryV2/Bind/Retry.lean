/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Bind.RetryRelation
public import IsaWitness.Std.Cycle.RegistryV2.Bind.RetrySource
public import IsaWitness.Std.Cycle.RegistryV2.Bind.Search
public import IsaWitness.Std.Cycle.RegistryV2.Bind.CensusV2
public import IsaWitness.Std.Cycle.RegistryV2.Tools.Retry

open IsaWitness.Std IsaWitness.Std.Cycle
namespace IsaWitness.Std.RegistryV2.Bind
set_option autoImplicit false
public section

open IsaWitness.Std.Cycle.Proof IsaWitness.Std.RegistryV2.Inv

theorem select_initial (w : BitVec 32) :
    retryDecoder.select (.initial w) = classifyForm w := by
  simpa only [retryDecoder, Option.map_id] using! project_classify id w

theorem select_above (w : BitVec 32) (floor : Int) :
    retryDecoder.select (.above w floor) = classifyFormAbove floor w := by
  simpa only [retryDecoder, Option.map_id] using! project_above id w floor

/-- Every selected target has an enabled row agreeing with the two classifiers. -/
theorem retryWitnessed_full :
    RetryWitnessed retryDecoder retryRelation (snapshot fullInventory) := by
  intro x k y j edge hx hy p _
  obtain ⟨w, rfl, rfl⟩ := edge
  rw [select_initial] at hx
  rw [select_above] at hy
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp (retryTarget_full hx hy)
  exact ⟨q, (lookup_snapshot _ _).trans hq, hx, hy⟩

/-- The release quantifies over all pairs, while RetryWitnessed needs an
enabled source. Require exactly those sources that can start a pair. -/
theorem retryInventory_of_registry {inv : InventoryWitnesses}
    (cert : RetryWitnessed retryDecoder retryRelation (snapshot inv))
    (src : ∀ {w : BitVec 32} {k j : Form}, classifyForm w = some k →
      classifyFormAbove k.seeIndex w = some j → (inv k).isSome = true)
    (w : BitVec 32) (k j : Form) (first : classifyForm w = some k)
    (above : classifyFormAbove k.seeIndex w = some j) : (inv j).isSome = true := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (src first above)
  obtain ⟨q, hq, _⟩ := cert (.initial w) k (.above w k.seeIndex) j
    ⟨w, rfl, rfl⟩ ((select_initial w).trans first) ((select_above _ _).trans above)
    p ((lookup_snapshot _ _).trans hp)
  exact Option.isSome_iff_exists.mpr ⟨q, (lookup_snapshot _ _).symm.trans hq⟩

theorem retryInventory_full (w : BitVec 32) (k j : Form) :
    classifyForm w = some k → classifyFormAbove k.seeIndex w = some j →
      (fullInventory j).isSome = true :=
  retryInventory_of_registry retryWitnessed_full retrySource_full w k j

end
end IsaWitness.Std.RegistryV2.Bind
