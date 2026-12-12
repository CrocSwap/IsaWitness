/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Bind.RetryEdges
public import IsaWitness.Std.Cycle.RegistryV2.Bind.RetryNames
public import IsaWitness.Std.Cycle.RegistryV2.Bind.RetryApart
public import IsaWitness.Std.Cycle.RegistryV2.Bind.Retry
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Retry
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Cycle.Defs.Defs

open IsaWitness.Std IsaWitness.Std.Cycle
namespace IsaWitness.Std.RegistryV2.Bind
set_option autoImplicit false
public section

open IsaWitness.Std.RegistryV2.Sve

variable {R : Type} {group : Form → String}
  {ready : RetryQuery → (k : Key model) → Entry k → RetryQuery → (j : Key model) → Entry j → Prop}
  {base : Snapshot (fun k : Key model => Entry k) R}

/-- Every classified pair after installation was already a classified pair,
with both keys outside the installed set. No premise about actual SEE raises. -/
theorem retryPair_old {x y : RetryQuery} {k j : Key model}
    (edge : (keyedRetry group true ready).edge x k y j)
    (_hx : (keyedDecoder R group true).select x = some k)
    (hy : (keyedDecoder R group true).select y = some j) :
    (keyedRetry group false ready).edge x k y j ∧
    (keyedDecoder R group false).select x = some k ∧
    (keyedDecoder R group false).select y = some j ∧ k ∉ keys ∧ j ∉ keys := by
  obtain ⟨w, rfl, old | new⟩ := edge
  · obtain ⟨f, first, rfl, rfl⟩ := old
    have miss := noSveAbove first f.seeIndex
    cases h : classifyFormAbove f.seeIndex w with
    | none => simp [keyedDecoder, select_above, h, miss] at hy
    | some g =>
      have eq : legacyKey group g = j := by simpa [keyedDecoder, select_above, h] using hy
      subst j
      refine ⟨⟨w, rfl, .inl ⟨f, first, rfl, rfl⟩⟩, ?_, ?_,
        legacyKey_outside group (List.mem_of_find?_eq_some first),
        legacyKey_outside group (List.mem_of_find?_eq_some h)⟩
      · simp [keyedDecoder, select_initial, first]
      · simp [keyedDecoder, select_above, h]
  · obtain ⟨_, p, hp, ha, rfl, rfl⟩ := new
    obtain ⟨oldMiss, newMiss⟩ := noTargetAboveSve hp ha
    simp [keyedDecoder, select_above, oldMiss, newMiss] at hy

/-- Transport the old classifier certificate without changing the consumer's readiness relation. -/
theorem install_keyed_retry (p : Programs)
    (prev : RetryWitnessed (keyedDecoder R group false) (keyedRetry group false ready) base) :
    RetryWitnessed (keyedDecoder R group true) (keyedRetry group true ready) (install base p) := by
  apply install_retry p
  · intro x k y j edge hx hy
    obtain ⟨e, a, b, _⟩ := retryPair_old edge hx hy
    exact prev x k y j e a b
  · intro x k y j edge hx hy
    exact (retryPair_old edge hx hy).2.2.2

end
end IsaWitness.Std.RegistryV2.Bind
