/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Bind.PairAgreement
public import IsaWitness.Std.Cycle.RegistryV2.Bind.RetryInstall
public import IsaWitness.Std.Cycle.RegistryV2.Bind.Both
public import IsaWitness.Std.Cycle.RegistryV2.Bind.KeyedLookup

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
public section
universe u

open IsaWitness.Std.Cycle IsaWitness.Std.RegistryV2.Sve
namespace Bind

open IsaWitness.Std.Cycle.Proof
variable {group : Form → String} {x y : RetryQuery} {k j : Key model}

private theorem prior_pair (inj : Function.Injective (legacyKey group))
    (edge : (keyedRetry group false (agreement group)).edge x k y j)
    (hy : (keyedDecoder Empty group false).select y = some j) :
    ∃ e t, lookup (keyedInventory group fullInventory) k = some e ∧
      lookup (keyedInventory group fullInventory) j = some t ∧ agreement group x k e y j t := by
  obtain ⟨w, rfl, old | added⟩ := edge
  · obtain ⟨f, first, rfl, rfl⟩ := old
    cases h : classifyFormAbove f.seeIndex w with
    | none => simp [keyedDecoder, select_above, h] at hy
    | some g =>
      have eq : legacyKey group g = j := by simpa [keyedDecoder, select_above, h] using hy
      subst j
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (retrySource_full first h)
      obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp (retryInventory_full w f g first h)
      rw [keyed_lookup inj, keyed_lookup inj, hp, hq]
      exact ⟨legacyEntry group f p, legacyEntry group g q, rfl, rfl,
        ⟨f, p, first, rfl, HEq.rfl⟩, ⟨g, q, h, rfl, HEq.rfl⟩⟩
  · cases added.1

/-- Stronger than RetryWitnessed: the first payload exists without assuming
that it was already found. This includes pairs that never raise SEE in a run. -/
theorem both_pair (inj : Function.Injective (legacyKey group)) (p : Programs)
    (edge : (keyedRetry group true (agreement group)).edge x k y j)
    (hx : (keyedDecoder Empty group true).select x = some k)
    (hy : (keyedDecoder Empty group true).select y = some j) :
    ∃ e t, lookup (both group fullInventory p) k = some e ∧
      lookup (both group fullInventory p) j = some t ∧ agreement group x k e y j t := by
  obtain ⟨old, _, hit, _, _⟩ := retryPair_old edge hx hy
  obtain ⟨e, t, he, ht, ok⟩ := prior_pair inj old hit
  exact ⟨e, t, preserve_keyed p he, preserve_keyed p ht, ok⟩

theorem both_retry (inj : Function.Injective (legacyKey group)) (p : Programs) :
    RetryWitnessed (keyedDecoder Empty group true) (keyedRetry group true (agreement group))
      (both group fullInventory p) := by
  intro x k y j edge hx hy e he
  obtain ⟨e', t, he', ht, ok⟩ := both_pair inj p edge hx hy
  have eq := Option.some.inj (he'.symm.trans he)
  subst e'
  exact ⟨t, ht, ok⟩

end Bind

end
end IsaWitness.Std.RegistryV2
