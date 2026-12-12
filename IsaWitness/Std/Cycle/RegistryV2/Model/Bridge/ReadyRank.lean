/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.LegacyAligned
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.SveAligned
public import IsaWitness.Std.Cycle.RegistryV2.Bind.SelectedRun

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
public section
universe u

open Sail ArmFull IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.RegistryV2.Bind
namespace Bridge

private theorem pattern_hit {q : RetryQuery} {k : Key model} (hit : sveSearch q = some k) :
    ∃ t ∈ patterns, t.key = k := by
  cases q with
  | initial w =>
    change firstActive w (-1) (patterns.map Pattern.clause) = some k at hit
    obtain ⟨t, ht, _, eq⟩ := pattern_selected hit
    exact ⟨t, ht, eq⟩
  | above w floor =>
    change firstActive w floor (patterns.map Pattern.clause) = some k at hit
    obtain ⟨t, ht, _, eq⟩ := pattern_selected hit
    exact ⟨t, ht, eq⟩

/-- The actual state supplies both SEE bounds, even when the classifier
query used a different floor. -/
theorem ready_rank {q : RetryQuery} {k : Key model} {s : State} {e : Entry k}
    (hit : (keyedDecoder Empty pinnedGroup true).select q = some k)
    (row : lookup (both pinnedGroup fullInventory bundle) k = some e)
    (ready : Ready e.descriptor s) (real : Type) [SailReal real] :
    (choose real q.word (Register.SEE.get s.regs) (select q.word)).map Prod.fst =
      some e.descriptor.seeIndex := by
  have entry := selected_entry hit row ready
  cases sel : retryDecoder.select q with
  | some f =>
    have eq : legacyKey pinnedGroup f = k := by simpa [keyedDecoder, sel] using hit
    subst k
    unfold both at row
    rw [installed_lookup (legacyKey_injective pinnedGroup)] at row
    obtain ⟨w, _, rfl⟩ := Option.map_eq_some_iff.mp row
    apply legacy_aligned f real q.word _ _ ready.seeGe ready.seeLt
    apply Bool.and_eq_true_iff.mpr
    refine ⟨beq_iff_eq.mpr entry.matchesMask, List.all_eq_true.mpr ?_⟩
    intro c hc
    exact bne_iff_ne.mpr (entry.unreserved c hc)
  | none =>
    have sve : sveSearch q = some k := by simpa [keyedDecoder, sel] using hit
    obtain ⟨t, ht, rfl⟩ := pattern_hit sve
    obtain ⟨e', he, hd, _⟩ := pattern_entry (base := keyedInventory pinnedGroup fullInventory) bundle ht
    have eq := Option.some.inj (he.symm.trans row)
    subst e'
    have pin := entry.matchesMask
    have lt := ready.seeLt
    rw [hd] at pin lt ⊢
    exact pattern_rank ht real q.word _ pin lt

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
