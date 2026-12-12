/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Bind.ScopedRelease
public import IsaWitness.Std.Cycle.RegistryV2.Bind.LegacySelected
public import IsaWitness.Std.Cycle.RegistryV2.Sve.PatternEntry

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
public section
universe u

open IsaWitness.Std.Cycle IsaWitness.Std.RegistryV2.Sve
namespace Bind

open IsaWitness.Std.Cycle.Proof

private theorem active_hit {q : RetryQuery} {k : Key model} (hit : sveSearch q = some k) :
    ∃ t ∈ patterns, ∃ floor, t.active q.word floor ∧ t.key = k := by
  cases q with
  | initial w =>
    change firstActive w (-1) (patterns.map Pattern.clause) = some k at hit
    obtain ⟨t, ht, ha, hk⟩ := pattern_selected hit
    exact ⟨t, ht, -1, ha, hk⟩
  | above w floor =>
    change firstActive w floor (patterns.map Pattern.clause) = some k at hit
    obtain ⟨t, ht, ha, hk⟩ := pattern_selected hit
    exact ⟨t, ht, floor, ha, hk⟩

/-- The selected row itself determines the mask and absence of reserved
subcubes. Only the entry-state checks remain with the caller. -/
theorem selected_entry {q : RetryQuery} {k : Key model} {s : State} {e : Entry k}
    (hit : (keyedDecoder Empty pinnedGroup true).select q = some k)
    (row : lookup (both pinnedGroup fullInventory bundle) k = some e)
    (ready : Ready e.descriptor s) : WordEntry e q.word s := by
  cases sel : retryDecoder.select q with
  | some f =>
    have eq : legacyKey pinnedGroup f = k := by simpa [keyedDecoder, sel] using hit
    subst k
    have old := row
    unfold both at old
    rw [installed_lookup (legacyKey_injective pinnedGroup)] at old
    obtain ⟨w, _, rfl⟩ := Option.map_eq_some_iff.mp old
    exact legacy_wordEntry hit ((ready_iff model (pinnedGroup f)).mp ready) _ row
  | none =>
    have sve : sveSearch q = some k := by simpa [keyedDecoder, sel] using hit
    obtain ⟨t, ht, _, ha, rfl⟩ := active_hit sve
    obtain ⟨e', he, hd, hr⟩ :=
      pattern_entry (base := keyedInventory pinnedGroup fullInventory) bundle ht
    have eq := Option.some.inj (he.symm.trans row)
    subst e'
    refine ⟨?_, ?_, ready⟩
    · rw [hd]
      exact ha.2
    · rw [hr]
      intro c hc
      cases hc

/-- The complete classified consumer: no external mask, case, witness,
effect or classifier-agreement proof is required. -/
theorem selected_run (x : Classified) {k : Key model} {s : State}
    (source : scopedDecoder.source x (some k)) (allowed : k ≠ omitted)
    (ready : ∀ e, lookup (scopedInventory fullInventory bundle) k = some e →
      Ready e.descriptor s) :
    ∃ e, lookup (scopedInventory fullInventory bundle) k = some e ∧
      WordResult e x.query.word s ∧ Effects e.program := by
  obtain ⟨e, row, facts⟩ := scoped_release.selected source (fun _ => allowed)
  have hit := (scoped_partition.exactPath x _).mp source
  have entry := selected_entry (q := x.query) hit ((scoped_lookup k).symm.trans row) (ready e row)
  exact ⟨e, row, wordResult facts entry, facts.footprint⟩

end Bind

end
end IsaWitness.Std.RegistryV2
