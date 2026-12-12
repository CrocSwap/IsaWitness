/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.PatternEntry
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Partition
public import IsaWitness.Std.Cycle.RegistryV2.Tools.Word

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
public section
universe u

namespace Sve

variable {R : Type} {base : Snapshot (fun k : Key model => Entry k) R}

variable {census draws encProgs : (k : Key model) → Entry k → Prop}

/-- Any admitted SVE word, every entry floor and every state ready for its
selected descriptor. The exact case result includes non-normal exits. -/
theorem run_pattern {p : Programs}
    (cert : Census (install base p) (ClassFacts (localPolicy census draws encProgs)))
    {t : Pattern model} (ht : t ∈ patterns) {word : BitVec 32} {floor : Int}
    (active : t.active word floor) {s : State} (ready : Ready t.descriptor s) :
    firstActive word floor (patterns.map Pattern.clause) = some t.key ∧
    ∃ e : Entry t.key, lookup (install base p) t.key = some e ∧
      e.descriptor = t.descriptor ∧ WordResult e word s ∧ Effects e.program ∧
      census t.key e ∧ draws t.key e ∧ encProgs t.key e := by
  obtain ⟨e, hit, hd, hr⟩ := pattern_entry (base := base) p ht
  have entry : WordEntry e word s := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hd]
      exact active.2
    · rw [hr]
      intro c hc
      cases hc
    · rw [hd]
      exact ready
  exact ⟨pattern_first masks_separated ht active, e, hit, hd, registeredWord cert hit entry⟩

/-- The selected key comes from the independent decoder, not a caller-supplied
choice of witness. This form can be applied directly to a classified query. -/
theorem run_query {p : Programs}
    (cert : Census (install base p) (ClassFacts (localPolicy census draws encProgs)))
    (q : Query) {s : State}
    (ready : ∀ t ∈ patterns, t.active q.word q.floor → Ready t.descriptor s) :
    ∃ k, (decoder R).select q = some k ∧
      ∃ e, lookup (install base p) k = some e ∧ WordResult e q.word s ∧ Effects e.program ∧
        census k e ∧ draws k e ∧ encProgs k e := by
  obtain ⟨t, ht, active⟩ := q.admitted
  obtain ⟨sel, e, hit, _, result⟩ := run_pattern cert ht active (ready t ht active)
  exact ⟨t.key, sel, e, hit, result⟩

end Sve

end
end IsaWitness.Std.RegistryV2
