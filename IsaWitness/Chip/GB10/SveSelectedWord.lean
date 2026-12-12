/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.RegisteredWord

public section
namespace IsaWitness.Chip.GB10
open IsaWitness.Std IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false

private theorem selected_active (q : Query) {k : Key model} (d : Descriptor k)
    (mem : (⟨k,d⟩ : Pattern model) ∈ patterns)
    (sel : (decoder Empty).select q = some k) :
    (⟨k,d⟩ : Pattern model).active q.word q.floor := by
  obtain ⟨⟨k',d'⟩, hp, ha, heq⟩ := (partition.exactPath q _).mpr sel
  have hk : k' = k := Option.some.inj heq
  subst k'
  obtain ⟨e, found, hd, _⟩ := pattern_entry (R := Empty) (base := fun _ => none) bundle hp
  obtain ⟨f, hit, hf, _⟩ := pattern_entry (R := Empty) (base := fun _ => none) bundle mem
  have same : e = f := Option.some.inj (found.symm.trans hit)
  subst f
  have eq : d' = d := hd.symm.trans hf
  subst d'
  exact ha

theorem sve_selected_word (q : Query) {k : Key model} (d : Descriptor k)
    (mem : (⟨k,d⟩ : Pattern model) ∈ patterns)
    (sel : (decoder Empty).select q = some k) {s : State} (ready : Ready d s) :
    (⟨k,d⟩ : Pattern model).active q.word q.floor ∧
      ∃ e, lookup inventory k = some e ∧ WordResult e q.word s := by
  have active := selected_active q d mem sel
  obtain ⟨_, e, hit, _, result, _⟩ := run_pattern (base := fun _ => none) (p := bundle) (R := Empty)
    (census := census) (draws := draws) (encProgs := encProgs) inventory_facts mem active ready
  exact ⟨active, e, hit, result⟩

end IsaWitness.Chip.GB10
end
