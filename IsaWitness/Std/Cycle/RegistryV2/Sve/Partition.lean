/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Decoder
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Coverage
public import IsaWitness.Std.Cycle.RegistryV2.Partition
public import IsaWitness.Std.Cycle.RegistryV2.Tools.Pattern

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
public section
universe u

namespace Sve

variable {R : Type} {base : Snapshot (fun k : Key model => Entry k) R}

theorem masks_separated : separated patterns = true := by decide +kernel

theorem pattern_key {p : Pattern model} (hp : p ∈ patterns) : p.key ∈ keys := by
  simp only [patterns, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem partition : DecoderPartitionSound (decoder R) := by
  constructor
  · intro q out
    constructor
    · rintro ⟨p, hp, ha, rfl⟩
      exact pattern_first masks_separated hp ha
    · intro h
      obtain ⟨p, hp, ha⟩ := q.admitted
      have found : (decoder R).select q = some p.key := pattern_first masks_separated hp ha
      exact ⟨p, hp, ha, found.symm.trans h⟩
  · rintro q ⟨_, _, _, bad⟩
    cases bad

theorem selected_in {q : Query} {k : Key model}
    (hit : (decoder R).select q = some k) : k ∈ keys := by
  obtain ⟨p, hp, _, hk⟩ := (partition.exactPath q _).mpr hit
  exact Option.some.inj hk ▸ pattern_key hp

theorem coverage (p : Programs) : Coverage (decoder R) (install base p) :=
  fun _ _ hit => .inl (installed p (selected_in hit))

theorem match_witness (p : Programs) (q : Query) :
    ∃ k, (decoder R).select q = some k ∧ ∃ e, lookup (install base p) k = some e := by
  obtain ⟨pat, hp, ha⟩ := q.admitted
  exact ⟨pat.key, pattern_first masks_separated hp ha, installed p (pattern_key hp)⟩

end Sve

end
end IsaWitness.Std.RegistryV2
