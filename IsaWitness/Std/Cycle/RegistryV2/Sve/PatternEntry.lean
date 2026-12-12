/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Lookup

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
public section
universe u

namespace Sve

variable {R : Type} {base : Snapshot (fun k : Key model => Entry k) R}

theorem pattern_entry (p : Programs) {t : Pattern model} (ht : t ∈ patterns) :
    ∃ e : Entry t.key, lookup (install base p) t.key = some e ∧
      e.descriptor = t.descriptor ∧ e.descriptor.reserved = [] := by
  simp only [patterns, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, lookup_whilelo p, rfl, rfl⟩
  · exact ⟨_, lookup_cntb p, rfl, rfl⟩
  · exact ⟨_, lookup_dup p, rfl, rfl⟩
  · exact ⟨_, lookup_ptrue p, rfl, rfl⟩
  · exact ⟨_, lookup_ld1bBr p, rfl, rfl⟩
  · exact ⟨_, lookup_ld1bBi p, rfl, rfl⟩
  · exact ⟨_, lookup_st1bBr p, rfl, rfl⟩
  · exact ⟨_, lookup_st1bBi p, rfl, rfl⟩

end Sve

end
end IsaWitness.Std.RegistryV2
