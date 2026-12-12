/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Lookup
public import IsaWitness.Std.Cycle.RegistryV2.Coverage

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
public section
universe u

namespace Sve

variable {R : Type} {base : Snapshot (fun k : Key model => Entry k) R}

theorem installed (p : Programs) {k : Key model} (hk : k ∈ keys) :
    ∃ e, lookup (install base p) k = some e := by
  simp only [keys, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, lookup_cntb p⟩
  · exact ⟨_, lookup_dup p⟩
  · exact ⟨_, lookup_ptrue p⟩
  · exact ⟨_, lookup_whilelo p⟩
  · exact ⟨_, lookup_ld1bBi p⟩
  · exact ⟨_, lookup_ld1bBr p⟩
  · exact ⟨_, lookup_st1bBi p⟩
  · exact ⟨_, lookup_st1bBr p⟩

/-- Only entries outside the new keys need a pre-existing witness or approval.
An unrecognized key outside this batch still fails the obligation. -/
theorem install_coverage {X : Type} {d : Decoder X (Key model) R} (p : Programs)
    (rest : ∀ x k, d.select x = some k → k ∉ keys →
      (∃ e, lookup base k = some e) ∨
      (∃ r, base k = some (.excluded r) ∧ d.approved x k r)) :
    Coverage d (install base p) := by
  intro x k hit
  by_cases hk : k ∈ keys
  · exact .inl (installed p hk)
  rw [lookup_outside p hk, outside p hk]
  exact rest x k hit hk

theorem preserve_coverage {X : Type} {d : Decoder X (Key model) R} (p : Programs)
    (old : Coverage d base) : Coverage d (install base p) :=
  install_coverage p fun x k hit _ => old x k hit

/-- If a release only adds previously disabled keys, every prior enabled
payload is preserved, including those outside the new decoder domain. -/
theorem preserve_enabled (p : Programs) (fresh : ∀ k ∈ keys, lookup base k = none)
    {k : Key model} {e : Entry k} (old : lookup base k = some e) :
    lookup (install base p) k = some e := by
  have hk : k ∉ keys := by
    intro h
    rw [fresh k h] at old
    cases old
  rw [lookup_outside p hk]
  exact old

end Sve

end
end IsaWitness.Std.RegistryV2
