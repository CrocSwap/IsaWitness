/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Tools.Release

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
public section
universe u

/-- A two-entry test of the entire classifier interface. The only required
edge goes from initial entry to re-entry. Neither end can be excluded. -/
theorem twoEntry {K : Type} [DecidableEq K] {P : K → Type u}
    (d : Decoder Bool K Empty) (a : Retry (X := Bool) P) (policy : Policy P)
    {k j : K} (p : P k) (q : P j) (ne : j ≠ k)
    (cp : ClassFacts policy k p) (cq : ClassFacts policy j q)
    (initial : d.select false = some k) (again : d.select true = some j)
    (source₀ : ∀ out, d.source false out ↔ some k = out)
    (source₁ : ∀ out, d.source true out ↔ some j = out)
    (only : ∀ x i y l, a.edge x i y l → x = false ∧ y = true)
    (ready : a.ready false k p true j q) :
    Release d a (put (put (fun _ => none : Snapshot P Empty)
      k (.enabled p)) j (.enabled q)) policy := by
  let s := put (put (fun _ => none : Snapshot P Empty) k (.enabled p)) j (.enabled q)
  have l₀ : lookup s k = some p := by
    unfold s
    rw [lookup_elsewhere ne]
    exact lookup_iff.mpr (put_here _ _ _)
  have l₁ : lookup s j = some q := lookup_iff.mpr (put_here _ _ _)
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro x out
    cases x
    · rw [source₀, initial]
    · rw [source₁, again]
  · intro x h
    cases x
    · cases (source₀ _).mp h
    · cases (source₁ _).mp h
  · intro x i h
    cases x
    · rw [initial] at h
      cases h
      exact .inl ⟨_, l₀⟩
    · rw [again] at h
      cases h
      exact .inl ⟨_, l₁⟩
  · have empty : Realized d (fun _ => none : Snapshot P Empty) := by
      intro i u hu
      cases hu
    exact (empty.register k p ⟨false, (source₀ _).mpr rfl⟩).register j q
      ⟨true, (source₁ _).mpr rfl⟩
  · have empty : Census (fun _ => none : Snapshot P Empty) (ClassFacts policy) := by
      intro i u hu
      cases hu
    exact (empty.register k p cp).register j q cq
  · intro x i y l edge hx hy u hu
    rcases only x i y l edge with ⟨rfl, rfl⟩
    rw [initial] at hx
    rw [again] at hy
    cases hx
    cases hy
    change lookup s k = some u at hu
    rw [l₀] at hu
    cases hu
    exact ⟨_, l₁, ready⟩

end
end IsaWitness.Std.RegistryV2
