/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Embed
public import IsaWitness.Std.Cycle.RegistryV2.Census
public import IsaWitness.Std.Cycle.RegistryV2.Tools.Lookup

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
public section
universe u

universe v
variable {I J R : Type} {P : I → Type u} {Q : J → Type v}

variable [DecidableEq J] {domain : List I} {key : I → J}
    {convert : (i : I) → P i → Q (key i)} {s : Snapshot P R}

theorem find_key (inj : Function.Injective key) {i : I} (mem : i ∈ domain) :
    domain.find? (fun x => decide (key x = key i)) = some i := by
  cases h : domain.find? (fun x => decide (key x = key i)) with
  | none =>
    have bad := List.find?_eq_none.mp h i mem
    simp at bad
  | some j =>
    have test := List.find?_some h
    exact congrArg some (inj (of_decide_eq_true test))

theorem embed_at (inj : Function.Injective key) {i : I} (mem : i ∈ domain) :
    embed domain key convert s (key i) =
      match s i with
      | none => none
      | some (.excluded r) => some (.excluded r)
      | some (.enabled p) => some (.enabled (convert i p)) := by
  unfold embed
  rw [find_key inj mem]
  simp
  cases s i with
  | none => rfl
  | some row => cases row <;> rfl

theorem lookup_embed (inj : Function.Injective key) {i : I} (mem : i ∈ domain) :
    lookup (embed domain key convert s) (key i) = (lookup s i).map (convert i) := by
  unfold lookup
  rw [embed_at inj mem]
  cases s i with
  | none => rfl
  | some row => cases row <;> rfl

theorem embed_origin {j : J} {q : Q j} (hit : lookup (embed domain key convert s) j = some q) :
    ∃ i ∈ domain, key i = j := by
  rw [lookup_iff] at hit
  unfold embed at hit
  cases h : domain.find? (fun i => decide (key i = j)) with
  | none => rw [h] at hit; cases hit
  | some i =>
    have test := List.find?_some h
    exact ⟨i, List.mem_of_find?_eq_some h, of_decide_eq_true test⟩

theorem Census.embed_map {A : (i : I) → P i → Prop} {B : (j : J) → Q j → Prop}
    (old : Census s A) (inj : Function.Injective key)
    (lift : ∀ i p, A i p → B (key i) (convert i p)) :
    Census (embed domain key convert s) B := by
  intro j q hit
  obtain ⟨i, mem, rfl⟩ := embed_origin hit
  rw [lookup_embed inj mem] at hit
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hit
  exact lift i p (old i p hp)

end
end IsaWitness.Std.RegistryV2
