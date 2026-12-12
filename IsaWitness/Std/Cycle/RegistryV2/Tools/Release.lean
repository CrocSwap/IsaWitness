/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Release
public import IsaWitness.Std.Cycle.RegistryV2.Tools.Coverage
public import IsaWitness.Std.Cycle.RegistryV2.Tools.Census
public import IsaWitness.Std.Cycle.RegistryV2.Tools.Retry

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
public section
universe u

variable {X K R : Type} {P : K → Type u} {s : Snapshot P R} {d : Decoder X K R}
variable {a : Retry (X := X) P} {policy : Policy P}

theorem Release.selected (card : Release d a s policy) {x : X} {k : K}
    (src : d.source x (some k)) (scope : ∀ r, ¬ d.approved x k r) :
    ∃ p, lookup s k = some p ∧ ClassFacts policy k p :=
  witnessed card.partition card.coverage card.facts src scope

/-- An admitted source and a required retry yield *both* exact local certificates.
No independent scope assumption at the target can replace a witnessed retry. -/
theorem Release.pair (card : Release d a s policy) {x y : X} {k j : K}
    (src : d.source x (some k)) (scope : ∀ r, ¬ d.approved x k r)
    (edge : a.edge x k y j) (dst : d.source y (some j)) :
    ∃ p q, lookup s k = some p ∧ lookup s j = some q ∧
      ClassFacts policy k p ∧ ClassFacts policy j q ∧ a.ready x k p y j q := by
  obtain ⟨p, hp, cp⟩ := card.selected src scope
  obtain ⟨q, hq, h⟩ := card.retry x k y j edge
    ((card.partition.exactPath x _).mp src) ((card.partition.exactPath y _).mp dst) p hp
  exact ⟨p, q, hp, hq, cp, card.facts j q hq, h⟩

theorem Realized.register [DecidableEq K] (old : Realized d s) (k : K) (p : P k)
    (src : ∃ x, d.source x (some k)) : Realized d (put s k (.enabled p)) := by
  intro j q hq
  by_cases h : k = j
  · exact h ▸ src
  rw [lookup_elsewhere h] at hq
  exact old j q hq

/-- Keep the same decoder and policy. Recheck exactly the incident edge obligations. -/
theorem Release.register [DecidableEq K] (old : Release d a s policy)
    (k : K) (p : P k) (localFacts : ClassFacts policy k p)
    (src : ∃ x, d.source x (some k))
    (incident : ∀ x i y j, k = i ∨ k = j → a.edge x i y j →
      d.select x = some i → d.select y = some j →
      ∀ u, lookup (put s k (.enabled p)) i = some u →
      ∃ v, lookup (put s k (.enabled p)) j = some v ∧ a.ready x i u y j v) :
    Release d a (put s k (.enabled p)) policy :=
  ⟨old.partition, old.coverage.register k p, old.realized.register k p src,
   old.facts.register k p localFacts, old.retry.update k _ incident⟩

end
end IsaWitness.Std.RegistryV2
