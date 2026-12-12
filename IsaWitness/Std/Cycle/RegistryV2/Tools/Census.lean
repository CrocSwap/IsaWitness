/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Census
public import IsaWitness.Std.Cycle.RegistryV2.ClassFacts
public import IsaWitness.Std.Cycle.RegistryV2.Tools.Lookup

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
public section
universe u

variable {K R : Type} {P : K → Type u} {s : Snapshot P R}
variable {A B : (k : K) → P k → Prop}

theorem Census.mono (cert : Census s A) (weaken : ∀ k x, A k x → B k x) :
    Census s B :=
  fun k x hx => weaken k x (cert k x hx)

/-- An inventory restriction must preserve the exact payload at every retained key. -/
theorem Census.restrict (cert : Census s A) {t : Snapshot P R}
    (sub : ∀ k x, lookup t k = some x → lookup s k = some x) : Census t A :=
  fun k x hx => cert k x (sub k x hx)

/-- One elimination rule for the whole inventory, independent of its cardinality. -/
theorem inventory_census2 {policy : Policy P} (cert : Census s (ClassFacts policy)) :
    Census s policy.census :=
  cert.mono fun _ _ h => h.census

theorem inventory_draws {policy : Policy P} (cert : Census s (ClassFacts policy)) :
    Census s policy.draws :=
  cert.mono fun _ _ h => h.draws

theorem inventory_encProgs {policy : Policy P} (cert : Census s (ClassFacts policy)) :
    Census s policy.encProgs :=
  cert.mono fun _ _ h => h.encProgs

variable [DecidableEq K]

/-- Replace or add a single local proof without recertifying the other keys. -/
theorem Census.register (cert : Census s A) (k : K) (x : P k) (hx : A k x) :
    Census (put s k (.enabled x)) A := by
  intro j y hy
  by_cases h : k = j
  · subst j
    rw [lookup_iff, put_here] at hy
    cases hy
    exact hx
  · rw [lookup_elsewhere h] at hy
    exact cert j y hy

/-- Exclusion removes a local obligation only. It does not imply coverage. -/
theorem Census.exclude (cert : Census s A) (k : K) (r : R) :
    Census (put s k (.excluded r)) A := by
  intro j y hy
  by_cases h : k = j
  · subst j
    rw [lookup_iff, put_here] at hy
    cases hy
  · rw [lookup_elsewhere h] at hy
    exact cert j y hy

end
end IsaWitness.Std.RegistryV2
