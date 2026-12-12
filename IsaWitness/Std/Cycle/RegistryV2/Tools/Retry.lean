/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.RetryWitnessed
public import IsaWitness.Std.Cycle.RegistryV2.Tools.Lookup

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
public section
universe u

variable {X K R : Type} {P : K → Type u} {s : Snapshot P R} {d : Decoder X K R}
variable {a : Retry (X := X) P}

theorem RetryWitnessed.update [DecidableEq K] (prev : RetryWitnessed d a s)
    (key : K) (row : Row (P key) R)
    (incident : ∀ x k y j, key = k ∨ key = j → a.edge x k y j →
      d.select x = some k → d.select y = some j →
      ∀ p, lookup (put s key row) k = some p →
      ∃ q, lookup (put s key row) j = some q ∧ a.ready x k p y j q) :
    RetryWitnessed d a (put s key row) := by
  intro x k y j e hx hy p hp
  by_cases hk : key = k
  · exact incident x k y j (.inl hk) e hx hy p hp
  by_cases hj : key = j
  · exact incident x k y j (.inr hj) e hx hy p hp
  rw [lookup_elsewhere hk] at hp
  rw [lookup_elsewhere hj]
  exact prev x k y j e hx hy p hp

end
end IsaWitness.Std.RegistryV2
