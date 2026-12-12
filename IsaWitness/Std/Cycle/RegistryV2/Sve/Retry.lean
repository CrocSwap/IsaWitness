/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Lookup
public import IsaWitness.Std.Cycle.RegistryV2.RetryWitnessed

namespace IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false
public section

variable {R X : Type} {base : Snapshot (fun k : Key model => Entry k) R}
  {d : Decoder X (Key model) R} {a : Retry (X := X) (fun k : Key model => Entry k)}

/-- Only classified edges matter. Neither lookup changes off the eight installed keys. -/
theorem install_retry (p : Programs) (prev : RetryWitnessed d a base)
    (outsidePair : ∀ x k y j, a.edge x k y j → d.select x = some k → d.select y = some j →
      k ∉ keys ∧ j ∉ keys) :
    RetryWitnessed d a (install base p) := by
  intro x k y j edge hx hy e he
  obtain ⟨hk, hj⟩ := outsidePair x k y j edge hx hy
  rw [lookup_outside p hk] at he
  rw [lookup_outside p hj]
  exact prev x k y j edge hx hy e he

end
end IsaWitness.Std.RegistryV2.Sve
