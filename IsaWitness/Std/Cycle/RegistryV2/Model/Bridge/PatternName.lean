/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.NameAt
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
public section
universe u

open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
namespace Bridge

open IsaWitness.Std.RegistryV2.Sve

theorem pattern_name {t : Pattern model} (ht : t ∈ patterns) :
    nameAt t.descriptor.seeIndex = some t.key := by
  simp only [patterns, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
