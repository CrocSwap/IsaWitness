/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Arch.Interface.Translate.View

public section
namespace IsaWitness.Std.Cycle
open IsaWitness.Std
set_option autoImplicit false

/-- The caller supplies a physical RAM domain independently of translation. Only addresses
in that domain are required here. A missing byte cannot be supplied by the default zero
of Translate.memOf. The bound is the ceiling used by DataMemoryBacked.pageBacked. -/
structure ModelRam (s : State) (ram : Nat → Prop) : Prop where
  below : ∀ a, ram a → a < 2 ^ 56
  ordinary : ∀ a, ram a → Translate.isMMIO a = false
  present : ∀ a, ram a → a ∈ s.mem

end IsaWitness.Std.Cycle
