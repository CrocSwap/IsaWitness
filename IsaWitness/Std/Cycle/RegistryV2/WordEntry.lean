/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Entry
public import IsaWitness.Std.Cycle.RegistryV2.Ready

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
@[expose] public section
universe u

open Sail ArmFull

/-- Conditions a caller must establish at the actual word and state. -/
structure WordEntry {model : String} {k : Key model} (e : Entry k)
    (w : BitVec 32) (s : State) : Prop where
  matchesMask : w &&& e.descriptor.mask = e.descriptor.value
  unreserved : ∀ c ∈ e.descriptor.reserved, w &&& c.1 ≠ c.2
  ready : Ready e.descriptor s

end
end IsaWitness.Std.RegistryV2
