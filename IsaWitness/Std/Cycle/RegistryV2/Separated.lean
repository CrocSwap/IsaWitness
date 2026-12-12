/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Pattern

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
@[expose] public section
universe u

/-- Sufficient Boolean certificate for equality of simultaneously active
patterns. A shared bit must disagree for distinct rows. -/
def separated {model : String} (rows : List (Pattern model)) : Bool :=
  rows.all fun a => rows.all fun b =>
    decide (a.key = b.key) ||
    decide (a.descriptor.value &&& b.descriptor.mask ≠ b.descriptor.value &&& a.descriptor.mask)

end
end IsaWitness.Std.RegistryV2
