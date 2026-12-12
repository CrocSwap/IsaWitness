/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Descriptor
public import IsaWitness.Std.Base.Schema.Defs

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
@[expose] public section
universe u

/-- Preserve the source root name. Group membership must be supplied by the
decoder partition before a release can use this legacy projection. -/
def ofForm (model group : String) (f : Form) : Descriptor (model := model) ⟨group, f.name⟩ :=
  ⟨f.mask, f.value, f.reserved, f.seeIndex, f.seeFloor, f.isFP⟩

end
end IsaWitness.Std.RegistryV2
