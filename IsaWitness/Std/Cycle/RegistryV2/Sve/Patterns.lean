/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
public import IsaWitness.Std.Cycle.RegistryV2.Pattern

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
@[expose] public section
universe u

namespace Sve

/-- Pinned order in the SVE group of the decoder index. -/
def patterns : List (Pattern model) :=
  [⟨whileloKey, whilelo⟩,
   ⟨cntbKey, cntb⟩,
   ⟨dupKey, dup⟩,
   ⟨ptrueKey, ptrue⟩,
   ⟨ld1bBrKey, ld1bBr⟩,
   ⟨ld1bBiKey, ld1bBi⟩,
   ⟨st1bBrKey, st1bBr⟩,
   ⟨st1bBiKey, st1bBi⟩]

end Sve

end
end IsaWitness.Std.RegistryV2
