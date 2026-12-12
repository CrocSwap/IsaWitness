/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Query
public import IsaWitness.Std.Cycle.RegistryV2.Entry
public import IsaWitness.Std.Cycle.RegistryV2.Retry

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
@[expose] public section
universe u

namespace Sve

/-- The classifier obligation for any two queries at the same word,
where the second floor is set by the first selected source. -/
def reentry : Retry (X := Query) (fun k : Key model => Entry k) where
  edge x k y _ := x.word = y.word ∧
    ∃ t ∈ patterns, t.key = k ∧ y.floor = t.descriptor.seeIndex
  ready _ _ e _ _ f := e.descriptor.seeIndex < f.descriptor.seeIndex

end Sve

end
end IsaWitness.Std.RegistryV2
