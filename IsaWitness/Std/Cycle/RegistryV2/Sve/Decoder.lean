/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Query
public import IsaWitness.Std.Cycle.RegistryV2.Decoder
public import IsaWitness.Std.Cycle.RegistryV2.First

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
@[expose] public section
universe u

namespace Sve

/-- Source is the mask relation for this batch, independently of list search.
Full-model equality comes from the selected program's Step on ready states. -/
def decoder (R : Type) : Decoder Query (Key model) R where
  select q := firstActive q.word q.floor (patterns.map Pattern.clause)
  source q out := ∃ p ∈ patterns, p.active q.word q.floor ∧ some p.key = out
  approved _ _ _ := False
  terminal _ := False

end Sve

end
end IsaWitness.Std.RegistryV2
