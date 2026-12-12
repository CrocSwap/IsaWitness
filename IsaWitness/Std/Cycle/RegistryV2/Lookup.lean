/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Snapshot

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
@[expose] public section
universe u

/-- Forget exclusion reasons for clients asking only for enabled witnesses.
Coverage checks must use the original snapshot. -/
def lookup {K R : Type} {P : K → Type u} (s : Snapshot P R) (k : K) : Option (P k) :=
  match s k with
  | some (.enabled x) => some x
  | _ => none

end
end IsaWitness.Std.RegistryV2
