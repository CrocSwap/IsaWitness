/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Snapshot

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
@[expose] public section
universe u

/-- One path update. No instance of decidable equality on the payload is needed. -/
def put {K R : Type} [DecidableEq K] {P : K → Type u} (s : Snapshot P R)
    (key : K) (row : Row (P key) R) : Snapshot P R :=
  fun k => if h : key = k then some (h ▸ row) else s k

end
end IsaWitness.Std.RegistryV2
