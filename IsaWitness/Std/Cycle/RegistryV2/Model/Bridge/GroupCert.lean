/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.GroupCases

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting
namespace Bridge

/-- Only return a group if the supplied fixed bits determine every test
up to and including the selected group or the final fallback. -/
def groupCert (mask value : BitVec 32) : List (Guard × Group) → Option Group
  | [] => some .dataProcFPSIMD
  | (g, k) :: tail =>
    match g.determine mask value with
    | some true => some k
    | some false => groupCert mask value tail
    | none => none

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
