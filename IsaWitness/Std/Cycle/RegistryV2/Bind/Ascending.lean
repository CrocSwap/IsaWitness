/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Base.Inventory

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
@[expose] public section
universe u

namespace Bind

/-- Linear certificate for the sorted prefix. -/
def ascending (lo : Int) : List Form → Bool
  | [] => true
  | f :: fs => decide (lo < f.seeIndex) && ascending f.seeIndex fs

end Bind

end
end IsaWitness.Std.RegistryV2
