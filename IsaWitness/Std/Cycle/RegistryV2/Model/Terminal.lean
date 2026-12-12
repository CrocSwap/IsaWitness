/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Fn.M0880

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

/-- End-of-decode runs first and may itself raise. -/
def terminal : SailM Unit := do
  __ArmCertEndOfDecode ()
  sailThrow (ArmFull.exception.Error_Undefined ())

end
end IsaWitness.Std.Cycle.RegistryV2.Model
