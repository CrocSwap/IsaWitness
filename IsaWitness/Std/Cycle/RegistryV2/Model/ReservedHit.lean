/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Fn.M0955

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

def reservedHit (w : BitVec 32) (see : Int) : Bool :=
  w.extractLsb' 16 16 == 0#16 && see <b 1017

end
end IsaWitness.Std.Cycle.RegistryV2.Model
