/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Terminal

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull
namespace Bridge

def execute : Option (Int × SailM Unit) → SailM Unit
  | none => terminal
  | some p => p.2

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
