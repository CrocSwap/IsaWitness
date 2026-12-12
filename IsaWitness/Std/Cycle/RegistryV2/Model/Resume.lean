/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Site
public import ArmFull.SpecializationV1

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull

def resumeSite {α : Type} (miss : SailM α) : Option (Site α) → SailM α
  | none => miss
  | some c => do
    ArmFull.writeReg Register.SEE c.rank
    c.body

end
end IsaWitness.Std.Cycle.RegistryV2.Model
