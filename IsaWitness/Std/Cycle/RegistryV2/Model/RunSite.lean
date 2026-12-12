/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Resume
public import IsaWitness.Std.Cycle.RegistryV2.Model.First

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull

def runSite {α : Type} (miss : SailM α) (sites : List (Site α)) : SailM α :=
  fun s => resumeSite miss (firstSite (Register.SEE.get s.regs) sites) s

end
end IsaWitness.Std.Cycle.RegistryV2.Model
