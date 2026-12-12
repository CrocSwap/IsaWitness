/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Site
public import ArmFull.SpecializationV1

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull

def compileSites {α : Type} (miss : SailM α) : List (Site α) → SailM α
  | [] => miss
  | c :: cs => do
    let hit ← (if c.pattern then (do let n ← ArmFull.readReg Register.SEE; pure (n <b c.rank)) else pure false)
    if hit then
      ArmFull.writeReg Register.SEE c.rank
      c.body
    else compileSites miss cs

end
end IsaWitness.Std.Cycle.RegistryV2.Model
