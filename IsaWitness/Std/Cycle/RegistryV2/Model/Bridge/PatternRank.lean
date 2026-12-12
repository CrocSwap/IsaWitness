/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Choose
public import IsaWitness.Std.Cycle.RegistryV2.Model.Select
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Tests
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail ArmFull IsaWitness.Std.Decode.SimdRouting
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
namespace Bridge

def PatternRank (p : Pattern model) : Prop :=
  ∀ (real : Type) [SailReal real] (w : BitVec 32) (see : Int),
    w &&& p.descriptor.mask = p.descriptor.value → see < p.descriptor.seeIndex →
      (choose real w see (select w)).map Prod.fst = some p.descriptor.seeIndex

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
