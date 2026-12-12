/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Key

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
@[expose] public section
universe u

/-- Geometric and readiness inputs for a named slot. Identity is independent
of rank, implementation and evidence. -/
structure Descriptor {model : String} (k : Key model) where
  mask : BitVec 32
  value : BitVec 32
  reserved : List (BitVec 32 × BitVec 32)
  seeIndex : Int
  seeFloor : Option Int
  isFP : Bool

end
end IsaWitness.Std.RegistryV2
