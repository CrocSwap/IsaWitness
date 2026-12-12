/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
public import IsaWitness.Std.Cycle.RegistryV2.PatternTest

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
@[expose] public section
universe u

namespace Sve

/-- A word and entry floor inside the eight-pattern domain. No assertion
about an out-of-domain word or an architectural terminal is made here. -/
structure Query where
  word : BitVec 32
  floor : Int
  admitted : ∃ p ∈ patterns, p.active word floor

end Sve

end
end IsaWitness.Std.RegistryV2
