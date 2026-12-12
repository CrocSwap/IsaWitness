/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Bind.PinnedGroup
public import IsaWitness.Std.Cycle.RegistryV2.Bind.RetryKeys

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
@[expose] public section
universe u

open IsaWitness.Std.Cycle IsaWitness.Std.RegistryV2.Sve
namespace Bind

/-- A source hit independently of inventory membership. Includes FSQRT.
Queries with no classifier result have no terminal interpretation here. -/
structure Classified where
  query : RetryQuery
  hit : ∃ k, (keyedDecoder Empty pinnedGroup true).source query (some k)

end Bind

end
end IsaWitness.Std.RegistryV2
