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

/-- The only inherited unsupported row of the pinned inventory. -/
inductive Omission where
  | fsqrt

def omitted : Key model :=
  legacyKey pinnedGroup Form.«fsqrt_float_aarch64_instrs_float_arithmetic_unary»

end Bind

end
end IsaWitness.Std.RegistryV2
