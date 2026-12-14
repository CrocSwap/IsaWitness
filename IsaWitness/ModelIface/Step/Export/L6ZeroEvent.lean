/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.ZeroEventKind

/-!
# [X] L6 Lane L2 Step DCZero event exports (D1043, M6)

Re-exports DCZero non-SVE event facts (`accKind_dcZero_not_sve`, `sveDataEvent_dcZero_*`)
within the `IsaWitness.ModelIface.Step` namespace.
-/

namespace IsaWitness.ModelIface.Step.Export.L6ZeroEvent
set_option autoImplicit false

public section
export IsaWitness.Std.Leak (
  accKind_dcZero_not_sve
  sveDataEvent_dcZero_write
  sveDataEvent_dcZero_read
  sveDataEvent_dcZero_request
)
end

end IsaWitness.ModelIface.Step.Export.L6ZeroEvent
