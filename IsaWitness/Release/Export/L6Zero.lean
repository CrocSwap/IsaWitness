/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.L6Zero
public import IsaWitness.ModelIface.Step.Export.L6ZeroEvent

/-!
# [X] L6 Lane L2 Release V3ZeroData exports (D1043, M6)

Combines `IsaWitness.Cycle.Export.L6Zero` and `IsaWitness.ModelIface.Step.Export.L6ZeroEvent`.
-/

namespace IsaWitness.Release.Export.L6Zero
set_option autoImplicit false

public section
export IsaWitness.Cycle.Export.L6Zero (
  ZeroImage
  ZeroImage.start
  ZeroImage.write
  ZeroImage.interval
  WalkBytesKept
  CodeBytesKept
  WalkBytesKept.of_zero
  CodeBytesKept.of_zero
  zeroReadAcc
  zero_visible_pa_and_outside
)
export IsaWitness.ModelIface.Step.Export.L6ZeroEvent (
  accKind_dcZero_not_sve
  sveDataEvent_dcZero_write
  sveDataEvent_dcZero_read
  sveDataEvent_dcZero_request
)
end

end IsaWitness.Release.Export.L6Zero
