/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.L6.L2.ZeroPhysicalImage
public import IsaWitness.Cycle.Proof.L6.L2.ZeroInterval
public import IsaWitness.Cycle.Proof.L6.L2.ZeroWalkKept
public import IsaWitness.Cycle.Proof.L6.L2.ZeroVisibleImage
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.ZeroEventKind

/-!
# [X] L6 Lane L2 V3ZeroData exports (D1043, M6)

Exports `ZeroImage`, `ZeroImage.start`, `ZeroImage.write`, `ZeroImage.interval`,
`WalkBytesKept.of_zero`, `CodeBytesKept.of_zero`, `zero_visible_pa_and_outside`,
and DCZero non-SVE event facts (`accKind_dcZero_not_sve`, `sveDataEvent_dcZero_*`).
-/

namespace IsaWitness.Release.Export.L6Zero
set_option autoImplicit false

public section
export IsaWitness.Cycle.Proof.L6.L2 (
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
export IsaWitness.Std.Leak (
  accKind_dcZero_not_sve
  sveDataEvent_dcZero_write
  sveDataEvent_dcZero_read
  sveDataEvent_dcZero_request
)
end

end IsaWitness.Release.Export.L6Zero
