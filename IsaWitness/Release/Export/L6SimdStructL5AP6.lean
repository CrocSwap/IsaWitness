/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.L6.L5A.StructureEntrySummary

/-!
# [X] L6 Lane L5A PR6 (`M3`) Release exports (D1120)

Exports unified Release bundles (`FormData.Step` + `encode_inj` + `encode_mask` + `clearTop`)
for `Ld1LanePost`, `Ld2Lane`, `Ld3Lane`, and `Ld4Lane`.
-/

namespace IsaWitness.Release.Export.L6SimdStructL5AP6
open IsaWitness.Release.L6.L5A
set_option autoImplicit false

public section
export IsaWitness.Release.L6.L5A (
  ld1LanePost_release_bundle ld2Lane_release_bundle
  ld3Lane_release_bundle ld4Lane_release_bundle
)
end

end IsaWitness.Release.Export.L6SimdStructL5AP6
