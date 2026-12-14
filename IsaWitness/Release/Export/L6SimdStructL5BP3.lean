/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.L6.L5B.StructureStoreSummary
public import IsaWitness.Release.L6.L5B.StoreSplitClassPort

/-!
# [X] L6 Lane L5B PR3 (`M3`) Release exports (D1124)

Exports unified `St1..St4` Release bundles and real store-vs-load and mult-vs-lane
word separation theorems.
-/

namespace IsaWitness.Release.Export.L6SimdStructL5BP3
open IsaWitness.Release.L6.L5B
set_option autoImplicit false

public section
export IsaWitness.Release.L6.L5B (
  st1Lane_release_bundle st1LanePost_release_bundle
  st2Lane_release_bundle st3Lane_release_bundle st4Lane_release_bundle
  st1Mult_release_bundle st2Mult_release_bundle
  st3Mult_release_bundle st4Mult_release_bundle
  st1Lane_ne_ld1Lane st2Lane_ne_ld2Lane st3Lane_ne_ld3Lane st4Lane_ne_ld4Lane
  st1Mult_ne_st1Lane st2Mult_ne_st2Lane st3Mult_ne_st3Lane st4Mult_ne_st4Lane
)
end

end IsaWitness.Release.Export.L6SimdStructL5BP3
