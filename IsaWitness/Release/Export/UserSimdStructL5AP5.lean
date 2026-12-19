/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Instruction.Lanes.LaneSplitClassPort

/-!
# [X] User Lane L5A PR5 (`M3`) Release exports (D1120)

Exports concrete D393 GB10 LD2/LD3/LD4 split instruction witnesses (`ld2SplitWord`, `ld3SplitWord`,
`ld4SplitWord`), `classifyForm` proofs, `clearTop`, schedules, and `LaneAgree` entry bounds.
-/

namespace IsaWitness.Release.Export.UserSimdStructL5AP5
open IsaWitness.Release.Instruction.Lanes
set_option autoImplicit false

public section
export IsaWitness.Release.Instruction.Lanes (
  ld2SplitFields ld2SplitWord ld2SplitWord_classify ld2SplitWord_clearTop
  ld2SplitWord_schedule ld2SplitWord_entry_bound
  ld3SplitFields ld3SplitWord ld3SplitWord_classify ld3SplitWord_clearTop
  ld3SplitWord_schedule ld3SplitWord_entry_bound
  ld4SplitFields ld4SplitWord ld4SplitWord_classify ld4SplitWord_clearTop
  ld4SplitWord_schedule ld4SplitWord_entry_bound
)
end

end IsaWitness.Release.Export.UserSimdStructL5AP5
