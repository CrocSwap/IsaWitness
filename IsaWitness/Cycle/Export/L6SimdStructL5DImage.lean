/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.L6.L5D.LaneTripleImage

/-!
# [X] L6 Lane L5D PR1 (`M3` A40): `LaneTripleImage` exports (D1135)

Exports the concrete GB10 `LD3 {v0.d, v1.d, v2.d}[0], [x1]` image at `PC = 0`, `X1 = 0xff0`:
mapped fetch at `PC = 0`, mapped first two reads (`0xff0`, `0xff8`), and absent third read
(`0x1000`, L3 translation fault).
-/

namespace IsaWitness.Export.L6SimdStructL5DImage
open IsaWitness.Cycle.Proof.L6.L5D
set_option autoImplicit false

public section
export IsaWitness.Cycle.Proof.L6.L5D (
  tripleWord tripleWord_clearTop tripleWord_schedule
  tripleCfg leByte64 leByte32 tripleMem fetchAccess4
  tripleMem_nonMMIO_tables tripleMem_nonMMIO_page
  tripleTranslate_fetch_pc0 tripleTranslate_fetch_pc0_residuals
  tripleTranslate_read_lane0 tripleTranslate_read_lane1
  tripleTranslate_read_lane2_absent tripleTranslate_read_lane2_fault
  tripleMem_fetchWord_pc0 tripleMem_lane0_zero tripleMem_lane1_zero
)
end

end IsaWitness.Export.L6SimdStructL5DImage
