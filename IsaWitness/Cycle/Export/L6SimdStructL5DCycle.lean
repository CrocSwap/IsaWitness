/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.L6.L5D.LaneTripleCycle

/-!
# [X] L6 Lane L5D PR3 (`M3` A40): `LaneTripleCycle` exports (D1135)

Exports the D393 LD3 cycle theorem (`laneTriple_cycle_universal`), tightness/refutation witnesses
(`laneTriple_refutes_entryOffsetFP`, `laneTriple_refutes_laneAgree0`,
`laneTriple_forces_structureEntry`), `ld3Count` `2^128`-fiber lower bound
(`laneTriple_ld3Count_fiber`), and concrete `0xff0 -> 0xff8 -> 0x1000` read-order inversion
(`laneTriple_readOrder_0xff0`).
-/

namespace IsaWitness.Export.L6SimdStructL5DCycle
open IsaWitness.Cycle.Proof.L6.L5D
set_option autoImplicit false

public section
export IsaWitness.Cycle.Proof.L6.L5D (
  laneTriple_cycle_universal
  laneTriple_refutes_entryOffsetFP laneTriple_refutes_laneAgree0
  laneTriple_forces_structureEntry
  laneTriple_ld3Count_fiber laneTriple_readOrder_0xff0
)
end

end IsaWitness.Export.L6SimdStructL5DCycle
