/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.L6.L5D.LaneTripleStart

/-!
# [X] L6 Lane L5D PR2 (`M3` A40): `LaneTripleStart` exports (D1135)

Exports `setVLow`, `tripleStart`, `tripleStartLo64`, `LaneAgree [0, 1]` preservation, scalar/mem
invariance, and `BitVec 128 × BitVec 128` / `BitVec 64 × BitVec 64` injectivity.
-/

namespace IsaWitness.Export.L6SimdStructL5DStart
open IsaWitness.Cycle.Proof.L6.L5D
set_option autoImplicit false

public section
export IsaWitness.Cycle.Proof.L6.L5D (
  setVLow tripleStart tripleStart_vlow0 tripleStart_vlow1 tripleStart_vlow_other
  tripleStart_laneAgree tripleStart_laneAgree_pair
  tripleStart_mem tripleStart_memOf tripleStart_pc tripleStart_el tripleStart_gpr
  tripleStart_projRegs_inj tripleStartLo64 tripleStartLo64_projRegs_inj
)
end

end IsaWitness.Export.L6SimdStructL5DStart
