/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.L6.L3B.DcScopeTransport
public import IsaWitness.Cycle.Proof.L6.L3B.DcWalkBacked
public import IsaWitness.Cycle.Proof.L6.L3B.CacheWalkUpdate
public import IsaWitness.Cycle.Proof.L6.L3B.SysCensusRest

/-!
# [X] L6 Lane L3B (`M7 DcZvaV3`) general missing-rows Cycle exports (D1161)

Exports `DcScopeTransport` (149), `DcWalkBacked` (151), `CacheWalkUpdate` (182), and
`SysCensusRest` (336).
-/

namespace IsaWitness.Cycle.Export.L6DcZvaGeneral
open IsaWitness.Cycle.Proof.L6.L3B
set_option autoImplicit false

public section
export IsaWitness.Cycle.Proof.L6.L3B (
  dcScope_same_regs_mem cache_walk_backed cache_walk_no_gic
  cache_walk_update sysCensusRest_userSys
)
end

end IsaWitness.Cycle.Export.L6DcZvaGeneral
