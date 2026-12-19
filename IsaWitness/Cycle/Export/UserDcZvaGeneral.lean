/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Cache.DcScopeTransport
public import IsaWitness.Cycle.Proof.User.Cache.DcWalkBacked
public import IsaWitness.Cycle.Proof.User.Cache.CacheWalkUpdate
public import IsaWitness.Cycle.Proof.User.Cache.SysCensusRest

/-!
# [X] User Lane L3B (`M7 DcZvaV3`) general missing-rows Cycle exports (D1167)

Exports `DcScopeTransport` (149), `DcWalkBacked` (151), `CacheWalkUpdate` (182), and
`SysCensusRest` (336).
-/

namespace IsaWitness.Cycle.Export.UserDcZvaGeneral
open IsaWitness.Cycle.Proof.User.Cache
set_option autoImplicit false

public section
export IsaWitness.Cycle.Proof.User.Cache (
  dcScope_same_regs_mem cache_walk_backed
  cache_walk_update sysCensusRest_userSys
)
end

end IsaWitness.Cycle.Export.UserDcZvaGeneral
