/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.L6Boundary
public import IsaWitness.Cycle.Interface.L6Premises
public import IsaWitness.Cycle.Interface.L6Entry
public import IsaWitness.Cycle.Interface.L6Routes
public import IsaWitness.Cycle.Interface.L6MemFetch
public import IsaWitness.Cycle.Interface.L6DataTrace
public import IsaWitness.Cycle.Interface.L6SimdStruct

/-!
# [X] L6 Phase 0 thin interface umbrella (D1040)

Exports the Phase 0 L6 `[F]` interfaces so all 8 thin interface modules are in the
shipped C14 reachability cone before L1–L5 proofs begin.
-/

namespace IsaWitness.Release.Export.L6Interfaces
set_option autoImplicit false

public theorem phase0_interfaces_present : True := trivial

end IsaWitness.Release.Export.L6Interfaces
