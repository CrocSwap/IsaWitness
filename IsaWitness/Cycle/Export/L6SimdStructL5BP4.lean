/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.L6.L5B.WideErrorCalls
public import IsaWitness.Cycle.Proof.L6.L5B.PairFaultOrder
public import IsaWitness.Cycle.Proof.L6.L5B.SingleFaultOrder
public import IsaWitness.Cycle.Proof.L6.L5B.ExclusiveFaultOrder
public import IsaWitness.Cycle.Proof.L6.L5B.SimdSingleFault
public import IsaWitness.Cycle.Proof.L6.L5B.OrderedFamilies

/-!
# [X] L6 Lane L5B PR4 (`M3`) general missing-rows Cycle exports (D1161)

Exports `WideErrorCalls` (248), `PairFaultOrder` (291), `SingleFaultOrder` (302),
`ExclusiveFaultOrder` (303), `SimdSingleFault` (314), and `OrderedFamilies` (315).
-/

namespace IsaWitness.Cycle.Export.L6SimdStructL5BP4
open IsaWitness.Cycle.Proof.L6.L5B
set_option autoImplicit false

public section
export IsaWitness.Cycle.Proof.L6.L5B (
  wideCallKinds wide_not_partTakenTerm wideErrorCalls
  pairLoad_errorOrder pairStore_errorOrder pairStoreOrdered_errorOrder pairTwoRead_errorOrder
  singleLoad_errorOrder singleStore_errorOrder singleBumps_errorOrder
  exclLoad_errorOrder exclStore_errorOrder excl_profileOrder_of_errorOrder
  simdSingleLoad_errorOrder simdSingleStore_errorOrder
  orderedLoad_errorOrder orderedStore_errorOrder orderedAtomic_errorOrder
  orderedFamily_profileOrder
)
end

end IsaWitness.Cycle.Export.L6SimdStructL5BP4
