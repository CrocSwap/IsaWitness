/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.L6.L5B.L5BCensusSummary

/-!
# [X] L6 Lane L5B PR3 (`M3`) Cycle exports (D1124)

Exports the L5B PR3 Cycle proof kit: `Bti/Align/Access/Simple/Mem/Sys` ErrorCalls,
`ErrorCensusCore`, `ProfileCensusCore`, `FormErrorBridge`, `StoreLaneRun`,
`StructureStoreCycle`, and `L5BCensusSummary`.
-/

namespace IsaWitness.Cycle.Export.L6SimdStructL5BP3
open IsaWitness.Cycle.Proof.L6.L5B
set_option autoImplicit false

public section
export IsaWitness.Cycle.Proof.L6.L5B (
  btiErrorCalls alignCallKinds alignErrorCalls accessCallKinds accessErrorCalls
  SimpleErrorForm simpleErrorCalls simpleErrorForm_to_census
  readCallKinds writeCallKinds atomicCallKinds memCallKinds memErrorCalls
  auxCensusCallKinds censusCallKinds censusErrorCalls auxCensusCallKinds_not_excluded
  errorCensus_case profileCensus_case
  execInvP_projRegs_symm execInvP_trans_proj runOK2_exceptionTaken_E runOK2_nonTaken_Iw
  StoreLaneRun StoreLaneRun.of_branchTail StoreLaneRun.structureExitProg
  StoreLaneRun.storeLane StoreLaneRun.laneAgree_nil StoreLaneRun.rangeTransfer
  structureStore_allRegs_preserved cycle_store_exact_ec24 structureStore_scalar_preserved
  l5b_store_summary simpleErrorForm_to_profile
)
end

end IsaWitness.Cycle.Export.L6SimdStructL5BP3
