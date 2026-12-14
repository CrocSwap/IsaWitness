/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.L6.L5B.ErrorOrderComb
public import IsaWitness.Cycle.Proof.L6.L5B.ProfileOrderDefs
public import IsaWitness.Cycle.Proof.L6.L5B.ErrorCallsDefs
public import IsaWitness.Cycle.Proof.L6.L5B.PreGuardSets
public import IsaWitness.Cycle.Proof.L6.L5B.BranchTail
public import IsaWitness.Cycle.Proof.L6.L5B.StoreAccessOrder
public import IsaWitness.Cycle.Proof.L6.L5B.StoreWriteBounds
public import IsaWitness.Cycle.Proof.L6.L5B.CensusFaultDefs
public import IsaWitness.Cycle.Proof.L6.L5B.StructureStoreExit

/-!
# [X] L6 Lane L5B PR2 (`M3`) Cycle exports (D1124)

Exports the L5B PR2 Cycle proof kit: `ErrorOrder` combinators, `ProfileOrder`,
`ErrorCalls`, `PreGuardSets`, `BranchTail`, `StoreAccessOrder`, `StoreWriteBounds`,
`CensusFaultDefs`, and `StructureStoreExit`.
-/

namespace IsaWitness.Cycle.Export.L6SimdStructL5BP2
open IsaWitness.Cycle.Proof.L6.L5B
set_option autoImplicit false

public section
export IsaWitness.Cycle.Proof.L6.L5B (
  errorOrder_done errorOrder_raise errorOrder_peek errorOrder_test errorOrder_choose
  errorOrder_setRegs_of_returns errorOrder_setRegs_see errorOrder_call_nonterm
  errorOrder_call_term errorOrder_rangeTransfer
  ProfileOrder profileOrder_of_errorOrder profileOrder_of_writes
  ErrorCalls ErrorCalls.nil ErrorCalls.cons ErrorCalls.append ErrorCalls.subset
  prog_preGuard_errorOrder prog_preGuard_errorQuiet
  BranchTail BranchTail.run_ok BranchTail.errorOrder BranchTail.structureExitProg
  errorOrder_storeStructureLane errorOrder_structureExitProg errorOrder_storeLaneLoop
  errorOrder_storeRegisters errorOrder_storeElements errorOrder_storeBaseAndExit
  storeStructureLane_projRegs_on_error storeStructureLane_laneAgree_nil
  structureExitProg_no_error
  censusExcludedCalls simpleErrorKinds CensusFaultForm ProfileFaultForm
  ProfileFaultForm.of_census CheckedCensus CheckedProfile
  formsStructureStores_length structureStoreExit_combine allSimdStructureExit_combine
)
end

end IsaWitness.Cycle.Export.L6SimdStructL5BP2
