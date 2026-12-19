/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.ExceptionPmuAgreementDefs
public import IsaWitness.ModelIface.Step.FlagQueryAgreementDefs

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std.UserView
namespace IsaWitness.ModelIface.Step.TwoRun
set_option autoImplicit false

/-- Register read footprint for `TakePendingInterrupts` returning `false` at EL0 AArch64. -/
def pollLocs : List Loc :=
  .bBitVec_64 .HCRX_EL2 :: ExceptionSErrorAgreement.enableReads

/-- Register read footprint for `PMUEvent PMU_EVENT_INST_SPEC` and `SPEPreExecution ()`
under `Debug.Off`. -/
def midLocs : List Loc :=
  ExceptionPmuAgreement.enableReads ++ FlagQuery.branchReads

end IsaWitness.ModelIface.Step.TwoRun
