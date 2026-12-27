/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull

@[expose] public noncomputable section
/-! # S3 UserSysCallsT: FPCR `__IMPDEF_boolean` Reductions C (D1059) -/
open ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 20000

namespace IsaWitness.ModelIface.Step.Cycle.Internal.S3UserSysCallsT

theorem fpUnd :
    __IMPDEF_boolean "IMPLEMENTED_trapping of Underflow floating-point exceptions" =
      pure false := rfl
theorem fpIx :
    __IMPDEF_boolean "IMPLEMENTED_trapping of Inexact floating-point exceptions" =
      pure false := rfl
theorem fpId :
    __IMPDEF_boolean "IMPLEMENTED_trapping of Input Denormal floating-point exceptions" =
      pure false := rfl

end IsaWitness.ModelIface.Step.Cycle.Internal.S3UserSysCallsT
