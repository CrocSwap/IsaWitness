/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull

@[expose] public noncomputable section
/-! # S3 UserSysCallsT: FPCR `__IMPDEF_boolean` Reductions B (D1059) -/
open ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 20000

namespace IsaWitness.ModelIface.Step.Cycle.Internal.S3UserSysCallsT

theorem fpDz :
    __IMPDEF_boolean "IMPLEMENTED_trapping of Divide by Zero floating-point exceptions" =
      pure false := rfl
theorem fpOvf :
    __IMPDEF_boolean "IMPLEMENTED_trapping of Overflow floating-point exceptions" =
      pure false := rfl

end IsaWitness.ModelIface.Step.Cycle.Internal.S3UserSysCallsT
