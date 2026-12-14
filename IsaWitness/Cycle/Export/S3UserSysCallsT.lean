/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IsaWitness.Cycle.Proof.S3V2.UserSysCallsT

/-!
# [X] S3 V2 `userSysCallsT_gap` export (D983)

Exports `UserSysCallsT.userSysCallsT_gap_proved` for `Release` consumption (C8/C14).
-/

set_option autoImplicit false
namespace IsaWitness.Export.S3UserSysCallsT
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Cycle.Proof.S3V2.UserSysCallsT

public section

theorem userSysCallsT_gap (canon : InventoryWitnesses)
    [IsaWitness.ModelIface.ModelFacts.Kit.SysTableCore.Facts]
    (hEsbCall : S3V2F.hintEsbCall_runOK2)
    (hSub : UserSysCallsTSubDispatchers) :
    S3V2F.userSysCallsT_gap canon :=
  userSysCallsT_gap_proved canon hEsbCall hSub

end

end IsaWitness.Export.S3UserSysCallsT
