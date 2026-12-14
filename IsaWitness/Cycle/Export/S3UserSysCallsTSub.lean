/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.S3V2.UserSysCallsT
public import IsaWitness.ModelIface.Step.Interface.S3UserSysCallsTSub
public import IsaWitness.ModelIface.Step.Interface.S3SyncEnd
public import IsaWitness.ModelIface.Arch.Interface.S3El3Traps
import IsaWitness.Cycle.Proof.S3V2.UserSysCallsTSub

@[expose] public section
/-!
# Cycle Export: `UserSysCallsTSubDispatchers` (D1059)

Exports `UserSysCallsTSub.userSysCallsTSubDispatchers` for `Release` consumption (C8/C14).
-/
set_option autoImplicit false

namespace IsaWitness.Export.S3UserSysCallsTSub
open IsaWitness.Cycle.Proof.S3V2.UserSysCallsT
open IsaWitness.Cycle.Proof.S3V2.UserSysCallsTSub

/-- Closed `UserSysCallsT.UserSysCallsTSubDispatchers` (5/5 fields). -/
theorem userSysCallsTSub
    [IsaWitness.ModelIface.Step.S3UserSysCallsTSub.Facts]
    [IsaWitness.ModelIface.Step.S3SysCallsSub.Facts]
    [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
    [IsaWitness.ModelIface.Arch.S3El3Traps.Facts] :
    UserSysCallsTSubDispatchers :=
  userSysCallsTSubDispatchers

end IsaWitness.Export.S3UserSysCallsTSub
