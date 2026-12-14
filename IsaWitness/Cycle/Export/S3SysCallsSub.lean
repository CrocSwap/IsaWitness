/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IsaWitness.Cycle.Proof.S3V2.SysCallsSub

/-!
# [X] S3 V2 `SysCallsSubDispatchers` export (D1029)

Exports `SysCallsSub.sysCallsSubDispatchers` for `Release` consumption (C8/C14).
-/

set_option autoImplicit false
namespace IsaWitness.Export.S3SysCallsSub
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Cycle.Proof.S3V2.SysCalls
open IsaWitness.Cycle.Proof.S3V2.SysCallsSub

public section

theorem sysCallsSub (canon : InventoryWitnesses)
    (hS4 : s4_fetchInstr_stmt)
    [IsaWitness.ModelIface.Step.S3ReachEsb.Facts]
    [IsaWitness.ModelIface.Arch.S3El3Traps.Facts]
    [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
    [IsaWitness.ModelIface.Step.S3SysCallsSub.Facts] :
    SysCallsSubDispatchers canon :=
  sysCallsSubDispatchers canon hS4

end

end IsaWitness.Export.S3SysCallsSub
