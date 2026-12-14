/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IsaWitness.Cycle.Proof.S3V2.SysCalls

/-!
# [X] S3 V2 `sysCalls_gap` export (D983)

Exports `SysCalls.sysCalls_gap_proved` for `Release` consumption (C8/C14).
-/

set_option autoImplicit false
namespace IsaWitness.Export.S3SysCalls
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Cycle.Proof.S3V2.SysCalls

public section

theorem sysCalls_gap (canon : InventoryWitnesses)
    [IsaWitness.ModelIface.ModelFacts.Kit.SysTableCore.Facts]
    (hSub : SysCallsSubDispatchers canon) :
    S3V2F.sysCalls_gap canon :=
  sysCalls_gap_proved canon hSub

end

end IsaWitness.Export.S3SysCalls
