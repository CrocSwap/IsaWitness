/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.S3V2.DcClosed

/-!
# [X] S3 V2 `dcLeavesResV2_proved` export (D879 CP2)

Exports `DcClosed.dcLeavesResV2_proved` for `Release` consumption (C8/C14).
-/

set_option autoImplicit false
namespace IsaWitness.Export.S3Dc
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Cycle.Proof.S3V2.DcClosed

public section

theorem dcLeavesResV2 {canon : InventoryWitnesses}
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.DcTranslate.Open]
    [IsaWitness.Cycle.Proof.S3V2Top.Facts canon] [DcKit canon] :
    S3V2F.dcLeavesResV2_proved canon :=
  dcLeavesResV2_proved

end

end IsaWitness.Export.S3Dc
