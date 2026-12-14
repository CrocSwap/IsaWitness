/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.S3V2.PartInterrupt

/-!
# [X] S3 V2 `s3_partInterrupt` export (D971)

Exports discharged `S3V2Top.Facts.s3_partInterrupt` from
`Cycle.Proof.S3V2.PartInterrupt` for `Release` consumption (C8/C14).
-/

set_option autoImplicit false
namespace IsaWitness.Export.S3Interrupt
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Cycle.Proof.S3V2.PartInterrupt

public section

theorem s3_partInterrupt
    [IsaWitness.ModelIface.Arch.S3Interrupt.Facts]
    [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
    {canon : InventoryWitnesses} :
    S3V2F.s3_partInterrupt canon :=
  s3_partInterrupt_proved

end

end IsaWitness.Export.S3Interrupt
