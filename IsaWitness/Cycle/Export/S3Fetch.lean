/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.S3V2.PartFetch

/-!
# [X] S3 V2 `s3_partFetch` export (D971)

Exports discharged `S3V2Top.Facts.s3_partFetch` from
`Cycle.Proof.S3V2.PartFetch` for `Release` consumption (C8/C14).
-/

set_option autoImplicit false
namespace IsaWitness.Export.S3Fetch
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Cycle.Proof.S3V2.PartFetch

public section

theorem s3_partFetch
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.Arch.S3Interrupt.Facts]
    [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
    {canon : InventoryWitnesses} :
    S3V2F.s3_partFetch canon :=
  s3_partFetch_proved

end

end IsaWitness.Export.S3Fetch
