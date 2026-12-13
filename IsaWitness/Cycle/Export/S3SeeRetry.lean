/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.S3V2.SeeRetry

/-!
# [X] S3 V2 `s3_partSeeRetryV2_proved` export (D879 CP3)

Exports `SeeRetry.s3_partSeeRetryV2_proved` for `Release` consumption (C8/C14).
-/

set_option autoImplicit false
namespace IsaWitness.Export.S3SeeRetry
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Cycle.Proof.S3V2.SeeRetry

public section

theorem s3_partSeeRetryV2 {canon : InventoryWitnesses}
    [IsaWitness.Cycle.Proof.S3V2Top.Facts canon]
    [NonRaiserNoSee canon] [FetchRetryTarget canon] [SeeRetryRaisers canon] :
    SeeRetryV2F.S3V2F.s3_partSeeRetryV2_proved canon :=
  s3_partSeeRetryV2_proved

end

end IsaWitness.Export.S3SeeRetry
