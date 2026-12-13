/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Cycle.Interface.S3.V2
public import IsaWitness.Cycle.Proof.S3V2.Class
import IsaWitness.Cycle.Proof.S3V2.Card

public section

/-! [X] (D869/D872, Release input) The thin S3 V2 classification (`S3ClassifiedV2G`, the `s3` card
field without its inventory witness) from cycle-design `S3V2.Card.s3ClassifiedV2G_of_classes` over
the OPEN classes `S3V2Top.Leaves` / `S3V2Top.Facts canon`. Imported only by Release (C8). -/
set_option autoImplicit false

namespace IsaWitness.Export.S3
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof

theorem s3Classified (canon : InventoryWitnesses) [IsaWitness.Cycle.Proof.S3V2Top.Leaves]
    [IsaWitness.Cycle.Proof.S3V2Top.Facts canon] :
    S3ClassifiedV2G canon @LandScopeQ357S :=
  s3ClassifiedV2G_of_classes (canon := canon)

end IsaWitness.Export.S3
