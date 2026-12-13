/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.S3.V2
public import IsaWitness.Cycle.Proof.S3V2.Class
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.RestoreAlg
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.RestoreCompose
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.RestoreComposeMono
import IsaWitness.Cycle.Proof.S3V2.Card

public section

/-! [X] (Release input) The thin S3 V2 statement `S3ClassifiedV2G canon` of
`Cycle.Interface.S3.V2` at the signed scope `@LandScopeQ357S`, proved by the private
`Cycle.Proof.S3V2.{Top, Card}` (v10 whole-cycle assembly, verbatim) over the OPEN classes
`S3V2Top.Leaves` and `S3V2Top.Facts canon`. Imported only by Release (C8). -/
set_option autoImplicit false

namespace IsaWitness.Export.S3V2

open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof in
theorem classifiedV2G {canon : InventoryWitnesses} [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
    [IsaWitness.Cycle.Proof.S3V2Top.Leaves] [IsaWitness.Cycle.Proof.S3V2Top.Facts canon] :
    S3ClassifiedV2G canon @LandScopeQ357S :=
  s3ClassifiedV2G_of_classes

end IsaWitness.Export.S3V2
