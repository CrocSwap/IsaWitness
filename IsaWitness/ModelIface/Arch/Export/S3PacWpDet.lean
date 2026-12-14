/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Interface.S3PacWpDet
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.ModelIface.Core.Interface.ModelFactsAdd.PairReads
import IsaWitness.ModelIface.Arch.Translate.Internal.L2.TopFrame
import IsaWitness.ModelIface.Arch.Translate.Internal.WpDet

public section
/-! [X] (D1026): exports `ModelIface.Arch.S3PacWpDet.Facts`. -/
set_option autoImplicit false

namespace IsaWitness.Export.S3PacWpDet

instance facts [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts] :
    IsaWitness.ModelIface.Arch.S3PacWpDet.Facts where
  regime0_det := IsaWitness.Std.Translate.Proof.regime0_det
  wp_det := @IsaWitness.Std.Translate.Proof.wp_det _ _

end IsaWitness.Export.S3PacWpDet
