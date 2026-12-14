/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Interface.Open.DcTranslate
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.OpenIgp
import IsaWitness.ModelIface.Arch.Translate.Internal.L2.DcTranslateProof

/-! # Export `[X]` for `ModelIface.Arch.ArchFacts.Translate.DcTranslate.Open` (D1009) -/

namespace IsaWitness.ModelIface.Arch.Export.DcTranslate
set_option autoImplicit false

public noncomputable instance
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts] :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.DcTranslate.Open :=
  IsaWitness.ModelIface.Arch.Translate.DcTranslateProof.dcTranslate_open_pf

end IsaWitness.ModelIface.Arch.Export.DcTranslate
