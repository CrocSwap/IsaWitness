/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Interface.SeeRetryDecode
public import IsaWitness.ModelIface.Step.Interface.S3MemHelpers
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
import IsaWitness.ModelIface.Step.Cycle.Internal.SeeRetryDecode

public section

/-! [X] (D1009) Closed export of `Step.SeeRetryDecode.Facts`. Imported only by Release (C8). -/
namespace IsaWitness.ModelIface.Step.Export.SeeRetryDecode

instance facts [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts] :
    IsaWitness.ModelIface.Step.SeeRetryDecode.Facts :=
  IsaWitness.ModelIface.Step.SeeRetryDecode.facts_pf

end IsaWitness.ModelIface.Step.Export.SeeRetryDecode
