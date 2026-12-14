/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.Interface.SimdFallthrough
import IsaWitness.ModelIface.Decode.SimdFallthrough

public section

/-! [X] (D1009) Closed export of `Decode.SimdFallthrough.Facts`. Imported only by Release (C8). -/
namespace IsaWitness.ModelIface.Decode.Export.SimdFallthrough

instance facts : IsaWitness.ModelIface.Decode.SimdFallthrough.Facts :=
  IsaWitness.ModelIface.Decode.SimdFallthrough.facts_pf

end IsaWitness.ModelIface.Decode.Export.SimdFallthrough
