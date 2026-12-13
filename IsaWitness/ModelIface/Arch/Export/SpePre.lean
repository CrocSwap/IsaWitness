/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Open
public import IsaWitness.ModelIface.Arch.Debug.Internal.Off.SpePre
public section

/-!
# IsaWitness.ModelIface.Arch.Export.SpePre

[X], D880: discharges `ArchFacts.Open.Debug.Internal.Off.SpePre.Facts` (and transitively
`SpePost.Facts`) from `Arch.Debug.Internal.Off.SpePre` and `Kept` stages 6-10 (`CSKeep.AbsTactic`).
-/

namespace IsaWitness.Export.SpePre

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] :
    IsaWitness.ModelIface.Arch.ArchFacts.Open.Debug.Internal.Off.SpePre.Facts where
  spePre_quiet := @IsaWitness.Std.Debug.Off.spePre_quiet hMF

end IsaWitness.Export.SpePre
end
