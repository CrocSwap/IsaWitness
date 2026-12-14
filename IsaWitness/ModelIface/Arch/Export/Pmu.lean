/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Open
public import IsaWitness.ModelIface.Arch.Debug.Internal.Off.Pmu
public section

/-!
# IsaWitness.ModelIface.Arch.Export.Pmu

[X], D973: discharges `ArchFacts.Open.Debug.Internal.Off.Pmu.Facts` (`cycleAmbient_pairwise`
and `pmu_quiet`) from `Arch.Debug.Internal.Off.Pmu`.
-/

namespace IsaWitness.Export.Pmu

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] :
    IsaWitness.ModelIface.Arch.ArchFacts.Open.Debug.Internal.Off.Pmu.Facts where
  cycleAmbient_pairwise := @IsaWitness.Std.Debug.Off.cycleAmbient_pairwise hMF
  pmu_quiet := @IsaWitness.Std.Debug.Off.pmu_quiet hMF

end IsaWitness.Export.Pmu
end
