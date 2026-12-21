/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.OpenIgp
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
import IsaWitness.ModelIface.Arch.Translate.Internal.IgpCongr
import IsaWitness.ModelIface.Arch.Translate.Internal.IgpCongr.OpenInst

public section
/-!
# IsaWitness.ModelIface.Arch.Export.IgpCongr

[X], D875: ships the `Arch.Translate.Internal.IgpCongr` chain together with `OpenInst`
(discharging all three `OpenIgp` fields with no open assumptions).
-/
namespace IsaWitness.ModelIface.Arch.Export.IgpCongr

instance [IsaWitness.ModelIface.ModelFacts.ForArch] :
    IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts :=
  IsaWitness.Std.Translate.IgpCongr.openIgpFacts

end IsaWitness.ModelIface.Arch.Export.IgpCongr
