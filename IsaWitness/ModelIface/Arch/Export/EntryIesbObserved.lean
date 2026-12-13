/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Open
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryIesbObserved
public section

/-!
# IsaWitness.ModelIface.Arch.Export.EntryIesbObserved

[X], D880: discharges `ArchFacts.Open.Exception.Internal.EntryIesbObserved.Facts` from the
proved `EntryIesbObserved` chain (unblocked by structural `FieldCongr.Lo32`).
-/

namespace IsaWitness.Export.EntryIesbObserved

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] :
    IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.EntryIesbObserved.Facts where
  takeException_observed := @IsaWitness.Std.Exception.Iesb.takeException_observed hMF

end IsaWitness.Export.EntryIesbObserved
end
