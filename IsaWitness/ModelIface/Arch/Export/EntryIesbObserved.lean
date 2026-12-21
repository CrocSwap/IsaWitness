/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Fetch.Receipt.Lo32Defs
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Open
import IsaWitness.ModelIface.Arch.Exception.Internal.EntryIesbObserved
import IsaWitness.ModelIface.Arch.Fetch.Internal.Receipt.Lo32
public section

/-!
# IsaWitness.ModelIface.Arch.Export.EntryIesbObserved

[X], D880: discharges `ArchFacts.Open.Exception.Internal.EntryIesbObserved.Facts` and
`Arch.Fetch.Internal.Receipt.Lo32.Open` from the proved `EntryIesbObserved` + `FieldCongr.Lo32`
chain.
-/

namespace IsaWitness.Export.EntryIesbObserved

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] :
    IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.EntryIesbObserved.Facts where
  takeException_observed := @IsaWitness.Std.Exception.Iesb.takeException_observed hMF

instance [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] :
    IsaWitness.ModelIface.Arch.Fetch.Internal.Receipt.Lo32.Open where
  lo32_queryD := @IsaWitness.Std.Exception.lo32_queryD hMF

end IsaWitness.Export.EntryIesbObserved
end
