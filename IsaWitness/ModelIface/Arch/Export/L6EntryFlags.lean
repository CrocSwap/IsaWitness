/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Interface.L6EntryFlags
public import IsaWitness.ModelIface.Arch.ModelFactsShims
import IsaWitness.ModelIface.Arch.Exception.Internal.L6EntryFlags

public noncomputable section

namespace IsaWitness.Export.L6EntryFlags

instance facts [IsaWitness.ModelIface.ModelFacts.ForArch] :
    IsaWitness.ModelIface.Arch.L6EntryFlags.Facts :=
  IsaWitness.ModelIface.Arch.Exception.Internal.L6EntryFlags.facts_inst

end IsaWitness.Export.L6EntryFlags
