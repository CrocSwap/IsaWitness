/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Interface.UserEntryFlags
public import IsaWitness.ModelIface.Arch.ModelFactsShims
import IsaWitness.ModelIface.Arch.Exception.Internal.UserEntryFlags

public noncomputable section

namespace IsaWitness.Export.UserEntryFlags

instance facts [IsaWitness.ModelIface.ModelFacts.ForArch] :
    IsaWitness.ModelIface.Arch.UserEntryFlags.Facts :=
  IsaWitness.ModelIface.Arch.Exception.Internal.UserEntryFlags.facts_inst

end IsaWitness.Export.UserEntryFlags
