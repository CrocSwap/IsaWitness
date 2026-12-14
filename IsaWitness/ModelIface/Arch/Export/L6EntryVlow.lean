/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Interface.L6EntryVlow
public import IsaWitness.ModelIface.Arch.ModelFactsShims
import IsaWitness.ModelIface.Arch.Exception.Internal.EntryVlow

public noncomputable section
namespace IsaWitness.Export.L6EntryVlow
instance facts [IsaWitness.ModelIface.ModelFacts.ForArch] :
    IsaWitness.ModelIface.Arch.L6EntryVlow.Facts :=
  ⟨IsaWitness.Std.Exception.takeException_vlow_iesb⟩
end IsaWitness.Export.L6EntryVlow
