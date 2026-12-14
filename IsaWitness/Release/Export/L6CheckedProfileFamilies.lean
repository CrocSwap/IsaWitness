/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.L6ProfileAtomic
public import IsaWitness.Release.Export.L6ProfileOrdered

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Cycle.Proof.L6.L5B IsaWitness.Release.Export.L6Retry
namespace IsaWitness.Release.Export.L6Profile
set_option autoImplicit false

def formsProfileFamilies : List Form := formsAtomic ++ formsExclusive ++ formsOrdered

theorem checkedProfileFamilies [IsaWitness.ModelIface.ModelFacts.ForArch] :
    CheckedProfile fullInventory formsProfileFamilies :=
  CheckedProfile.append (CheckedProfile.append checkedAtomic checkedExclusive) checkedOrdered

theorem formsProfileFamilies_length : formsProfileFamilies.length = 73 := by rfl

end IsaWitness.Release.Export.L6Profile
