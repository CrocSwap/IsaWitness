/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.ProfileAtomic
public import IsaWitness.Release.Export.ProfileOrdered

@[expose] public noncomputable section
open IsaWitness.Release.Export.FormInventory
open IsaWitness.Std IsaWitness.Cycle.Proof.User.Faults IsaWitness.Release.Export.Proof.Faults IsaWitness.Release.Export.FormInventory IsaWitness.Release.Export.Retry
namespace IsaWitness.Release.Export.Profile
set_option autoImplicit false

def formsProfileFamilies : List Form := formsAtomic ++ formsExclusive ++ formsOrdered

theorem checkedProfileFamilies [IsaWitness.ModelIface.ModelFacts.ForArch] :
    CheckedProfile fullInventory formsProfileFamilies :=
  CheckedProfile.append (CheckedProfile.append checkedAtomic checkedExclusive) checkedOrdered

end IsaWitness.Release.Export.Profile
