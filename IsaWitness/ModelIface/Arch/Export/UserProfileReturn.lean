/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.Base.Interface.FormSchema
import IsaWitness.ModelIface.Arch.Debug.Internal.Off.LoadStore

open IsaWitness.Std
namespace IsaWitness.ModelIface.Arch.UserProfileReturn
set_option autoImplicit false

public theorem loadStore [IsaWitness.ModelIface.ModelFacts.ForArch] (s : State)
    (ar ex at' : BitVec 1) (load : Bool) :
    ∃ t, (Call.profile (.speSampleExtendedLoadStore ar ex at' load)).run s = .ok () t := by
  obtain ⟨t, run, _⟩ := Debug.Off.loadStore_quiet s ar ex at' load
  exact ⟨t, run⟩

end IsaWitness.ModelIface.Arch.UserProfileReturn
