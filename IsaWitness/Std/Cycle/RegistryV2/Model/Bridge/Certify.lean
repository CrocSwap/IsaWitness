/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Aligned
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.TableLaw
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.GroupSound
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Target

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting IsaWitness.Std.Cycle
namespace Bridge

theorem certify {g : Group} {rs : List Route} (law : TableLaw g rs) (f : Form)
    (group : groupCert f.mask f.value groupCases = some g)
    (cert : selectTarget f.mask f.value f.seeFloor f.seeIndex [] rs = true) :
    Aligned f := by
  intro real inst w see hm lower lt
  have pin : w &&& f.mask = f.value := eq_of_beq (Bool.and_eq_true_iff.mp hm).1
  rw [group_sound pin group, law real w see]
  exact rank_target rs pin lower lt (by intro x hx; cases hx) cert

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
