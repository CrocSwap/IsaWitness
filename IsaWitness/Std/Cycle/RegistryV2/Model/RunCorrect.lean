/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.RunSite
public import IsaWitness.Std.Cycle.RegistryV2.Model.FirstCorrect

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
public section
universe u

open ArmFull

theorem run_correct {α : Type} (miss : SailM α) (sites : List (Site α)) :
    compileSites miss sites = runSite miss sites :=
  funext (first_correct miss sites)

end
end IsaWitness.Std.Cycle.RegistryV2.Model
