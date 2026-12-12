/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Bind.Ascending
public import IsaWitness.Std.Cycle.RegistryV2.Bind.Selected
import all IsaWitness.Std.Cycle.AllForms.Defs
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Base.Inventory.Defs

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
public section
universe u

open IsaWitness.Std.Cycle
namespace Bind

set_option maxRecDepth 10000

theorem prefix_check : ascending (-1) (allForms.take 767) = true := by decide +kernel

theorem tail_sample : ((allForms.drop 767).take 2).all selected = true := by decide +kernel

end Bind

end
end IsaWitness.Std.RegistryV2
