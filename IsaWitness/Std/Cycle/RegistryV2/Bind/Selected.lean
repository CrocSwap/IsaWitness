/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.OutcomeDefs

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
@[expose] public section
universe u

open IsaWitness.Std.Cycle
namespace Bind

/-- Small check for a row outside the ascending prefix. -/
def selected (f : Form) : Bool :=
  (classifyFormAbove (f.seeIndex - 1) f.witness).map Form.ctorIdx == some f.ctorIdx

end Bind

end
end IsaWitness.Std.RegistryV2
