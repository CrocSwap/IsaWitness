/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Bind.RetryKeys
public import IsaWitness.Std.Cycle.RegistryV2.Bind.Program
public import IsaWitness.Std.Cycle.RegistryV2.Entry

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
@[expose] public section
universe u

open IsaWitness.Std.Cycle IsaWitness.Std.RegistryV2.Sve
namespace Bind

def legacyEntry (group : Form → String) (f : Form) (w : FormWitness f) :
    Entry (legacyKey group f) :=
  ⟨ofForm model (group f) f, ofWitness model (group f) w⟩

end Bind

end
end IsaWitness.Std.RegistryV2
