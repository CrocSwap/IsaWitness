/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Bind.Descriptor
public import IsaWitness.Std.Cycle.RegistryV2.Program

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
@[expose] public section
universe u

def ofWitness (model group : String) {f : Form} (w : FormWitness f) :
    Program (ofForm model group f) :=
  ⟨w.spec.Fields, w.spec.encode, w.spec.cases, w.spec.reads, w.spec.lawful,
   w.effects.writes, w.effects.calls, w.effects.choices, w.effects.raises,
   w.effects.raiseKinds, w.effects.invisible⟩

end
end IsaWitness.Std.RegistryV2
