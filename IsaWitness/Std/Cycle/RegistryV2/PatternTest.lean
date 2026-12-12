/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Pattern
public import IsaWitness.Std.Cycle.RegistryV2.Clause

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
@[expose] public section
universe u

variable {model : String}

def Pattern.clause (p : Pattern model) : Clause (BitVec 32) (Key model) :=
  ⟨p.key, p.descriptor.seeIndex, fun w => decide (w &&& p.descriptor.mask = p.descriptor.value)⟩

def Pattern.active (p : Pattern model) (w : BitVec 32) (floor : Int) : Prop :=
  floor < p.descriptor.seeIndex ∧ w &&& p.descriptor.mask = p.descriptor.value

end
end IsaWitness.Std.RegistryV2
