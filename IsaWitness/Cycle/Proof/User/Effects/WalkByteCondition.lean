/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.StateFacts

@[expose] public noncomputable section
open ArmFull IsaWitness.Std IsaWitness.Std.Translate
namespace IsaWitness.Cycle.Proof.User.Effects
set_option autoImplicit false

/-- Descriptor bytes read by the translation walk of `va` are unchanged from `s` to `t`. -/
def WalkBytesKept (s t : State) (va : BitVec 64) (acc : AccessDescriptor) (c : Cfg) : Prop :=
  ∀ a ∈ (translate c (memOf s) (accessOf acc true) va).reads,
    ∀ i < 8, t.mem.get? (a + i) = s.mem.get? (a + i)

end IsaWitness.Cycle.Proof.User.Effects
