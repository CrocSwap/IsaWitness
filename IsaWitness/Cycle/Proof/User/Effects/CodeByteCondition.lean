/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.StateFacts

@[expose] public noncomputable section
open ArmFull IsaWitness.Std IsaWitness.Std.Translate
namespace IsaWitness.Cycle.Proof.User.Effects
set_option autoImplicit false

/-- Instruction word bytes for every ok translation alternative of `PC` are unchanged. -/
def CodeBytesKept (s t : State) (c : Cfg) (acc : AccessDescriptor) : Prop :=
  ∀ alt ∈ (translate c (memOf s) (accessOf acc true) s.regs._PC).alts,
    ∀ pa a g p, alt.outcome = .ok pa a g p →
      ∀ i < 4, t.mem.get? (pa + i) = s.mem.get? (pa + i)

end IsaWitness.Cycle.Proof.User.Effects
