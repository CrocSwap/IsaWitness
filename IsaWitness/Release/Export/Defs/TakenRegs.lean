/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.InstructionData.EpilogueConditions
public import IsaWitness.Arch.Interface.UserView

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.UserView
namespace IsaWitness.Release.Export.Proof.Effects
set_option autoImplicit false

def TakenRegs (r u : State) : Prop :=
  u.regs.PSTATE.EL ≠ 0#2 → CycleEpilogueReady u ∧ projRegs u = projRegs r

end IsaWitness.Release.Export.Proof.Effects
