/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.EntryScopeDefs
import IsaWitness.Release.Instruction.Atomic.Synthetic.Ready

public section
namespace IsaWitness.Release
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Model IsaWitness.Chip IsaWitness.Chip.GB10
open IsaWitness.Release.Instruction.Atomic.Synthetic
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

theorem entryScopeJoint :
    ∃ s : State, MatchesChipFull gb10 s.regs ∧ EntryScopeFields s :=
  ⟨st, chipMatch, by constructor <;> decide +kernel⟩

end IsaWitness.Release
