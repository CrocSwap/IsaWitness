/- SATISFIABLE for the A64-encoding atom (census row 632): the GB10 VHE witness state meets StepReady and
ThisInstrA64. -/
module
public import IsaWitness.Chip.GB10.CycleWitness
public import IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64

@[expose] public section

open Sail ArmFull
open IsaWitness.Std

namespace IsaWitness.Chip.GB10

/-- The GB10 VHE witness state's current-instruction encoding is A64 (the register's default, which the witness
keeps). -/
theorem vheWitness_thisInstrA64 : UserView.ThisInstrA64 (vheWitness (-1)).regs :=
  UserView.thisInstrA64_iff.2 rfl

theorem gb10_thisInstrA64_inhabited : ∃ s, UserView.StepReady s ∧ UserView.ThisInstrA64 s.regs :=
  ⟨_, vheWitness_stepReady, vheWitness_thisInstrA64⟩

end IsaWitness.Chip.GB10
