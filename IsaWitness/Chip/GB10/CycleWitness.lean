/- SATISFIABLE for the cycle readiness: burn-5 off witness state also meets CycleReady and BttNotReset. -/
module
public import IsaWitness.Chip.GB10.OffWitness
public import IsaWitness.Std.UserView.Cycle.Internal.CycleStmt

@[expose] public section

open Sail ArmFull
open IsaWitness.Std

namespace IsaWitness.Chip.GB10

/-- The cycle readiness premise holds at the GB10 VHE witness state (the same state as gb10_off_inhabited). -/
theorem vheWitness_stepReady : UserView.StepReady (vheWitness (-1)) where
  off := vheWitness_off
  user := vheWitness_userCtx
  cycle := ⟨by decide +kernel, by decide +kernel⟩
  btt := by unfold UserView.BttNotReset; intro h; cases h

theorem gb10_stepReady_inhabited : ∃ s, UserView.StepReady s := ⟨_, vheWitness_stepReady⟩

end IsaWitness.Chip.GB10
