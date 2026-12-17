/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.BttKeepWitness
public import IsaWitness.Release.Export.CardW11

/-!
# Joint non-vacuity of `BttKeep.userCycle_bttKeep` (reviewer-3 W1, Doug D2049 item 3)

At the concrete W11 start `st`, every hypothesis of `userCycle_bttKeep` holds together: the
bundle (`bttBundle_witness`) and a user cycle (`CardW11.userCycle_w11`). So its conclusion is
reached at a real cycle.
-/

@[expose] public noncomputable section
namespace IsaWitness.Release.Export.BttKeep
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model
open IsaWitness.Release.L6.L3A.W11
set_option autoImplicit false

/-- **Joint witness (W1)**: at `W11.st` the bundle holds and a user cycle exists. -/
theorem bttKeep_joint_witness (real : Type) [SailReal real] [SailReal.Laws real] :
    ∃ t, BttBundle real IsaWitness.Release.Export.L6Retry.fullInventory (seeReset st) ∧
      UserCycle real IsaWitness.Release.Export.L6Retry.fullInventory st t := by
  obtain ⟨t, h⟩ := IsaWitness.Release.Export.CardW11.userCycle_w11 real
  exact ⟨t, bttBundle_witness real, h⟩

end IsaWitness.Release.Export.BttKeep
