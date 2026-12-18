/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Machine
/-! The C3 example machine with the measured W11 `TCR_EL2` (TBI0 = 1), D2473. -/
@[expose] public noncomputable section
namespace IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Machine
open IsaWitness.Std
set_option autoImplicit false

abbrev tagged : State := stateFor true

theorem tbi0 :
    ArmFull.Functions._get_TCR_EL2_Type_TBI0 (ArmFull.Register.TCR_EL2.get tagged.regs) =
      1#1 := by decide +kernel

end IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Machine
