/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Machine

/-! D2473. Restore W11's TCR_EL2, including the measured TBI0 bit, on the allocator example. -/
@[expose] public noncomputable section
namespace IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Machine
open IsaWitness.Std IsaWitness.Release.L6.L3A
set_option autoImplicit false

abbrev tagged : State := stateFor true

end IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Machine
