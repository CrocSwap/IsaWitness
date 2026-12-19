/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CycleMid

public section
namespace IsaWitness.Release.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.TwoRun
set_option autoImplicit false

/-- PMU counting off and no SPE sample in flight. -/
@[expose] def PmuOff (r : Regs) : Prop :=
  Register.SPESampleInFlight.get r = false ∧
    _get_PMCR_EL0_Type_E (Register.PMCR_EL0.get r) = 0#1 ∧
    _get_MDCR_EL2_Type_HPME (Register.MDCR_EL2.get r) = 0#1

end IsaWitness.Release.TwoRun
