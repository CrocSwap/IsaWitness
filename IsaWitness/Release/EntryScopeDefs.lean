/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.S3.Scope
public import IsaWitness.Cycle.Interface.SeeReset
public import IsaWitness.Chip.Interface.Discharge
public import IsaWitness.Chip.Interface.GB10

@[expose] public noncomputable section
namespace IsaWitness.Release
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Chip IsaWitness.Chip.GB10
set_option autoImplicit false

/-- The debug and PMU controls at entry, independent of feature discovery. -/
structure EntryScopeFields (s : State) : Prop where
  enSpm : (s.regs.bank_BitVec_64 .MDSCR_EL1).extractLsb' 34 1 = 0#1
  pmuSw : (s.regs.bank_BitVec_64 .PMUSERENR_EL0).extractLsb' 1 1 = 0#1
  tdcc : (s.regs.bank_BitVec_64 .MDSCR_EL1).extractLsb' 12 1 = 1#1

/-- The chip profile supplies the remaining two feature conditions. -/
def EntryScopeClaim : Prop :=
  ∀ s : State, MatchesChipFull gb10 s.regs → EntryScopeFields s → CfgScope (seeReset s)

end IsaWitness.Release
