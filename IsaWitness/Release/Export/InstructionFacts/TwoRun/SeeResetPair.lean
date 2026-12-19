/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.SeeResetPair
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.MappedFetch

public section
namespace IsaWitness.Release.Export.InstructionFacts.TwoRun
open IsaWitness.Std IsaWitness.Release.TwoRun
open IsaWitness.Release.Instruction.Atomic.Synthetic (st)
export _root_.IsaWitness.Release.TwoRun (fetchReady_seeReset)

theorem readyForReset : ∃ (pubMem : Nat → Prop) (s : State), FetchReady pubMem s :=
  ⟨_, st, pairedReady⟩

end IsaWitness.Release.Export.InstructionFacts.TwoRun
