/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Instruction.Atomic.Synthetic.Ready
public import IsaWitness.Base.Interface.FormSchema

public section
namespace IsaWitness.Release.Export.UserGateExamples
open ArmFull IsaWitness.Std IsaWitness.Chip IsaWitness.Chip.GB10
open IsaWitness.Release.Instruction.Atomic.Synthetic
set_option autoImplicit false

theorem matchedGate :
    ∃ (_ : Prog) (_ _ : Bool) (s : State), MatchesChipFull gb10 s.regs :=
  ⟨.call (fun _ => .exc (.softwareBreakpoint 0#16)) (fun _ => .done),
    false, false, st, chipMatch⟩

theorem matchedLengths : ∃ r : Regs, MatchesChipFull gb10 r :=
  ⟨st.regs, chipMatch⟩

end IsaWitness.Release.Export.UserGateExamples
