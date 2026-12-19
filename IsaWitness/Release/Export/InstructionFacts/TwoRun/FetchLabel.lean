/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.TwoRun
public import IsaWitness.Release.Instruction.Atomic.Synthetic.RamDefs
public import IsaWitness.Release.TwoRun.CyclePubEndDefs

@[expose] public section
namespace IsaWitness.Release.Export.InstructionFacts.TwoRun
open IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Release.TwoRun
open IsaWitness.Release.Instruction.Atomic.Synthetic (st)

/-- Keep the mapped registers and bytes while allowing the event log to grow. -/
noncomputable def mappedLabel : SLab :=
  ⟨⟨cyclePubE, fun _ => True, fun _ => True⟩, fun s => s.regs = st.regs ∧ s.mem = st.mem⟩

end IsaWitness.Release.Export.InstructionFacts.TwoRun
