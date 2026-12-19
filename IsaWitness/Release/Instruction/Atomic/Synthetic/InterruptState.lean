/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Instruction.Atomic.Synthetic.RamDefs

@[expose] public noncomputable section
namespace IsaWitness.Release.Instruction.Atomic.Synthetic
open ArmFull IsaWitness.Std
set_option autoImplicit false

/-- Assert one physical timer interrupt on the mapped machine. -/
def pending : State :=
  { st with regs := Register.__GIC_Pending.set (some .InterruptID_CNTP) st.regs }

end IsaWitness.Release.Instruction.Atomic.Synthetic
