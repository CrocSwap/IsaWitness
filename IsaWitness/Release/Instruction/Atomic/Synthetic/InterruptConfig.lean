/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Instruction.Atomic.Synthetic.Layout

@[expose] public noncomputable section
namespace IsaWitness.Release.Instruction.Atomic.Synthetic
open IsaWitness.Std.Translate
set_option autoImplicit false

def irqConfig : Cfg :=
  (cfgAt pending 0#64).get (pendingLayout 0).1

end IsaWitness.Release.Instruction.Atomic.Synthetic
