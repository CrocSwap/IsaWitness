/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.EndOfDecode

public section
namespace IsaWitness.Forms.TwoRun
open IsaWitness.Std
open IsaWitness.ModelIface.Model
set_option autoImplicit false

/-- No branch-target fault is pending on these registers. -/
@[expose] def NoBti (r : Regs) : Prop := ∀ s : State, s.regs = r → btiFault s = false

end IsaWitness.Forms.TwoRun
