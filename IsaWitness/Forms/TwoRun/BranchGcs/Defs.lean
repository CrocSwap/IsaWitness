/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.TwoRun.BranchQuiet.Defs

public section
namespace IsaWitness.Forms.TwoRun
open IsaWitness.Std
open IsaWitness.ModelIface.Model
open IsaWitness.Std.TwoRun
set_option autoImplicit false

/-- The branch invariant with the guarded control stack not implemented. -/
@[expose] def GcsInv (r : Regs) : Prop := BrInv r ∧ featureAt r .FEAT_GCS = false

end IsaWitness.Forms.TwoRun
