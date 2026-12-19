/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.TwoRun.BranchGcs.Defs

public section
namespace IsaWitness.Forms.TwoRun
open IsaWitness.Std
open IsaWitness.ModelIface.Model
open IsaWitness.Std.TwoRun
set_option autoImplicit false

/-- The label with invariant `GcsInv`. -/
@[expose] def gcsLab (pub : List Loc) (pubMem : Nat → Prop) : Lab := {pub, pubMem, inv := GcsInv}

end IsaWitness.Forms.TwoRun
