/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.TwoRun

public section
namespace IsaWitness.Forms.TwoRun
open IsaWitness.Std
open IsaWitness.ModelIface.Model
open IsaWitness.Std.TwoRun
set_option autoImplicit false

/-- The branch invariant: BTYPE clear; SPE and BRBE not implemented. -/
@[expose] def BrInv (r : Regs) : Prop :=
  r.PSTATE.BTYPE = 0#2 ∧ featureAt r .FEAT_SPE = false ∧ featureAt r .FEAT_BRBE = false

/-- The branch label: policy `pub`, `pubMem`; invariant `BrInv`. -/
@[expose] def brLab (pub : List Loc) (pubMem : Nat → Prop) : Lab := {pub, pubMem, inv := BrInv}

end IsaWitness.Forms.TwoRun
