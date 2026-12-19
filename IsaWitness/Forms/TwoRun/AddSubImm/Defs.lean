/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.TwoRun
public import IsaWitness.Forms.TwoRun.BtiStep.Defs

public section
namespace IsaWitness.Forms.TwoRun
open IsaWitness.Std
open IsaWitness.ModelIface.Model
open IsaWitness.Std.TwoRun
set_option autoImplicit false

/-- The label of the ALU class rules: public locations `pub`, public bytes `pubMem`, invariant: no
pending branch-target fault. -/
@[expose] def aluLab (pub : List Loc) (pubMem : Nat → Prop) : Lab :=
  { pub := pub, pubMem := pubMem, inv := NoBti }

end IsaWitness.Forms.TwoRun
