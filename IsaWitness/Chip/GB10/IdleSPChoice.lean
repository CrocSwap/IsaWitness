/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Bytes.Base
public import IsaWitness.Std.Model.BtiStep
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Model.BtiStep
import all IsaWitness.Std.Base.Run.Defs
import all IsaWitness.Std.Base.Schema.Defs
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Forms.Sve.Bytes
namespace IsaWitness.Chip.GB10.IdleSP
set_option autoImplicit false
public section

theorem bumps_oracle (ks : List Nat) (s : State) :
    (BtiStep.bumpsState ks s).choiceState.1 = s.choiceState.1 := by
  induction ks generalizing s with
  | nil => rfl
  | cons k ks ih => exact ih (bumpState k s)

theorem skip_check (s : State) (h : s.choiceState.1 = (default : State).choiceState.1)
    (idle fetch : Prog) :
    (selectBase 31#5 false idle fetch).run s = idle.run (bumpState 514 s) := by
  change (Prog.choose 514 .bool (fun check => if check then LdstKit.spCheckProg idle else idle)).run s = _
  rw [Prog.run_choose]
  have draw : Undef.bool.run (nextLabel 514 s) (bumpState 514 s) = .ok false (bumpState 514 s) := by
    change EStateM.Result.ok (s.choiceState.1 (nextLabel 514 s) .bool) (bumpState 514 s) = _
    rw [h]
    rfl
  rw [draw]
  rfl

end
end IsaWitness.Chip.GB10.IdleSP
