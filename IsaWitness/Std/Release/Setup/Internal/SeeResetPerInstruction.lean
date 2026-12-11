/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.UserView.UserView.ReleaseSetupFrame
import all IsaWitness.Std.Base.Schema
import all IsaWitness.Std.Base.Inventory
import all IsaWitness.Std.UserView.UserView.ReleaseSetupFrame
public import IsaWitness.Std.UserView.SeeResetPerInstructionDefs
import all IsaWitness.Std.UserView.SeeResetPerInstructionDefs

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.UserView

set_option autoImplicit false

theorem seeResetValue_eq : seeResetValue = -1 := by
  unfold seeResetValue
  rfl

/-- The generated register initializer reads this oracle slot. Its
value is independent of the explicit boundary correction. -/
theorem originalSeeInitializationDraw (s : State) :
    (undefined_int_at (.site 7641) () : SailM Int) s =
      .ok (s.choiceState.1 (.site 7641) .int) s := rfl

theorem resetSeeState_eq (s : State) :
    resetSeeState s = {s with regs := Register.SEE.set seeResetValue s.regs} := by
  unfold resetSeeState
  rfl

theorem correctedTopLevel_eq {real : Type} [SailReal real] (s : State) :
    correctedTopLevel (real := real) s =
      (__TopLevel (real := real) () : SailM Unit) (resetSeeState s) := by
  unfold correctedTopLevel
  rfl

theorem correctedTopLevel_seeReset (real : Type) [SailReal real] :
    SeeResetPerInstruction real (correctedTopLevel (real := real)) :=
  correctedTopLevel_eq

@[simp] theorem resetSeeState_see (s : State) :
    Register.SEE.get (resetSeeState s).regs = seeResetValue := by
  rw [resetSeeState_eq]
  rfl

theorem seeReset_stable : SetupStable (fun r => Register.SEE.get r) := by
  constructor <;> intros <;> rfl

set_option maxHeartbeats 1200000 in
theorem seeReset_lt_formIndex (form : Form) : seeResetValue < form.seeIndex := by
  cases form <;> decide +kernel

/-- The upper clause bound of `UserReady` at a reached fresh decode.
A form reached by an in-cycle SEE retry still needs its retry-floor proof. -/
theorem seeLt_of_resetLatch (form : Form) {s : State}
    (fresh : Register.SEE.get s.regs = seeResetValue) :
    Register.SEE.get s.regs < form.seeIndex :=
  fresh.symm ▸ seeReset_lt_formIndex form

theorem resetSeeState_seeLt (form : Form) (s : State) :
    Register.SEE.get (resetSeeState s).regs < form.seeIndex :=
  seeLt_of_resetLatch form (resetSeeState_see s)

end IsaWitness.Std.UserView
end
