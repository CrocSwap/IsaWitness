/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Interface.Ready
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false
/-- The user exception level and non-reset branch state. -/
def AtEL0 (s : State) : Prop :=
  s.regs.PSTATE.EL = 0#2 ∧ BttNotReset s.regs

/-- A decode may change exception level only on Sail's exception-taken unwind. -/
def ResultOK {α : Type} (r : EStateM.Result (Sail.Error exception) State α) : Prop :=
  match r with
  | .ok _ t => AtEL0 t
  | .error e t =>
      (t.regs.PSTATE.EL = 0#2 ∨ e = .User (.Error_ExceptionTaken ())) ∧ BttNotReset t.regs

def KeepsEL0 {α : Type} (m : SailM α) : Prop :=
  ∀ s, AtEL0 s → ResultOK (m s)

/-- No outcome asks the outer decoder to retry another decoder branch. -/
def NoSee {α : Type} : EStateM.Result (Sail.Error exception) State α → Prop
  | .error (.User e) _ => IsSEE e = false
  | _ => True

end IsaWitness.Std.UserView.Decode
end
