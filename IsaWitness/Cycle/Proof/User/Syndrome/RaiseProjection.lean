/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Syndrome.QueryProjection

@[expose] public noncomputable section

/-! # User Lane L5C (`M3` A40): `RaiseProjection` — raised undefined preserves `projRegs` -/

open Sail ArmFull
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof

namespace IsaWitness.Cycle.Proof.User.Syndrome
set_option autoImplicit false

/-- Raising `Error_Undefined ()` at `ExecInvP I sX s` satisfies `RunOK2` with exact `projRegs`. -/
theorem raise_undefined_runOK2P {I : State → Prop} {sX s : State} {E : State → Prop}
    (hs : ExecInvP I sX s) :
    RunOK2 (fun _ => True) (fun t => projRegs t = projRegs sX) E
      (.error (.User (.Error_Undefined ())) s : EStateM.Result _ State Unit) :=
  runOK2P_of_untaken (x := fun u => .error (.User (.Error_Undefined ())) u)
    hs rfl rfl (by decide) rfl

/-- Raising `Error_See msg` at `ExecInvP I sX s` satisfies `RunOK2` with exact `projRegs`. -/
theorem raise_see_runOK2P {I : State → Prop} {sX s : State} {E : State → Prop}
    (msg : String) (hs : ExecInvP I sX s) :
    RunOK2 (fun _ => True) (fun t => projRegs t = projRegs sX) E
      (.error (.User (.Error_See msg)) s : EStateM.Result _ State Unit) :=
  runOK2P_of_untaken (x := fun u => .error (.User (.Error_See msg)) u)
    hs rfl rfl (by intro h; cases h) rfl

end IsaWitness.Cycle.Proof.User.Syndrome
