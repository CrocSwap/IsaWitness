/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.L6Boundary
public import IsaWitness.Base.Interface.Run

@[expose] public noncomputable section

/-! # L6 Lane L5C (`M3` A40): `SeeProjectionCore` — `SEE` and site-bump `projRegs` invariance -/

open Sail ArmFull
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Cycle.Proof.L6.L5C
set_option autoImplicit false

/-- Updating `Register.SEE` leaves `projRegs` unchanged (`SeeProjection`). -/
theorem projRegs_set_see (s : State) (v : Int) :
    projRegs { s with regs := Register.SEE.set v s.regs } = projRegs s := rfl

/-- `bumpState` leaves `projRegs` unchanged. -/
theorem projRegs_bumpState (site : Nat) (s : State) :
    projRegs (bumpState site s) = projRegs s := rfl

/-- `BtiStep.bumpsState` leaves `projRegs` unchanged. -/
theorem projRegs_bumpsState (sites : List Nat) (s : State) :
    projRegs (sites.foldl (fun st site => bumpState site st) s) = projRegs s := by
  induction sites generalizing s with
  | nil => rfl
  | cons site rest ih => exact ih (bumpState site s)

end IsaWitness.Cycle.Proof.L6.L5C
