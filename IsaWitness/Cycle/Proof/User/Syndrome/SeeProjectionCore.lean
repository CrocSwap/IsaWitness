/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.ResetSeeState
public import IsaWitness.Cycle.Interface.Boundary
public import IsaWitness.Base.Interface.Run

@[expose] public noncomputable section

/-! Register projection after a SEE reset or site counter update. -/

open Sail ArmFull
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Cycle.Proof.User.Syndrome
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

end IsaWitness.Cycle.Proof.User.Syndrome

namespace IsaWitness.Cycle.Proof.User.Entry
open IsaWitness.Cycle.Proof.User.Syndrome

theorem resetSeeState_see (s : State) : Register.SEE.get (resetSeeState s).regs = -1 := rfl

theorem resetSeeState_el (s : State) : (resetSeeState s).regs.PSTATE.EL = s.regs.PSTATE.EL := rfl

theorem resetSeeState_nRW (s : State) :
    (resetSeeState s).regs.PSTATE.nRW = s.regs.PSTATE.nRW := rfl

theorem resetSeeState_pc (s : State) : (resetSeeState s).regs._PC = s.regs._PC := rfl

theorem resetSeeState_mem (s : State) : (resetSeeState s).mem = s.mem := rfl

theorem resetSeeState_projRegs (s : State) : projRegs (resetSeeState s) = projRegs s :=
  projRegs_set_see s seeResetValue

end IsaWitness.Cycle.Proof.User.Entry
