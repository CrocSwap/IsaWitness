/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.RegisterProjection

@[expose] public noncomputable section

/-! # User Lane L5B (`M3`): `FormErrorBridge` — `ExecInvP` & `RunOK2` projection helpers (D1124) -/

open Sail ArmFull
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof

namespace IsaWitness.Cycle.Proof.User.Faults
set_option autoImplicit false

theorem execInvP_projRegs_symm {W : Footprint} {r s : State} (h : ExecInvP W r s) :
    projRegs r = projRegs s :=
  (projRegs_of_execInvP h).symm

theorem execInvP_trans_proj {W : Footprint} {r s t : State} (h : ExecInvP W r s)
    (ht : projRegs t = projRegs s) : projRegs t = projRegs r :=
  ht.trans (projRegs_of_execInvP h)

/-- Extract `E t` from `RunOK2 Is Iw E (.error (.User (.Error_ExceptionTaken ())) t)`. -/
theorem runOK2_exceptionTaken_E {Is Iw E : State → Prop} {α : Type} {t : State}
    (h : RunOK2 Is Iw E
      (.error (.User (.Error_ExceptionTaken ())) t : EStateM.Result _ State α)) :
    E t := by
  simpa [RunOK2, IsExceptionTaken] using h.2

/-- Extract `Iw t` from `RunOK2 Is Iw E (.error (.User e) t)` when `e` is not `ExceptionTaken`. -/
theorem runOK2_nonTaken_Iw {Is Iw E : State → Prop} {α : Type} {e : exception} {t : State}
    (h : RunOK2 Is Iw E (.error (.User e) t : EStateM.Result _ State α))
    (hne : ¬ IsExceptionTaken e) : Iw t := by
  simpa [RunOK2, hne] using h.2

end IsaWitness.Cycle.Proof.User.Faults
