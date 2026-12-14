/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Interface.S3TimedWait

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.Exception.Iesb IsaWitness.ModelIface.Step.S3DcVa

namespace IsaWitness.ModelIface.Step.S3TimedWait
set_option autoImplicit false

/-- The wait trap entry equation also allows a projection proof for low vector lanes. -/
def WaitEntryDone (W : Footprint) (sX : State) (E : State → Prop) : Prop :=
  ∀ {u mid tE : State} {el : BitVec 2} {rec : ExceptionRecord},
    ExecInvW W sX u →
    rec.exceptype = .Exception_WFxTrap →
    mid.regs = u.regs → mid.mem = u.mem → mid.tags = u.tags →
    (el = 1#2 ∨ el = 2#2) →
    tE.regs.PSTATE.EL = el →
    (el = EL2 → SimdAccess.el2At u.regs = true) →
    Receipt entrySub el rec u.regs._PC 0 mid tE →
    tE.regs.bank_BitVec_32 ._EDSCR = u.regs.bank_BitVec_32 ._EDSCR →
    Drive.Same u mid → rec.pavalid = false →
    AArch64_TakeException el rec u.regs._PC 0 mid =
      .error (.User (.Error_ExceptionTaken ())) tE →
    E tE

end IsaWitness.ModelIface.Step.S3TimedWait
