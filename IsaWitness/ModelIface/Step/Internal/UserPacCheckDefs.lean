/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.Kit

@[expose] public noncomputable section
open Sail
open Sail.ConcurrencyInterfaceV1
open ArmFull
open ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std.Cycle
open IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.SimdAccess
namespace IsaWitness.ModelIface.Step.S3Pac
set_option autoImplicit false

def Track (W : Footprint) (sX : State) (P : Regs → Prop) (u : State) : Prop :=
  ExecInvW W sX u ∧ P u.regs

def TrapExit (W : Footprint) (sX : State) (P : Regs → Prop) (E : State → Prop) : Prop :=
  ∀ t el, Track W sX P t →
    ((el = EL2 ∧ SimdAccess.el2At t.regs = true) ∨
      (el = EL3 ∧ SimdAccess.hasEL3 t.regs = true)) →
    ∃ out, TrapPACUse el t = .error (.User (.Error_ExceptionTaken ())) out ∧ E out

end IsaWitness.ModelIface.Step.S3Pac
