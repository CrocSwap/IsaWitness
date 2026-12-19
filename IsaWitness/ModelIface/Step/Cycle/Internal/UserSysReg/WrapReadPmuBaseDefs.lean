/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.Kit
public import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.BaseDefs

@[expose] public noncomputable section
open Sail
open Sail.ConcurrencyInterfaceV1
open ArmFull
open ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std.Cycle
open IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Step.SysReg.Projected
namespace IsaWitness.ModelIface.Step.SysReg.Projected.WrapRead
set_option autoImplicit false

def GTNoOkAt (W : Footprint) (sX : State) (E : State → Prop) (r0 : Regs) (m : SailM Unit) : Prop :=
  ∀ s, ExecInvW W sX s → s.regs = r0 →
    match m s with
    | .ok _ _ => False
    | .error (.User e) t =>
      (IsSEE e || IsUNDEFINED e || IsUNPREDICTABLE e || IsExceptionTaken e) = true ∧
      (if IsExceptionTaken e then E t else Weak W sX t)
    | .error _ _ => False

end IsaWitness.ModelIface.Step.SysReg.Projected.WrapRead
