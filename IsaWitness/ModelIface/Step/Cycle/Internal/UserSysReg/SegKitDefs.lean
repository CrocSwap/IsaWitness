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
namespace IsaWitness.ModelIface.Step.SysReg.Projected
set_option autoImplicit false

/-- Segment-level property for `AArch64_AutoGen_SysReg{Read,Write}__seg<k>`:
a miss (`true`) preserves `ExecInvW W sX`, while a hit (`false`) or model error
lands in terminal mode (`ExecW sX` / `E`). -/
def SegOK (W : Footprint) (sX : State) (E : State → Prop) (m : SailM Bool) : Prop :=
  ∀ s, ExecInvW W sX s →
    match m s with
    | .ok true t => ExecInvW W sX t
    | .ok false t => ExecW sX t
    | .error (.User e) t =>
        (IsSEE e || IsUNDEFINED e || IsUNPREDICTABLE e || IsExceptionTaken e) = true ∧
        (if IsExceptionTaken e then E t else Weak W sX t)
    | .error _ _ => False

end IsaWitness.ModelIface.Step.SysReg.Projected
