/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.S3SysOpsWBase
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken

/-! # SYS dispatch, invariant-free: operations that raise `Error_Undefined` at EL0 (burn-5, D402 SysInstr)

`UndefAtW W sX m`: from every strong call state, `m` raises `Error_Undefined` at the unchanged state. This is the bare
fact behind `SysOpsW.ps_undef`. Stated without a `RunOK2` shape, it serves both the S3 statement (`ps_of_undefAtW`)
and the error census (exact projection at the unchanged state). `SysInstrUndefA`..`D` restate `S3SysOpsWT1a`..`d`
in this form. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysOpsU
set_option autoImplicit false

public section

variable {W : Footprint} {sX : State}

/-- From every strong call state, `m` raises `Error_Undefined` at the unchanged state. -/
@[expose] def UndefAtW (W : Footprint) (sX : State) {α : Type} (m : SailM α) : Prop :=
  ∀ s, ExecInvW W sX s → m s = .error (.User (.Error_Undefined ())) s

theorem ps_of_undefAtW {α : Type} {m : SailM α} (h : UndefAtW W sX m) : Ps W sX m := SysOpsW.ps_undef h

end

end IsaWitness.Std.Cycle.Proof.SysOpsU
