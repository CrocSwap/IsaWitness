/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Interface.S3SysRegW03A

@[expose] public noncomputable section
open Sail
open Sail.ConcurrencyInterfaceV1
open ArmFull
open ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std.Cycle
open IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Regime
open IsaWitness.ModelIface.Step.S3SysRegW
namespace IsaWitness.ModelIface.Step.SysReg.Projected
set_option autoImplicit false

/-- Extra `GapCtx`-derived register invariants needed by Write0..7 segments. -/
structure SysRegWriteExtra (W : Footprint) (sX : State) : Prop where
  hd : ∀ s, ExecInvW W sX s → DebugResourcesWellFormed s.regs
  hwriteCtx : ∀ s, ExecInvW W sX s → S3SysRegW.SysRegWriteCtx s
  hel3 : ∀ s, ExecInvW W sX s → haveEL s.regs EL3 = true
  htdcc : ∀ s, ExecInvW W sX s →
    _get_MDSCR_EL1_Type_TDCC (Register.MDSCR_EL1.get s.regs) = 1#1
  hpien : _get_SCR_EL3_Type_PIEn (Register.SCR_EL3.get sX.regs) = 0#1

end IsaWitness.ModelIface.Step.SysReg.Projected
