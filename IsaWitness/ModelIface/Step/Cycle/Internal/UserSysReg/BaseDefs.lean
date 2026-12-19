/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.S3DcVa.BaseDefs

@[expose] public noncomputable section
open Sail
open Sail.ConcurrencyInterfaceV1
open ArmFull
open ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std.Cycle
open IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView
open IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Step.S3DcVa
namespace IsaWitness.ModelIface.Step.SysReg.Projected
set_option autoImplicit false

/-- At an empty footprint a non-taken error preserves the original user registers. -/
def Weak (W : Footprint) (x t : State) : Prop :=
  W = [] → projRegs t = projRegs x

/-- Terminal-mode `G` for system-register handlers and dispatch segments (D1011/D1022). -/
abbrev GT (W : Footprint) (sX : State) (E : State → Prop) {α : Type} (m : SailM α) : Prop :=
  G (ExecInvW W sX) (ExecW sX) (Weak W sX) E m

/-- Callback discharging `AArch64_SystemAccessTrap target ec` for EL1, EL2 (when `el2At sX.regs`),
and EL3 with `ec ∈ {0, 7, 24, 25, 29}`. -/
def SysTrapOk (W : Footprint) (sX : State) (E : State → Prop) : Prop :=
  ∀ (target : BitVec 2) (ec : Int),
    (target = EL1 ∨ (target = EL2 ∧ SimdAccess.el2At sX.regs = true) ∨ target = EL3) →
    (ec = 0 ∨ ec = 7 ∨ ec = 24 ∨ ec = 25 ∨ ec = 29) →
    GT W sX E (AArch64_SystemAccessTrap target ec)

/-- Bundled context passed to every batched SysReg handler proof and segment dispatcher. -/
structure SysRegCtx (W : Footprint) (sX : State) (E : State → Prop) : Prop where
  trap : SysTrapOk W sX E
  spmOff : ∀ u, ExecInvW W sX u →
    _get_MDSCR_EL1_Type_EnSPM (Register.MDSCR_EL1.get u.regs) = 0#1
  pmuSwOff : ∀ u, ExecInvW W sX u →
    _get_PMUSERENR_EL0_Type_SW (Register.PMUSERENR_EL0.get u.regs) = 0#1
  perfOff : ∀ u, ExecInvW W sX u →
    _get_PMUSERENR_EL0_Type_EN (Register.PMUSERENR_EL0.get u.regs) = 0#1 ∧
    _get_PMUSERENR_EL0_Type_ER (Register.PMUSERENR_EL0.get u.regs) = 0#1 ∧
    _get_PMUSERENR_EL0_Type_CR (Register.PMUSERENR_EL0.get u.regs) = 0#1 ∧
    _get_PMUSERENR_EL0_Type_UEN (Register.PMUSERENR_EL0.get u.regs) = 0#1
  noPie : featureAt sX.regs .FEAT_S1PIE = false
  noPoe : featureAt sX.regs .FEAT_S1POE = false
  tdcc : _get_MDSCR_EL1_Type_TDCC (Register.MDSCR_EL1.get sX.regs) = 1#1

end IsaWitness.ModelIface.Step.SysReg.Projected
