/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Interface.S3SysCallsSub
public import IsaWitness.ModelIface.Step.Interface.S3TimedWait

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.Exception.Iesb
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Step.S3DcVa
open IsaWitness.ModelIface.Step.S3SysCallsSub
open IsaWitness.ModelIface.Step.S3TimedWait

namespace IsaWitness.ModelIface.Step.S3UserSysCallsTSub
set_option autoImplicit false

/-- Trap handler premise for `AArch64_SystemAccessTrap` with `ec ∈ {0, 7}` to EL1/EL2. -/
abbrev Trap07OK (W : Footprint) (sX : State) (E : State → Prop) : Prop :=
  ∀ v target ec, ExecInvW W sX v → (ec = 0 ∨ ec = 7) →
    (target = 1#2 ∨ (target = 2#2 ∧ SimdAccess.el2At sX.regs = true)) →
    ∃ final, AArch64_SystemAccessTrap target ec v =
      .error (.User (.Error_ExceptionTaken ())) final ∧ E final

/-- EL3 FP trap premise (`AArch64_SystemAccessTrap 3#2 7`) when `HaveEL EL3 ∧ CPTR_EL3.TFP = 1`. -/
abbrev FpEl3OK (W : Footprint) (sX : State) (E : State → Prop) : Prop :=
  ∀ v, ExecInvW W sX v →
    haveEL v.regs EL3 = true →
    _get_CPTR_EL3_Type_TFP (Register.CPTR_EL3.get v.regs) = 1#1 →
    ∃ final, AArch64_SystemAccessTrap 3#2 7 v =
      .error (.User (.Error_ExceptionTaken ())) final ∧ E final

/-- [F] (D1059): Step-layer dispatchers for `UserSysCallsT.UserSysCallsTSubDispatchers`. -/
class Facts : Prop where
  sysTrap7_receipt :
    ∀ (_ : EdscrPreserved12)
      {W : Footprint} {sX u : State} (_ : ExecInvW W sX u) (target : BitVec 2)
      (_ : target = 1#2 ∨ (target = 2#2 ∧ SimdAccess.el2At sX.regs = true)),
      ∃ final mid rec,
        AArch64_SystemAccessTrap target 7 u =
          .error (.User (.Error_ExceptionTaken ())) final ∧
        Exception.reportsFar rec.exceptype = false ∧
        final.regs.PSTATE.EL = target ∧
        mid.regs = u.regs ∧ mid.mem = u.mem ∧ mid.tags = u.tags ∧
        Receipt entrySub target rec u.regs._PC 0 mid final ∧
        final.regs.bank_BitVec_32 ._EDSCR = u.regs.bank_BitVec_32 ._EDSCR

  userSysRead_step :
    ∀ {W : Footprint} {sX u : State} {E : State → Prop},
      Trap024OK W sX E → Trap07OK W sX E → FpEl3OK W sX E → ExecInvW W sX u →
      ∀ (r : UserSysReg) (t : BitVec 5),
        StepOK (ExecW sX) (ExecW sX) E ((Call.userSys (.read r t)).run u)

  userSysWrite_step :
    ∀ {W : Footprint} {sX u : State} {E : State → Prop},
      Trap024OK W sX E → Trap07OK W sX E → FpEl3OK W sX E → ExecInvW W sX u →
      ∀ (r : UserSysReg), r.writable = true → ∀ (t : BitVec 5),
        StepOK (ExecW sX) (ExecW sX) E ((Call.userSys (.write r t)).run u)

  hint_simple_step :
    ∀ {W : Footprint} {sX u : State} {E : State → Prop} (h : ArmFull.SystemHintOp),
      h ≠ .SystemHintOp_ESB → h ≠ .SystemHintOp_WFE → h ≠ .SystemHintOp_WFI →
      h ≠ .SystemHintOp_WFET → h ≠ .SystemHintOp_WFIT → ExecInvW W sX u →
      StepOK (ExecW sX) (ExecW sX) E ((Call.userSys (.hint h)).run u)

  hint_wfe_step :
    ∀ (_ : EdscrPreserved12)
      {W : Footprint} (_ : W.Pairwise Exception.Disj)
      {sX u : State} {Iw E : State → Prop},
      ExecInvW W sX u →
      (∀ t, ExecInvW W sX t → E t) →
      WfxEl12Done W sX E →
      WfxEl3Callback W sX Iw E →
      StepOK (ExecW sX) Iw E ((Call.userSys (.hint .SystemHintOp_WFE)).run u)

  hint_wfi_step :
    ∀ (_ : EdscrPreserved12)
      {W : Footprint} (_ : W.Pairwise Exception.Disj)
      {sX u : State} {Iw E : State → Prop},
      ExecInvW W sX u →
      (∀ t, ExecInvW W sX t → E t) →
      WfxEl12Done W sX E →
      WfxEl3Callback W sX Iw E →
      StepOK (ExecW sX) Iw E ((Call.userSys (.hint .SystemHintOp_WFI)).run u)

end IsaWitness.ModelIface.Step.S3UserSysCallsTSub
