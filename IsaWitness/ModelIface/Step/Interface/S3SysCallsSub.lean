/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Interface.S3DcVa

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.Exception.Iesb
open IsaWitness.Std.Kit.Core.ObservationFrame
open IsaWitness.ModelIface.Step.S3DcVa

namespace IsaWitness.ModelIface.Step.S3SysCallsSub
set_option autoImplicit false

/-- Trap handler premise for `AArch64_SystemAccessTrap` with `ec ∈ {0, 24}`. -/
abbrev Trap024OK (W : Footprint) (sX : State) (E : State → Prop) : Prop :=
  ∀ v target ec, ExecInvW W sX v → (ec = 0 ∨ ec = 24) →
    (target = 1#2 ∨ (target = 2#2 ∧ SimdAccess.el2At sX.regs = true)) →
    ∃ final, AArch64_SystemAccessTrap target ec v =
      .error (.User (.Error_ExceptionTaken ())) final ∧ E final

/-- `StepOK` for a system-call action at any strong state. -/
abbrev Ps (W : Footprint) (sX : State) (Iw E : State → Prop) {α : Type} (m : SailM α) : Prop :=
  ∀ s, ExecInvW W sX s → StepOK (ExecInvW W sX) Iw E (m s)

/-- [F] (D1029): Step-layer dispatchers for `Cycle.Proof.S3V2.SysCalls.SysCallsSubDispatchers`. -/
class Facts : Prop where
  sysTrap024_receipt :
    ∀ (_ : EdscrPreserved12)
      {W : Footprint} {sX u : State} (_ : ExecInvW W sX u) (target : BitVec 2) (ec : Int)
      (_ : ec = 0 ∨ ec = 24)
      (_ : target = 1#2 ∨ (target = 2#2 ∧ SimdAccess.el2At sX.regs = true)),
      ∃ final mid rec,
        AArch64_SystemAccessTrap target ec u =
          .error (.User (.Error_ExceptionTaken ())) final ∧
        Exception.reportsFar rec.exceptype = false ∧
        final.regs.PSTATE.EL = target ∧
        mid.regs = u.regs ∧ mid.mem = u.mem ∧ mid.tags = u.tags ∧
        Receipt entrySub target rec u.regs._PC 0 mid final ∧
        final.regs.bank_BitVec_32 ._EDSCR = u.regs.bank_BitVec_32 ._EDSCR

  read128_step :
    ∀ {W : Footprint} {sX : State} {Iw E : State → Prop},
      (∀ v, ExecInvW W sX v → Iw v) → Trap024OK W sX E →
      ∀ (op0 op1 crn crm op2 t t2 : Int),
        ((integer_subrange op0 1 0 == 0b01#2 || integer_subrange op0 1 0 == 0b11#2) &&
          (integer_subrange crn 3 0 == 0b1011#4 || integer_subrange crn 3 0 == 0b1111#4)) = false →
        Ps W sX Iw E (AArch64_SysRegRead128 op0 op1 crn crm op2 t t2)

  write128_step :
    ∀ {W : Footprint} {sX : State} {Iw E : State → Prop},
      (∀ v, ExecInvW W sX v → Iw v) → Trap024OK W sX E →
      ∀ (op0 op1 crn crm op2 t t2 : Int),
        ((integer_subrange op0 1 0 == 0b01#2 || integer_subrange op0 1 0 == 0b11#2) &&
          (integer_subrange crn 3 0 == 0b1011#4 || integer_subrange crn 3 0 == 0b1111#4)) = false →
        Ps W sX Iw E (AArch64_SysRegWrite128 op0 op1 crn crm op2 t t2)

  instr128_step :
    ∀ {W : Footprint} {sX : State} {Iw E : State → Prop},
      (∀ v, ExecInvW W sX v → Iw v) → Trap024OK W sX E →
      ∀ (op0 op1 crn crm op2 t t2 : Int),
        ((integer_subrange op0 1 0 == 0b01#2 || integer_subrange op0 1 0 == 0b11#2) &&
          (integer_subrange crn 3 0 == 0b1011#4 || integer_subrange crn 3 0 == 0b1111#4)) = false →
        Ps W sX Iw E (AArch64_SysInstr128 op0 op1 crn crm op2 t t2)

  instr_step :
    ∀ {W : Footprint} {sX : State} {Iw E : State → Prop},
      (∀ v, ExecInvW W sX v → Iw v) → Trap024OK W sX E → (∀ v, ExecInvW W sX v → E v) →
      _get_SCR_EL3_Type_GCSEn (sX.regs.bank_BitVec_64 Bank_BitVec_64.SCR_EL3) = 0#1 →
      ∀ (op0 op1 crn crm op2 t : Int), (0 ≤ t ∧ t ≤ 31) →
        ((integer_subrange op0 1 0 == 0b01#2 || integer_subrange op0 1 0 == 0b11#2) &&
          (integer_subrange crn 3 0 == 0b1011#4 || integer_subrange crn 3 0 == 0b1111#4)) = false →
        (∀ el, Ps W sX Iw E (DC_CVAC_SysOpsWrite_a3e7839db596aa73 el
          (integer_subrange op0 1 0) (integer_subrange op1 2 0)
          (integer_subrange crn 3 0) (integer_subrange op2 2 0)
          (integer_subrange crm 3 0) t)) →
        (∀ el, Ps W sX Iw E (DC_CVADP_SysOpsWrite_2fe8e7b346963113 el
          (integer_subrange op0 1 0) (integer_subrange op1 2 0)
          (integer_subrange crn 3 0) (integer_subrange op2 2 0)
          (integer_subrange crm 3 0) t)) →
        (∀ el, Ps W sX Iw E (DC_CIVAC_SysOpsWrite_aa1291714e4724c8 el
          (integer_subrange op0 1 0) (integer_subrange op1 2 0)
          (integer_subrange crn 3 0) (integer_subrange op2 2 0)
          (integer_subrange crm 3 0) t)) →
        (∀ el, Ps W sX Iw E (DC_CVAP_SysOpsWrite_6979d303ac43aa55 el
          (integer_subrange op0 1 0) (integer_subrange op1 2 0)
          (integer_subrange crn 3 0) (integer_subrange op2 2 0)
          (integer_subrange crm 3 0) t)) →
        (∀ el, Ps W sX Iw E (DC_ZVA_SysOpsWrite_4df78ae16ed9b1bc el
          (integer_subrange op0 1 0) (integer_subrange op1 2 0)
          (integer_subrange crn 3 0) (integer_subrange op2 2 0)
          (integer_subrange crm 3 0) t)) →
        (∀ el, Ps W sX Iw E (IC_IVAU_SysOpsWrite_f40d5c6453a840a5 el
          (integer_subrange op0 1 0) (integer_subrange op1 2 0)
          (integer_subrange crn 3 0) (integer_subrange op2 2 0)
          (integer_subrange crm 3 0) t)) →
        (∀ el, Ps W sX Iw E (DC_CVAU_SysOpsWrite_994be56e554e4f7c el
          (integer_subrange op0 1 0) (integer_subrange op1 2 0)
          (integer_subrange crn 3 0) (integer_subrange op2 2 0)
          (integer_subrange crm 3 0) t)) →
        (∀ el, Ps W sX Iw E (DC_CGVAC_SysOpsWrite_c31db9a0c232aa17 el
          (integer_subrange op0 1 0) (integer_subrange op1 2 0)
          (integer_subrange crn 3 0) (integer_subrange op2 2 0)
          (integer_subrange crm 3 0) t)) →
        (∀ el, Ps W sX Iw E (DC_CIGDVAC_SysOpsWrite_2ef9f271e7e2809f el
          (integer_subrange op0 1 0) (integer_subrange op1 2 0)
          (integer_subrange crn 3 0) (integer_subrange op2 2 0)
          (integer_subrange crm 3 0) t)) →
        (∀ el, Ps W sX Iw E (DC_CGDVADP_SysOpsWrite_8e52ffae1d90dad3 el
          (integer_subrange op0 1 0) (integer_subrange op1 2 0)
          (integer_subrange crn 3 0) (integer_subrange op2 2 0)
          (integer_subrange crm 3 0) t)) →
        (∀ el, Ps W sX Iw E (DC_CGDVAC_SysOpsWrite_ec22b0e1f02114c3 el
          (integer_subrange op0 1 0) (integer_subrange op1 2 0)
          (integer_subrange crn 3 0) (integer_subrange op2 2 0)
          (integer_subrange crm 3 0) t)) →
        (¬ (((((integer_subrange crm 3 0 == 0b0100#4) &&
          (integer_subrange crn 3 0 == 0b0111#4)) &&
          (integer_subrange op0 1 0 == 0b01#2)) &&
          (integer_subrange op1 2 0 == 0b011#3)) &&
          (integer_subrange op2 2 0 == 0b011#3)) = true) →
        (∀ el, Ps W sX Iw E (DC_CGDVAP_SysOpsWrite_341059a5c0ebf49f el
          (integer_subrange op0 1 0) (integer_subrange op1 2 0)
          (integer_subrange crn 3 0) (integer_subrange op2 2 0)
          (integer_subrange crm 3 0) t)) →
        (∀ el, Ps W sX Iw E (DC_CIGVAC_SysOpsWrite_8404661bd642a412 el
          (integer_subrange op0 1 0) (integer_subrange op1 2 0)
          (integer_subrange crn 3 0) (integer_subrange op2 2 0)
          (integer_subrange crm 3 0) t)) →
        (∀ el, Ps W sX Iw E (DC_CGVADP_SysOpsWrite_6e93030bf0a27352 el
          (integer_subrange op0 1 0) (integer_subrange op1 2 0)
          (integer_subrange crn 3 0) (integer_subrange op2 2 0)
          (integer_subrange crm 3 0) t)) →
        (∀ el, Ps W sX Iw E (DC_CGVAP_SysOpsWrite_884677eb0934135e el
          (integer_subrange op0 1 0) (integer_subrange op1 2 0)
          (integer_subrange crn 3 0) (integer_subrange op2 2 0)
          (integer_subrange crm 3 0) t)) →
        (¬ (((((integer_subrange crm 3 0 == 0b0100#4) &&
          (integer_subrange crn 3 0 == 0b0111#4)) &&
          (integer_subrange op0 1 0 == 0b01#2)) &&
          (integer_subrange op1 2 0 == 0b011#3)) &&
          (integer_subrange op2 2 0 == 0b100#3)) = true) →
        Ps W sX Iw E (AArch64_SysInstr op0 op1 crn crm op2 t)

  instrR_step :
    ∀ {W : Footprint} {sX : State} {Iw E : State → Prop},
      (∀ v, ExecInvW W sX v → Iw v) → Trap024OK W sX E → (∀ v, ExecInvW W sX v → E v) →
      _get_SCR_EL3_Type_GCSEn (sX.regs.bank_BitVec_64 Bank_BitVec_64.SCR_EL3) = 0#1 →
      ∀ (op0 op1 crn crm op2 t : Int),
        ((integer_subrange op0 1 0 == 0b01#2 || integer_subrange op0 1 0 == 0b11#2) &&
          (integer_subrange crn 3 0 == 0b1011#4 || integer_subrange crn 3 0 == 0b1111#4)) = false →
        Ps W sX Iw E (AArch64_SysInstrWithResult op0 op1 crn crm op2 t)

end IsaWitness.ModelIface.Step.S3SysCallsSub
