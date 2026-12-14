/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Interface.S3DcVa
public import IsaWitness.ModelIface.Step.Interface.S3SysRegW03A

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.Exception.Iesb IsaWitness.Std.Regime
open IsaWitness.Std.Kit.Core.ObservationFrame
open IsaWitness.ModelIface.Step.S3DcVa
open IsaWitness.ModelIface.Step.S3SysRegW

namespace IsaWitness.ModelIface.Step.S3SysRegDispatch
set_option autoImplicit false

/-- Trap handler premise for `AArch64_SystemAccessTrap` with `ec ∈ {0, 7, 24, 25, 29}`
to EL1, EL2 (when `el2At sX.regs = true`), or EL3. -/
abbrev TrapAllOK (W : Footprint) (sX : State) (E : State → Prop) : Prop :=
  ∀ (target : BitVec 2) (ec : Int),
    (target = EL1 ∨ (target = EL2 ∧ SimdAccess.el2At sX.regs = true) ∨ target = EL3) →
    (ec = 0 ∨ ec = 7 ∨ ec = 24 ∨ ec = 25 ∨ ec = 29) →
    ∀ u, ExecInvW W sX u →
      ∃ final, AArch64_SystemAccessTrap target ec u =
        .error (.User (.Error_ExceptionTaken ())) final ∧ E final

/-- Bundled register invariants for `sysRegRead_step` / `sysRegWrite_step`. -/
structure DispatchInvs (W : Footprint) (sX : State) : Prop where
  spmOff : ∀ u, ExecInvW W sX u →
    _get_MDSCR_EL1_Type_EnSPM (Register.MDSCR_EL1.get u.regs) = 0#1
  pmuSwOff : ∀ u, ExecInvW W sX u →
    _get_PMUSERENR_EL0_Type_SW (Register.PMUSERENR_EL0.get u.regs) = 0#1
  pmuUserOff : ∀ u, ExecInvW W sX u →
    Register.PMUSERENR_EL0.get u.regs &&& 61#64 = 0#64
  noPie : featureAt sX.regs .FEAT_S1PIE = false
  noPoe : featureAt sX.regs .FEAT_S1POE = false
  tdccSX : BitVec.extractLsb' 12 1 (Register.MDSCR_EL1.get sX.regs) = 1#1
  hd : ∀ u, ExecInvW W sX u → DebugResourcesWellFormed u.regs
  haltedFalse : ∀ u, ExecInvW W sX u → haltedAt u.regs = false
  hel3 : ∀ u, ExecInvW W sX u → haveEL u.regs EL3 = true
  htdcc : ∀ u, ExecInvW W sX u →
    BitVec.extractLsb' 12 1 (Register.MDSCR_EL1.get u.regs) = 1#1
  hcptrEsm : ∀ u, ExecInvW W sX u →
    _get_CPTR_EL3_Type_ESM (Register.CPTR_EL3.get u.regs) = 0#1
  hscrPien : ∀ u, ExecInvW W sX u →
    _get_SCR_EL3_Type_PIEn (Register.SCR_EL3.get u.regs) = 0#1
  hpien : _get_SCR_EL3_Type_PIEn (Register.SCR_EL3.get sX.regs) = 0#1
  hnoPieU : ∀ u, ExecInvW W sX u → featureAt u.regs .FEAT_S1PIE = false
  hnoPoeU : ∀ u, ExecInvW W sX u → featureAt u.regs .FEAT_S1POE = false

/-- [F] (D1058): Step-layer dispatchers for `Cycle.Proof.S3V2.SysRegDispatchClosedPt357`. -/
class Facts : Prop where
  sysTrap12_receipt :
    ∀ (_ : EdscrPreserved12)
      {W : Footprint} {sX u : State} (_ : ExecInvW W sX u) (target : BitVec 2) (ec : Int)
      (_ : ec = 0 ∨ ec = 7 ∨ ec = 24 ∨ ec = 25 ∨ ec = 29)
      (_ : target = 1#2 ∨ (target = 2#2 ∧ SimdAccess.el2At sX.regs = true)),
      ∃ final mid rec,
        AArch64_SystemAccessTrap target ec u =
          .error (.User (.Error_ExceptionTaken ())) final ∧
        Exception.reportsFar rec.exceptype = false ∧
        final.regs.PSTATE.EL = target ∧
        mid.regs = u.regs ∧ mid.mem = u.mem ∧ mid.tags = u.tags ∧
        Receipt entrySub target rec u.regs._PC 0 mid final ∧
        final.regs.bank_BitVec_32 ._EDSCR = u.regs.bank_BitVec_32 ._EDSCR

  sysTrap3_receipt :
    ∀ {W : Footprint} {sX u : State} (_ : ExecInvW W sX u) (ec : Int)
      (_ : ec = 0 ∨ ec = 7 ∨ ec = 24 ∨ ec = 25 ∨ ec = 29)
      (_ : haveEL sX.regs EL3 = true),
      ∃ final mid rec,
        AArch64_SystemAccessTrap 3#2 ec u =
          .error (.User (.Error_ExceptionTaken ())) final ∧
        Exception.reportsFar rec.exceptype = false ∧
        mid.regs = u.regs ∧ mid.mem = u.mem ∧ mid.tags = u.tags ∧
        Receipt entrySub 3#2 rec u.regs._PC 0 mid final ∧
        Register._EDSCR.get final.regs = Register._EDSCR.get u.regs

  sysRegRead_step :
    ∀ {W : Footprint} {sX : State} {E : State → Prop},
      TrapAllOK W sX E → DispatchInvs W sX →
      ∀ (op0 op1 crn crm op2 t : Int), (0 ≤ t ∧ t ≤ 31) →
        ((0 ≤ op0 ∧ op0 ≤ 3) ∧ (0 ≤ op1 ∧ op1 ≤ 7) ∧
          (0 ≤ crn ∧ crn ≤ 15) ∧ (0 ≤ crm ∧ crm ≤ 15) ∧ (0 ≤ op2 ∧ op2 ≤ 7)) →
        ¬ ((op0 = 1 ∨ op0 = 3) ∧ (crn = 11 ∨ crn = 15)) →
        ¬ (op0 = 3 ∧ op1 = 3 ∧ crn = 9 ∧ crm = 13 ∧ op2 = 2) →
        ∀ s, ExecInvW W sX s →
          StepOK (ExecW sX) (ExecW sX) E (AArch64_SysRegRead op0 op1 crn crm op2 t s)

  sysRegWrite_step :
    ∀ {W : Footprint} {sX : State} {E : State → Prop},
      TrapAllOK W sX E → DispatchInvs W sX →
      ∀ (op0 op1 crn crm op2 t : Int), (0 ≤ t ∧ t ≤ 31) →
        ((0 ≤ op0 ∧ op0 ≤ 3) ∧ (0 ≤ op1 ∧ op1 ≤ 7) ∧
          (0 ≤ crn ∧ crn ≤ 15) ∧ (0 ≤ crm ∧ crm ≤ 15) ∧ (0 ≤ op2 ∧ op2 ≤ 7)) →
        ¬ ((op0 = 1 ∨ op0 = 3) ∧ (crn = 11 ∨ crn = 15)) →
        (¬ (op0 = 3 ∧ op1 = 3 ∧ ((crn = 9 ∧ ((crm = 12 ∧ 0 ≤ op2 ∧ op2 ≤ 3) ∨
              (crm = 14 ∧ op2 = 3) ∨ (crm = 13 ∧ (op2 = 1 ∨ op2 = 2)))) ∨
            (crn = 14 ∧ 8 ≤ crm ∧ crm ≤ 15))) ∧
          ¬ (op0 = 3 ∧ op1 = 0 ∧ crn = 9 ∧ crm = 14 ∧ (op2 = 1 ∨ op2 = 2))) →
        ¬ (op0 = 2 ∧ op1 = 0 ∧ (crn = 0 ∧ op2 = 5 ∨ crn = 7 ∧ op2 = 6 ∧ (crm = 8 ∨ crm = 9))) →
        ¬ (op0 = 3 ∧ crn = 12 ∧ ((op1 = 0 ∧ crm = 8 ∧ op2 = 3) ∨
          (op1 = 0 ∧ crm = 12 ∧ (op2 = 3 ∨ op2 = 4)) ∨ (op1 = 6 ∧ crm = 12 ∧ op2 = 4))) →
        ∀ s, ExecInvW W sX s →
          StepOK (ExecW sX) (ExecW sX) E (AArch64_SysRegWrite op0 op1 crn crm op2 t s)

end IsaWitness.ModelIface.Step.S3SysRegDispatch
