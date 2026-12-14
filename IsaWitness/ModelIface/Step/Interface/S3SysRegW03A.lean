/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Interface.S3DcVa

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Regime IsaWitness.Std.SimdAccess

namespace IsaWitness.ModelIface.Step.S3SysRegW
set_option autoImplicit false

/-- Register-only EL0 context guaranteed by `SysRegDispatchClosedPt357`. -/
structure SysRegWriteCtx (s : State) : Prop where
  el0 : s.regs.PSTATE.EL = EL0
  aarch64 : s.regs.PSTATE.nRW = 0#1
  aa64el0 : featureAt s.regs .FEAT_AA64EL0 = true
  noA32 : noAArch32Above s.regs
  haltedFalse : haltedAt s.regs = false
  noSme : featureAt s.regs .FEAT_SME = false
  noTme : featureAt s.regs .FEAT_TME = false
  noRme : featureAt s.regs .FEAT_RME = false
  noGcs : featureAt s.regs .FEAT_GCS = false
  noPie : featureAt s.regs .FEAT_S1PIE = false
  noPoe : featureAt s.regs .FEAT_S1POE = false
  spmOff : _get_MDSCR_EL1_Type_EnSPM (Register.MDSCR_EL1.get s.regs) = 0#1
  pmuEn : _get_PMUSERENR_EL0_Type_EN (Register.PMUSERENR_EL0.get s.regs) = 0#1
  pmuCr : _get_PMUSERENR_EL0_Type_CR (Register.PMUSERENR_EL0.get s.regs) = 0#1
  pmuEr : _get_PMUSERENR_EL0_Type_ER (Register.PMUSERENR_EL0.get s.regs) = 0#1
  pmuUen : _get_PMUSERENR_EL0_Type_UEN (Register.PMUSERENR_EL0.get s.regs) = 0#1
  pmuIr : _get_PMUSERENR_EL0_Type_IR (Register.PMUSERENR_EL0.get s.regs) = 0#1
  pmuSw : _get_PMUSERENR_EL0_Type_SW (Register.PMUSERENR_EL0.get s.regs) = 0#1
  tdcc : _get_MDSCR_EL1_Type_TDCC (Register.MDSCR_EL1.get s.regs) = 1#1
  cptrEl3Esm : _get_CPTR_EL3_Type_ESM (Register.CPTR_EL3.get s.regs) = 0#1
  scrEl3Pien : _get_SCR_EL3_Type_PIEn (Register.SCR_EL3.get s.regs) = 0#1

/-- Pure register-preserving trap (EL1/EL2 EC=24) or `Error_Undefined` outcome at EL0. -/
def SysRegTrapOrUndef (s : State)
    (r : EStateM.Result (Sail.Error exception) State Unit) : Prop :=
  (∃ u, r = .error (.User (.Error_Undefined ())) u ∧
    u.regs = s.regs ∧ u.mem = s.mem ∧ u.tags = s.tags) ∨
  (∃ u target,
    (target = EL1 ∨ (target = EL2 ∧ SimdAccess.el2At s.regs = true)) ∧
    r = AArch64_SystemAccessTrap target 24 u ∧
    u.regs = s.regs ∧ u.mem = s.mem ∧ u.tags = s.tags)

/-- [F] (D1022/D1031): Step-layer EL0 trap/undef theorems for 132/143 Write0..3 handlers. -/
class Facts03A : Prop where
  PMICFILTR_EL0_SysRegWrite_b4d38d797e58f97d_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (PMICFILTR_EL0_SysRegWrite_b4d38d797e58f97d el op0 op1 CRn op2 CRm t s)
  PMICNTR_EL0_SysRegWrite_3dd1bd64ab0b0553_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (PMICNTR_EL0_SysRegWrite_3dd1bd64ab0b0553 el op0 op1 CRn op2 CRm t s)
  PMOVSCLR_EL0_SysRegWrite_2d0f89aad45ee87e_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (PMOVSCLR_EL0_SysRegWrite_2d0f89aad45ee87e el op0 op1 CRn op2 CRm t s)
  RMR_EL1_SysRegWrite_f5cc0dff5c1c57d6_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (RMR_EL1_SysRegWrite_f5cc0dff5c1c57d6 el op0 op1 CRn op2 CRm t s)
  SPMCNTENSET_EL0_SysRegWrite_104b4f6a92dff98e_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (SPMCNTENSET_EL0_SysRegWrite_104b4f6a92dff98e el op0 op1 CRn op2 CRm t s)
  DSPSR_EL0_SysRegWrite_2829d14e4c67df55_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (DSPSR_EL0_SysRegWrite_2829d14e4c67df55 el op0 op1 CRn op2 CRm t s)
  PMCCFILTR_EL0_SysRegWrite_458a865c1359047a_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (PMCCFILTR_EL0_SysRegWrite_458a865c1359047a el op0 op1 CRn op2 CRm t s)
  PMEVCNTR_EL0_SysRegWrite_02fb1d66fa57255c_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (PMEVCNTR_EL0_SysRegWrite_02fb1d66fa57255c el op0 op1 CRn op2 CRm t s)
  PMEVCNTR_EL0_SysRegWrite_09863871a70add8c_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (PMEVCNTR_EL0_SysRegWrite_09863871a70add8c el op0 op1 CRn op2 CRm t s)
  PMEVCNTR_EL0_SysRegWrite_25e19c40a7659e27_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (PMEVCNTR_EL0_SysRegWrite_25e19c40a7659e27 el op0 op1 CRn op2 CRm t s)
  PMEVCNTR_EL0_SysRegWrite_320d265a2d23e0ba_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (PMEVCNTR_EL0_SysRegWrite_320d265a2d23e0ba el op0 op1 CRn op2 CRm t s)
  PMEVCNTR_EL0_SysRegWrite_728c6036c90b35ce_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (PMEVCNTR_EL0_SysRegWrite_728c6036c90b35ce el op0 op1 CRn op2 CRm t s)
  PMEVCNTR_EL0_SysRegWrite_77c9154118b31c0b_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (PMEVCNTR_EL0_SysRegWrite_77c9154118b31c0b el op0 op1 CRn op2 CRm t s)
  PMEVCNTR_EL0_SysRegWrite_7838a7b85145fa49_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (PMEVCNTR_EL0_SysRegWrite_7838a7b85145fa49 el op0 op1 CRn op2 CRm t s)
  PMEVCNTR_EL0_SysRegWrite_85d1907975c67ab9_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (PMEVCNTR_EL0_SysRegWrite_85d1907975c67ab9 el op0 op1 CRn op2 CRm t s)
  PMEVCNTR_EL0_SysRegWrite_86cfe4162e1d3fcf_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (PMEVCNTR_EL0_SysRegWrite_86cfe4162e1d3fcf el op0 op1 CRn op2 CRm t s)
  PMEVCNTR_EL0_SysRegWrite_87d6d2e24b5727f8_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (PMEVCNTR_EL0_SysRegWrite_87d6d2e24b5727f8 el op0 op1 CRn op2 CRm t s)
  PMEVCNTR_EL0_SysRegWrite_984883ae00534017_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (PMEVCNTR_EL0_SysRegWrite_984883ae00534017 el op0 op1 CRn op2 CRm t s)
  PMEVCNTR_EL0_SysRegWrite_9af53f393498a306_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (PMEVCNTR_EL0_SysRegWrite_9af53f393498a306 el op0 op1 CRn op2 CRm t s)
  PMEVCNTR_EL0_SysRegWrite_9bc9d4832692907c_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (PMEVCNTR_EL0_SysRegWrite_9bc9d4832692907c el op0 op1 CRn op2 CRm t s)
  PMEVCNTR_EL0_SysRegWrite_ae5d8b12796ab9e6_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (PMEVCNTR_EL0_SysRegWrite_ae5d8b12796ab9e6 el op0 op1 CRn op2 CRm t s)
  PMEVCNTR_EL0_SysRegWrite_dd76d9177614ce63_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (PMEVCNTR_EL0_SysRegWrite_dd76d9177614ce63 el op0 op1 CRn op2 CRm t s)
  PMEVCNTR_EL0_SysRegWrite_ff8724b529749d0c_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (PMEVCNTR_EL0_SysRegWrite_ff8724b529749d0c el op0 op1 CRn op2 CRm t s)
  PMSELR_EL0_SysRegWrite_e127f02e29e8e39d_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (PMSELR_EL0_SysRegWrite_e127f02e29e8e39d el op0 op1 CRn op2 CRm t s)
  RMR_EL2_SysRegWrite_fb0b01388c042301_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (RMR_EL2_SysRegWrite_fb0b01388c042301 el op0 op1 CRn op2 CRm t s)
  SPMEVFILT2R_EL0_SysRegWrite_15fbb8b13e7509b3_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (SPMEVFILT2R_EL0_SysRegWrite_15fbb8b13e7509b3 el op0 op1 CRn op2 CRm t s)
  SPMEVFILT2R_EL0_SysRegWrite_229ceb05708f41b3_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (SPMEVFILT2R_EL0_SysRegWrite_229ceb05708f41b3 el op0 op1 CRn op2 CRm t s)
  SPMEVFILT2R_EL0_SysRegWrite_2a7524fd36300597_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (SPMEVFILT2R_EL0_SysRegWrite_2a7524fd36300597 el op0 op1 CRn op2 CRm t s)
  SPMEVFILT2R_EL0_SysRegWrite_2b5e3e8ebfdd2403_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (SPMEVFILT2R_EL0_SysRegWrite_2b5e3e8ebfdd2403 el op0 op1 CRn op2 CRm t s)
  SPMEVFILT2R_EL0_SysRegWrite_3d27f26840346448_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (SPMEVFILT2R_EL0_SysRegWrite_3d27f26840346448 el op0 op1 CRn op2 CRm t s)
  SPMEVFILT2R_EL0_SysRegWrite_3d2d295e35e201a9_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (SPMEVFILT2R_EL0_SysRegWrite_3d2d295e35e201a9 el op0 op1 CRn op2 CRm t s)
  SPMEVFILT2R_EL0_SysRegWrite_4603ea69874f5bc4_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (SPMEVFILT2R_EL0_SysRegWrite_4603ea69874f5bc4 el op0 op1 CRn op2 CRm t s)
  SPMEVFILT2R_EL0_SysRegWrite_50419316a0793567_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (SPMEVFILT2R_EL0_SysRegWrite_50419316a0793567 el op0 op1 CRn op2 CRm t s)
  SPMEVFILT2R_EL0_SysRegWrite_69501ae43204dc12_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (SPMEVFILT2R_EL0_SysRegWrite_69501ae43204dc12 el op0 op1 CRn op2 CRm t s)
  SPMEVFILT2R_EL0_SysRegWrite_7e2235d697a1476e_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (SPMEVFILT2R_EL0_SysRegWrite_7e2235d697a1476e el op0 op1 CRn op2 CRm t s)
  SPMEVFILT2R_EL0_SysRegWrite_a4da6c90289f656a_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (SPMEVFILT2R_EL0_SysRegWrite_a4da6c90289f656a el op0 op1 CRn op2 CRm t s)
  SPMEVFILT2R_EL0_SysRegWrite_b606553f5e3a24b1_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (SPMEVFILT2R_EL0_SysRegWrite_b606553f5e3a24b1 el op0 op1 CRn op2 CRm t s)
  SPMEVFILT2R_EL0_SysRegWrite_cb01e2f00db2e33f_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (SPMEVFILT2R_EL0_SysRegWrite_cb01e2f00db2e33f el op0 op1 CRn op2 CRm t s)
  SPMEVFILT2R_EL0_SysRegWrite_e72797af60944ed4_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (SPMEVFILT2R_EL0_SysRegWrite_e72797af60944ed4 el op0 op1 CRn op2 CRm t s)
  SPMEVFILT2R_EL0_SysRegWrite_f8ad05ef8935cee4_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (SPMEVFILT2R_EL0_SysRegWrite_f8ad05ef8935cee4 el op0 op1 CRn op2 CRm t s)
  SPMEVFILT2R_EL0_SysRegWrite_fc59638a1eed5ceb_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (SPMEVFILT2R_EL0_SysRegWrite_fc59638a1eed5ceb el op0 op1 CRn op2 CRm t s)
  SPMEVFILTR_EL0_SysRegWrite_182705557e8ea81d_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (SPMEVFILTR_EL0_SysRegWrite_182705557e8ea81d el op0 op1 CRn op2 CRm t s)
  SPMEVFILTR_EL0_SysRegWrite_20aefd1cb9d1a5ad_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (SPMEVFILTR_EL0_SysRegWrite_20aefd1cb9d1a5ad el op0 op1 CRn op2 CRm t s)
  SPMEVFILTR_EL0_SysRegWrite_299c129e3abe1407_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (SPMEVFILTR_EL0_SysRegWrite_299c129e3abe1407 el op0 op1 CRn op2 CRm t s)
  SPMEVFILTR_EL0_SysRegWrite_34f238c7595c6e75_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (SPMEVFILTR_EL0_SysRegWrite_34f238c7595c6e75 el op0 op1 CRn op2 CRm t s)
  SPMEVFILTR_EL0_SysRegWrite_437d4622cabaa331_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (SPMEVFILTR_EL0_SysRegWrite_437d4622cabaa331 el op0 op1 CRn op2 CRm t s)
  SPMEVFILTR_EL0_SysRegWrite_63ddc3864e8582ee_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (SPMEVFILTR_EL0_SysRegWrite_63ddc3864e8582ee el op0 op1 CRn op2 CRm t s)
  SPMEVFILTR_EL0_SysRegWrite_6ac937d3ce7c080c_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (SPMEVFILTR_EL0_SysRegWrite_6ac937d3ce7c080c el op0 op1 CRn op2 CRm t s)
  SPMEVFILTR_EL0_SysRegWrite_7801b81c1b7fe92f_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (SPMEVFILTR_EL0_SysRegWrite_7801b81c1b7fe92f el op0 op1 CRn op2 CRm t s)
  SPMEVFILTR_EL0_SysRegWrite_800cff4b7bbd47cd_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (SPMEVFILTR_EL0_SysRegWrite_800cff4b7bbd47cd el op0 op1 CRn op2 CRm t s)
  SPMEVFILTR_EL0_SysRegWrite_88a821bdd88ae64a_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (SPMEVFILTR_EL0_SysRegWrite_88a821bdd88ae64a el op0 op1 CRn op2 CRm t s)
  SPMEVFILTR_EL0_SysRegWrite_c6614df2d5b55f51_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (SPMEVFILTR_EL0_SysRegWrite_c6614df2d5b55f51 el op0 op1 CRn op2 CRm t s)
  SPMEVFILTR_EL0_SysRegWrite_c7152a5fedd83db1_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (SPMEVFILTR_EL0_SysRegWrite_c7152a5fedd83db1 el op0 op1 CRn op2 CRm t s)
  SPMEVFILTR_EL0_SysRegWrite_d5a6ac5fd18a3308_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (SPMEVFILTR_EL0_SysRegWrite_d5a6ac5fd18a3308 el op0 op1 CRn op2 CRm t s)
  SPMEVFILTR_EL0_SysRegWrite_e6a6baf23bbccd94_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (SPMEVFILTR_EL0_SysRegWrite_e6a6baf23bbccd94 el op0 op1 CRn op2 CRm t s)
  SPMEVFILTR_EL0_SysRegWrite_ecb12bf267c7f798_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (SPMEVFILTR_EL0_SysRegWrite_ecb12bf267c7f798 el op0 op1 CRn op2 CRm t s)
  SPMEVFILTR_EL0_SysRegWrite_f1320088845e7cb6_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (SPMEVFILTR_EL0_SysRegWrite_f1320088845e7cb6 el op0 op1 CRn op2 CRm t s)
  CNTFRQ_EL0_SysRegWrite_f59bce36e5e3ca32_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (CNTFRQ_EL0_SysRegWrite_f59bce36e5e3ca32 el op0 op1 CRn op2 CRm t s)
  DLR_EL0_SysRegWrite_7614507cf751cf9d_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (DLR_EL0_SysRegWrite_7614507cf751cf9d el op0 op1 CRn op2 CRm t s)
  PMCCNTR_EL0_SysRegWrite_2c214c15e33f44d3_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (PMCCNTR_EL0_SysRegWrite_2c214c15e33f44d3 el op0 op1 CRn op2 CRm t s)
  PMEVCNTR_EL0_SysRegWrite_006921f0b11f4908_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (PMEVCNTR_EL0_SysRegWrite_006921f0b11f4908 el op0 op1 CRn op2 CRm t s)
  PMEVCNTR_EL0_SysRegWrite_1ce549036f40439b_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (PMEVCNTR_EL0_SysRegWrite_1ce549036f40439b el op0 op1 CRn op2 CRm t s)
  PMEVCNTR_EL0_SysRegWrite_28428b7f8542a82a_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (PMEVCNTR_EL0_SysRegWrite_28428b7f8542a82a el op0 op1 CRn op2 CRm t s)
  PMEVCNTR_EL0_SysRegWrite_3e724035ba50ef26_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (PMEVCNTR_EL0_SysRegWrite_3e724035ba50ef26 el op0 op1 CRn op2 CRm t s)
  PMEVCNTR_EL0_SysRegWrite_46fa59434268506b_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (PMEVCNTR_EL0_SysRegWrite_46fa59434268506b el op0 op1 CRn op2 CRm t s)
  PMEVCNTR_EL0_SysRegWrite_5857ee61524b9c75_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (PMEVCNTR_EL0_SysRegWrite_5857ee61524b9c75 el op0 op1 CRn op2 CRm t s)
  PMEVCNTR_EL0_SysRegWrite_603c37a04504b19f_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (PMEVCNTR_EL0_SysRegWrite_603c37a04504b19f el op0 op1 CRn op2 CRm t s)
  PMEVCNTR_EL0_SysRegWrite_6fa8164f702c143b_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (PMEVCNTR_EL0_SysRegWrite_6fa8164f702c143b el op0 op1 CRn op2 CRm t s)
  PMEVCNTR_EL0_SysRegWrite_9232da1ea5d3e3e4_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (PMEVCNTR_EL0_SysRegWrite_9232da1ea5d3e3e4 el op0 op1 CRn op2 CRm t s)
  PMEVCNTR_EL0_SysRegWrite_934ceed712a1fe87_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (PMEVCNTR_EL0_SysRegWrite_934ceed712a1fe87 el op0 op1 CRn op2 CRm t s)
  PMEVCNTR_EL0_SysRegWrite_97e51861c983d469_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (PMEVCNTR_EL0_SysRegWrite_97e51861c983d469 el op0 op1 CRn op2 CRm t s)
  PMEVCNTR_EL0_SysRegWrite_a6565ec15f45df72_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (PMEVCNTR_EL0_SysRegWrite_a6565ec15f45df72 el op0 op1 CRn op2 CRm t s)
  PMEVCNTR_EL0_SysRegWrite_a6cb14c3d935c495_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (PMEVCNTR_EL0_SysRegWrite_a6cb14c3d935c495 el op0 op1 CRn op2 CRm t s)
  PMEVCNTR_EL0_SysRegWrite_d19f1d744e0cb4cf_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (PMEVCNTR_EL0_SysRegWrite_d19f1d744e0cb4cf el op0 op1 CRn op2 CRm t s)
  PMEVCNTR_EL0_SysRegWrite_f3ccdb6f88982dfd_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (PMEVCNTR_EL0_SysRegWrite_f3ccdb6f88982dfd el op0 op1 CRn op2 CRm t s)
  PMOVSSET_EL0_SysRegWrite_669267b3fe0a189b_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (PMOVSSET_EL0_SysRegWrite_669267b3fe0a189b el op0 op1 CRn op2 CRm t s)
  SPMCNTENCLR_EL0_SysRegWrite_e212b08cd78070bd_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (SPMCNTENCLR_EL0_SysRegWrite_e212b08cd78070bd el op0 op1 CRn op2 CRm t s)
  SPMEVTYPER_EL0_SysRegWrite_098b2f43a6b02fc6_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (SPMEVTYPER_EL0_SysRegWrite_098b2f43a6b02fc6 el op0 op1 CRn op2 CRm t s)
  SPMEVTYPER_EL0_SysRegWrite_2378547a2e24476f_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (SPMEVTYPER_EL0_SysRegWrite_2378547a2e24476f el op0 op1 CRn op2 CRm t s)
  SPMEVTYPER_EL0_SysRegWrite_4393696836cb717a_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (SPMEVTYPER_EL0_SysRegWrite_4393696836cb717a el op0 op1 CRn op2 CRm t s)
  SPMEVTYPER_EL0_SysRegWrite_46f7fc9c89e9ac28_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (SPMEVTYPER_EL0_SysRegWrite_46f7fc9c89e9ac28 el op0 op1 CRn op2 CRm t s)
  SPMEVTYPER_EL0_SysRegWrite_4cd57f5297b70cc6_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (SPMEVTYPER_EL0_SysRegWrite_4cd57f5297b70cc6 el op0 op1 CRn op2 CRm t s)
  SPMEVTYPER_EL0_SysRegWrite_5025c58a115fd550_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (SPMEVTYPER_EL0_SysRegWrite_5025c58a115fd550 el op0 op1 CRn op2 CRm t s)
  SPMEVTYPER_EL0_SysRegWrite_7dce83dc121838ba_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (SPMEVTYPER_EL0_SysRegWrite_7dce83dc121838ba el op0 op1 CRn op2 CRm t s)
  SPMEVTYPER_EL0_SysRegWrite_91f23b951f61a56d_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (SPMEVTYPER_EL0_SysRegWrite_91f23b951f61a56d el op0 op1 CRn op2 CRm t s)
  SPMEVTYPER_EL0_SysRegWrite_93c3d2ea6e6e387c_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (SPMEVTYPER_EL0_SysRegWrite_93c3d2ea6e6e387c el op0 op1 CRn op2 CRm t s)
  SPMEVTYPER_EL0_SysRegWrite_99f1a4973d26a8c2_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (SPMEVTYPER_EL0_SysRegWrite_99f1a4973d26a8c2 el op0 op1 CRn op2 CRm t s)
  SPMEVTYPER_EL0_SysRegWrite_ccaf15f0e189ded0_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (SPMEVTYPER_EL0_SysRegWrite_ccaf15f0e189ded0 el op0 op1 CRn op2 CRm t s)
  SPMEVTYPER_EL0_SysRegWrite_d04d1aa656252a7a_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (SPMEVTYPER_EL0_SysRegWrite_d04d1aa656252a7a el op0 op1 CRn op2 CRm t s)
  SPMEVTYPER_EL0_SysRegWrite_dbe2b870ee80c8aa_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (SPMEVTYPER_EL0_SysRegWrite_dbe2b870ee80c8aa el op0 op1 CRn op2 CRm t s)
  SPMEVTYPER_EL0_SysRegWrite_df46bde4a98df889_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (SPMEVTYPER_EL0_SysRegWrite_df46bde4a98df889 el op0 op1 CRn op2 CRm t s)
  SPMEVTYPER_EL0_SysRegWrite_f79086ccec170944_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (SPMEVTYPER_EL0_SysRegWrite_f79086ccec170944 el op0 op1 CRn op2 CRm t s)
  SPMEVTYPER_EL0_SysRegWrite_f9120e686bac1284_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (SPMEVTYPER_EL0_SysRegWrite_f9120e686bac1284 el op0 op1 CRn op2 CRm t s)
  SPMOVSSET_EL0_SysRegWrite_2a7560d8e9955a98_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (SPMOVSSET_EL0_SysRegWrite_2a7560d8e9955a98 el op0 op1 CRn op2 CRm t s)
  DBGDTRTX_EL0_SysRegWrite_b44ad1253b524254_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (DBGDTRTX_EL0_SysRegWrite_b44ad1253b524254 el op0 op1 CRn op2 CRm t s)
  PMCNTENSET_EL0_SysRegWrite_7f2b4f82117ad581_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (PMCNTENSET_EL0_SysRegWrite_7f2b4f82117ad581 el op0 op1 CRn op2 CRm t s)
  PMEVTYPER_EL0_SysRegWrite_085f9c623183c27e_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (PMEVTYPER_EL0_SysRegWrite_085f9c623183c27e el op0 op1 CRn op2 CRm t s)
  PMEVTYPER_EL0_SysRegWrite_103d29a45c9a97d5_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (PMEVTYPER_EL0_SysRegWrite_103d29a45c9a97d5 el op0 op1 CRn op2 CRm t s)
  PMEVTYPER_EL0_SysRegWrite_1fbed854e7b6ea60_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (PMEVTYPER_EL0_SysRegWrite_1fbed854e7b6ea60 el op0 op1 CRn op2 CRm t s)
  PMEVTYPER_EL0_SysRegWrite_22af59188966bea5_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (PMEVTYPER_EL0_SysRegWrite_22af59188966bea5 el op0 op1 CRn op2 CRm t s)
  PMEVTYPER_EL0_SysRegWrite_23d83a8d84cf4328_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (PMEVTYPER_EL0_SysRegWrite_23d83a8d84cf4328 el op0 op1 CRn op2 CRm t s)
  PMEVTYPER_EL0_SysRegWrite_29f48446776d7ca1_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (PMEVTYPER_EL0_SysRegWrite_29f48446776d7ca1 el op0 op1 CRn op2 CRm t s)
  PMEVTYPER_EL0_SysRegWrite_30d204a558c459d3_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (PMEVTYPER_EL0_SysRegWrite_30d204a558c459d3 el op0 op1 CRn op2 CRm t s)
  PMEVTYPER_EL0_SysRegWrite_3665adeaa18329a1_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (PMEVTYPER_EL0_SysRegWrite_3665adeaa18329a1 el op0 op1 CRn op2 CRm t s)
  PMEVTYPER_EL0_SysRegWrite_3e371a7e242c16d1_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (PMEVTYPER_EL0_SysRegWrite_3e371a7e242c16d1 el op0 op1 CRn op2 CRm t s)
  PMEVTYPER_EL0_SysRegWrite_4512e22da5c9c652_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (PMEVTYPER_EL0_SysRegWrite_4512e22da5c9c652 el op0 op1 CRn op2 CRm t s)
  PMEVTYPER_EL0_SysRegWrite_4a98a0a209c3826c_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (PMEVTYPER_EL0_SysRegWrite_4a98a0a209c3826c el op0 op1 CRn op2 CRm t s)
  PMEVTYPER_EL0_SysRegWrite_4f241cdbcd0057d7_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (PMEVTYPER_EL0_SysRegWrite_4f241cdbcd0057d7 el op0 op1 CRn op2 CRm t s)
  PMEVTYPER_EL0_SysRegWrite_544bb3207feb251f_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (PMEVTYPER_EL0_SysRegWrite_544bb3207feb251f el op0 op1 CRn op2 CRm t s)
  PMEVTYPER_EL0_SysRegWrite_73822ad328f88229_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (PMEVTYPER_EL0_SysRegWrite_73822ad328f88229 el op0 op1 CRn op2 CRm t s)
  PMEVTYPER_EL0_SysRegWrite_83e6f39262ce431e_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (PMEVTYPER_EL0_SysRegWrite_83e6f39262ce431e el op0 op1 CRn op2 CRm t s)
  PMEVTYPER_EL0_SysRegWrite_91074e3d22d815e7_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (PMEVTYPER_EL0_SysRegWrite_91074e3d22d815e7 el op0 op1 CRn op2 CRm t s)
  PMEVTYPER_EL0_SysRegWrite_983325f763a0f9db_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (PMEVTYPER_EL0_SysRegWrite_983325f763a0f9db el op0 op1 CRn op2 CRm t s)
  PMEVTYPER_EL0_SysRegWrite_99f3a73b00c28141_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (PMEVTYPER_EL0_SysRegWrite_99f3a73b00c28141 el op0 op1 CRn op2 CRm t s)
  PMEVTYPER_EL0_SysRegWrite_9ca8351299928290_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (PMEVTYPER_EL0_SysRegWrite_9ca8351299928290 el op0 op1 CRn op2 CRm t s)
  PMEVTYPER_EL0_SysRegWrite_bd30e84b2c72691b_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (PMEVTYPER_EL0_SysRegWrite_bd30e84b2c72691b el op0 op1 CRn op2 CRm t s)
  PMEVTYPER_EL0_SysRegWrite_bee5b17c9678351b_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (PMEVTYPER_EL0_SysRegWrite_bee5b17c9678351b el op0 op1 CRn op2 CRm t s)
  PMEVTYPER_EL0_SysRegWrite_c1033a183cde77b2_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (PMEVTYPER_EL0_SysRegWrite_c1033a183cde77b2 el op0 op1 CRn op2 CRm t s)
  PMEVTYPER_EL0_SysRegWrite_c66160ca506190dd_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (PMEVTYPER_EL0_SysRegWrite_c66160ca506190dd el op0 op1 CRn op2 CRm t s)
  PMEVTYPER_EL0_SysRegWrite_cac95f0b279e6d98_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (PMEVTYPER_EL0_SysRegWrite_cac95f0b279e6d98 el op0 op1 CRn op2 CRm t s)
  PMEVTYPER_EL0_SysRegWrite_cc8c66aa3d716152_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (PMEVTYPER_EL0_SysRegWrite_cc8c66aa3d716152 el op0 op1 CRn op2 CRm t s)
  PMEVTYPER_EL0_SysRegWrite_d6920d44b4c15575_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (PMEVTYPER_EL0_SysRegWrite_d6920d44b4c15575 el op0 op1 CRn op2 CRm t s)
  PMEVTYPER_EL0_SysRegWrite_de0f20dc7b83e1f6_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (PMEVTYPER_EL0_SysRegWrite_de0f20dc7b83e1f6 el op0 op1 CRn op2 CRm t s)
  PMEVTYPER_EL0_SysRegWrite_e54118d0bf5532f2_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (PMEVTYPER_EL0_SysRegWrite_e54118d0bf5532f2 el op0 op1 CRn op2 CRm t s)
  PMEVTYPER_EL0_SysRegWrite_ec14374b532998b3_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (PMEVTYPER_EL0_SysRegWrite_ec14374b532998b3 el op0 op1 CRn op2 CRm t s)
  PMEVTYPER_EL0_SysRegWrite_f69d469ebde727ad_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (PMEVTYPER_EL0_SysRegWrite_f69d469ebde727ad el op0 op1 CRn op2 CRm t s)
  PMEVTYPER_EL0_SysRegWrite_f759ab24c365c88f_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (PMEVTYPER_EL0_SysRegWrite_f759ab24c365c88f el op0 op1 CRn op2 CRm t s)
  PMSWINC_EL0_SysRegWrite_47242e8bf7a2ab9a_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (PMSWINC_EL0_SysRegWrite_47242e8bf7a2ab9a el op0 op1 CRn op2 CRm t s)
  PMXEVTYPER_EL0_SysRegWrite_1b2a1f5e5253d48b_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (PMXEVTYPER_EL0_SysRegWrite_1b2a1f5e5253d48b el op0 op1 CRn op2 CRm t s)
  PMZR_EL0_SysRegWrite_f0787cf317b2b469_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (PMZR_EL0_SysRegWrite_f0787cf317b2b469 el op0 op1 CRn op2 CRm t s)
  SPMCR_EL0_SysRegWrite_869f53f4a7621978_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (SPMCR_EL0_SysRegWrite_869f53f4a7621978 el op0 op1 CRn op2 CRm t s)
  SPMOVSCLR_EL0_SysRegWrite_631efaee847d8a50_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s →
      SysRegTrapOrUndef s
        (SPMOVSCLR_EL0_SysRegWrite_631efaee847d8a50 el op0 op1 CRn op2 CRm t s)

end IsaWitness.ModelIface.Step.S3SysRegW
