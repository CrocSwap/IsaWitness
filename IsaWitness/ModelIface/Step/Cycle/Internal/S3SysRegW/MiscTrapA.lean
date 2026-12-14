/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.S3SysRegW.Kit

@[expose] public noncomputable section
open ArmFull.Functions IsaWitness.Std

namespace IsaWitness.ModelIface.Step.S3SysRegW
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [IsaWitness.ModelIface.Step.StepFacts]

theorem PMICFILTR_EL0_SysRegWrite_b4d38d797e58f97d_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (PMICFILTR_EL0_SysRegWrite_b4d38d797e58f97d el op0 op1 CRn op2 CRm t s) := by
  unfold PMICFILTR_EL0_SysRegWrite_b4d38d797e58f97d
  sysreg_trap_tac h

theorem PMICNTR_EL0_SysRegWrite_3dd1bd64ab0b0553_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (PMICNTR_EL0_SysRegWrite_3dd1bd64ab0b0553 el op0 op1 CRn op2 CRm t s) := by
  unfold PMICNTR_EL0_SysRegWrite_3dd1bd64ab0b0553
  sysreg_trap_tac h

theorem PMOVSCLR_EL0_SysRegWrite_2d0f89aad45ee87e_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (PMOVSCLR_EL0_SysRegWrite_2d0f89aad45ee87e el op0 op1 CRn op2 CRm t s) := by
  unfold PMOVSCLR_EL0_SysRegWrite_2d0f89aad45ee87e
  sysreg_trap_tac h

theorem RMR_EL1_SysRegWrite_f5cc0dff5c1c57d6_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (RMR_EL1_SysRegWrite_f5cc0dff5c1c57d6 el op0 op1 CRn op2 CRm t s) := by
  unfold RMR_EL1_SysRegWrite_f5cc0dff5c1c57d6
  sysreg_trap_tac h

theorem SPMCNTENSET_EL0_SysRegWrite_104b4f6a92dff98e_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (SPMCNTENSET_EL0_SysRegWrite_104b4f6a92dff98e el op0 op1 CRn op2 CRm t s) := by
  unfold SPMCNTENSET_EL0_SysRegWrite_104b4f6a92dff98e
  sysreg_trap_tac h

theorem DSPSR_EL0_SysRegWrite_2829d14e4c67df55_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (DSPSR_EL0_SysRegWrite_2829d14e4c67df55 el op0 op1 CRn op2 CRm t s) := by
  unfold DSPSR_EL0_SysRegWrite_2829d14e4c67df55
  sysreg_trap_tac h

theorem PMCCFILTR_EL0_SysRegWrite_458a865c1359047a_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (PMCCFILTR_EL0_SysRegWrite_458a865c1359047a el op0 op1 CRn op2 CRm t s) := by
  unfold PMCCFILTR_EL0_SysRegWrite_458a865c1359047a
  sysreg_trap_tac h

theorem PMSELR_EL0_SysRegWrite_e127f02e29e8e39d_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (PMSELR_EL0_SysRegWrite_e127f02e29e8e39d el op0 op1 CRn op2 CRm t s) := by
  unfold PMSELR_EL0_SysRegWrite_e127f02e29e8e39d
  sysreg_trap_tac h

theorem RMR_EL2_SysRegWrite_fb0b01388c042301_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (RMR_EL2_SysRegWrite_fb0b01388c042301 el op0 op1 CRn op2 CRm t s) := by
  unfold RMR_EL2_SysRegWrite_fb0b01388c042301
  sysreg_trap_tac h

theorem CNTFRQ_EL0_SysRegWrite_f59bce36e5e3ca32_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (CNTFRQ_EL0_SysRegWrite_f59bce36e5e3ca32 el op0 op1 CRn op2 CRm t s) := by
  unfold CNTFRQ_EL0_SysRegWrite_f59bce36e5e3ca32
  sysreg_trap_tac h

theorem DLR_EL0_SysRegWrite_7614507cf751cf9d_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (DLR_EL0_SysRegWrite_7614507cf751cf9d el op0 op1 CRn op2 CRm t s) := by
  unfold DLR_EL0_SysRegWrite_7614507cf751cf9d
  sysreg_trap_tac h

end IsaWitness.ModelIface.Step.S3SysRegW
