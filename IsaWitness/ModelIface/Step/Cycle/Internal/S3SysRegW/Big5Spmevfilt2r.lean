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

theorem SPMEVFILT2R_EL0_SysRegWrite_15fbb8b13e7509b3_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (SPMEVFILT2R_EL0_SysRegWrite_15fbb8b13e7509b3 el op0 op1 CRn op2 CRm t s) := by
  unfold SPMEVFILT2R_EL0_SysRegWrite_15fbb8b13e7509b3
  sysreg_trap_tac h

theorem SPMEVFILT2R_EL0_SysRegWrite_229ceb05708f41b3_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (SPMEVFILT2R_EL0_SysRegWrite_229ceb05708f41b3 el op0 op1 CRn op2 CRm t s) := by
  unfold SPMEVFILT2R_EL0_SysRegWrite_229ceb05708f41b3
  sysreg_trap_tac h

theorem SPMEVFILT2R_EL0_SysRegWrite_2a7524fd36300597_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (SPMEVFILT2R_EL0_SysRegWrite_2a7524fd36300597 el op0 op1 CRn op2 CRm t s) := by
  unfold SPMEVFILT2R_EL0_SysRegWrite_2a7524fd36300597
  sysreg_trap_tac h

theorem SPMEVFILT2R_EL0_SysRegWrite_2b5e3e8ebfdd2403_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (SPMEVFILT2R_EL0_SysRegWrite_2b5e3e8ebfdd2403 el op0 op1 CRn op2 CRm t s) := by
  unfold SPMEVFILT2R_EL0_SysRegWrite_2b5e3e8ebfdd2403
  sysreg_trap_tac h

theorem SPMEVFILT2R_EL0_SysRegWrite_3d27f26840346448_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (SPMEVFILT2R_EL0_SysRegWrite_3d27f26840346448 el op0 op1 CRn op2 CRm t s) := by
  unfold SPMEVFILT2R_EL0_SysRegWrite_3d27f26840346448
  sysreg_trap_tac h

theorem SPMEVFILT2R_EL0_SysRegWrite_3d2d295e35e201a9_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (SPMEVFILT2R_EL0_SysRegWrite_3d2d295e35e201a9 el op0 op1 CRn op2 CRm t s) := by
  unfold SPMEVFILT2R_EL0_SysRegWrite_3d2d295e35e201a9
  sysreg_trap_tac h

theorem SPMEVFILT2R_EL0_SysRegWrite_4603ea69874f5bc4_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (SPMEVFILT2R_EL0_SysRegWrite_4603ea69874f5bc4 el op0 op1 CRn op2 CRm t s) := by
  unfold SPMEVFILT2R_EL0_SysRegWrite_4603ea69874f5bc4
  sysreg_trap_tac h

theorem SPMEVFILT2R_EL0_SysRegWrite_50419316a0793567_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (SPMEVFILT2R_EL0_SysRegWrite_50419316a0793567 el op0 op1 CRn op2 CRm t s) := by
  unfold SPMEVFILT2R_EL0_SysRegWrite_50419316a0793567
  sysreg_trap_tac h

theorem SPMEVFILT2R_EL0_SysRegWrite_69501ae43204dc12_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (SPMEVFILT2R_EL0_SysRegWrite_69501ae43204dc12 el op0 op1 CRn op2 CRm t s) := by
  unfold SPMEVFILT2R_EL0_SysRegWrite_69501ae43204dc12
  sysreg_trap_tac h

theorem SPMEVFILT2R_EL0_SysRegWrite_7e2235d697a1476e_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (SPMEVFILT2R_EL0_SysRegWrite_7e2235d697a1476e el op0 op1 CRn op2 CRm t s) := by
  unfold SPMEVFILT2R_EL0_SysRegWrite_7e2235d697a1476e
  sysreg_trap_tac h

theorem SPMEVFILT2R_EL0_SysRegWrite_a4da6c90289f656a_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (SPMEVFILT2R_EL0_SysRegWrite_a4da6c90289f656a el op0 op1 CRn op2 CRm t s) := by
  unfold SPMEVFILT2R_EL0_SysRegWrite_a4da6c90289f656a
  sysreg_trap_tac h

theorem SPMEVFILT2R_EL0_SysRegWrite_b606553f5e3a24b1_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (SPMEVFILT2R_EL0_SysRegWrite_b606553f5e3a24b1 el op0 op1 CRn op2 CRm t s) := by
  unfold SPMEVFILT2R_EL0_SysRegWrite_b606553f5e3a24b1
  sysreg_trap_tac h

theorem SPMEVFILT2R_EL0_SysRegWrite_cb01e2f00db2e33f_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (SPMEVFILT2R_EL0_SysRegWrite_cb01e2f00db2e33f el op0 op1 CRn op2 CRm t s) := by
  unfold SPMEVFILT2R_EL0_SysRegWrite_cb01e2f00db2e33f
  sysreg_trap_tac h

theorem SPMEVFILT2R_EL0_SysRegWrite_e72797af60944ed4_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (SPMEVFILT2R_EL0_SysRegWrite_e72797af60944ed4 el op0 op1 CRn op2 CRm t s) := by
  unfold SPMEVFILT2R_EL0_SysRegWrite_e72797af60944ed4
  sysreg_trap_tac h

theorem SPMEVFILT2R_EL0_SysRegWrite_f8ad05ef8935cee4_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (SPMEVFILT2R_EL0_SysRegWrite_f8ad05ef8935cee4 el op0 op1 CRn op2 CRm t s) := by
  unfold SPMEVFILT2R_EL0_SysRegWrite_f8ad05ef8935cee4
  sysreg_trap_tac h

theorem SPMEVFILT2R_EL0_SysRegWrite_fc59638a1eed5ceb_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (SPMEVFILT2R_EL0_SysRegWrite_fc59638a1eed5ceb el op0 op1 CRn op2 CRm t s) := by
  unfold SPMEVFILT2R_EL0_SysRegWrite_fc59638a1eed5ceb
  sysreg_trap_tac h

end IsaWitness.ModelIface.Step.S3SysRegW
