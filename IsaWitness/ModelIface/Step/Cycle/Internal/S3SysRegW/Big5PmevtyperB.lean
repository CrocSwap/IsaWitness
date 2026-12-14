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

theorem PMEVTYPER_EL0_SysRegWrite_983325f763a0f9db_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (PMEVTYPER_EL0_SysRegWrite_983325f763a0f9db el op0 op1 CRn op2 CRm t s) := by
  unfold PMEVTYPER_EL0_SysRegWrite_983325f763a0f9db
  sysreg_trap_tac h

theorem PMEVTYPER_EL0_SysRegWrite_99f3a73b00c28141_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (PMEVTYPER_EL0_SysRegWrite_99f3a73b00c28141 el op0 op1 CRn op2 CRm t s) := by
  unfold PMEVTYPER_EL0_SysRegWrite_99f3a73b00c28141
  sysreg_trap_tac h

theorem PMEVTYPER_EL0_SysRegWrite_9ca8351299928290_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (PMEVTYPER_EL0_SysRegWrite_9ca8351299928290 el op0 op1 CRn op2 CRm t s) := by
  unfold PMEVTYPER_EL0_SysRegWrite_9ca8351299928290
  sysreg_trap_tac h

theorem PMEVTYPER_EL0_SysRegWrite_bd30e84b2c72691b_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (PMEVTYPER_EL0_SysRegWrite_bd30e84b2c72691b el op0 op1 CRn op2 CRm t s) := by
  unfold PMEVTYPER_EL0_SysRegWrite_bd30e84b2c72691b
  sysreg_trap_tac h

theorem PMEVTYPER_EL0_SysRegWrite_bee5b17c9678351b_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (PMEVTYPER_EL0_SysRegWrite_bee5b17c9678351b el op0 op1 CRn op2 CRm t s) := by
  unfold PMEVTYPER_EL0_SysRegWrite_bee5b17c9678351b
  sysreg_trap_tac h

theorem PMEVTYPER_EL0_SysRegWrite_c1033a183cde77b2_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (PMEVTYPER_EL0_SysRegWrite_c1033a183cde77b2 el op0 op1 CRn op2 CRm t s) := by
  unfold PMEVTYPER_EL0_SysRegWrite_c1033a183cde77b2
  sysreg_trap_tac h

theorem PMEVTYPER_EL0_SysRegWrite_c66160ca506190dd_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (PMEVTYPER_EL0_SysRegWrite_c66160ca506190dd el op0 op1 CRn op2 CRm t s) := by
  unfold PMEVTYPER_EL0_SysRegWrite_c66160ca506190dd
  sysreg_trap_tac h

theorem PMEVTYPER_EL0_SysRegWrite_cac95f0b279e6d98_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (PMEVTYPER_EL0_SysRegWrite_cac95f0b279e6d98 el op0 op1 CRn op2 CRm t s) := by
  unfold PMEVTYPER_EL0_SysRegWrite_cac95f0b279e6d98
  sysreg_trap_tac h

theorem PMEVTYPER_EL0_SysRegWrite_cc8c66aa3d716152_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (PMEVTYPER_EL0_SysRegWrite_cc8c66aa3d716152 el op0 op1 CRn op2 CRm t s) := by
  unfold PMEVTYPER_EL0_SysRegWrite_cc8c66aa3d716152
  sysreg_trap_tac h

theorem PMEVTYPER_EL0_SysRegWrite_d6920d44b4c15575_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (PMEVTYPER_EL0_SysRegWrite_d6920d44b4c15575 el op0 op1 CRn op2 CRm t s) := by
  unfold PMEVTYPER_EL0_SysRegWrite_d6920d44b4c15575
  sysreg_trap_tac h

theorem PMEVTYPER_EL0_SysRegWrite_de0f20dc7b83e1f6_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (PMEVTYPER_EL0_SysRegWrite_de0f20dc7b83e1f6 el op0 op1 CRn op2 CRm t s) := by
  unfold PMEVTYPER_EL0_SysRegWrite_de0f20dc7b83e1f6
  sysreg_trap_tac h

theorem PMEVTYPER_EL0_SysRegWrite_e54118d0bf5532f2_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (PMEVTYPER_EL0_SysRegWrite_e54118d0bf5532f2 el op0 op1 CRn op2 CRm t s) := by
  unfold PMEVTYPER_EL0_SysRegWrite_e54118d0bf5532f2
  sysreg_trap_tac h

theorem PMEVTYPER_EL0_SysRegWrite_ec14374b532998b3_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (PMEVTYPER_EL0_SysRegWrite_ec14374b532998b3 el op0 op1 CRn op2 CRm t s) := by
  unfold PMEVTYPER_EL0_SysRegWrite_ec14374b532998b3
  sysreg_trap_tac h

theorem PMEVTYPER_EL0_SysRegWrite_f69d469ebde727ad_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (PMEVTYPER_EL0_SysRegWrite_f69d469ebde727ad el op0 op1 CRn op2 CRm t s) := by
  unfold PMEVTYPER_EL0_SysRegWrite_f69d469ebde727ad
  sysreg_trap_tac h

theorem PMEVTYPER_EL0_SysRegWrite_f759ab24c365c88f_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (PMEVTYPER_EL0_SysRegWrite_f759ab24c365c88f el op0 op1 CRn op2 CRm t s) := by
  unfold PMEVTYPER_EL0_SysRegWrite_f759ab24c365c88f
  sysreg_trap_tac h

end IsaWitness.ModelIface.Step.S3SysRegW
