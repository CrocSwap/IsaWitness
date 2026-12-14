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

theorem PMEVTYPER_EL0_SysRegWrite_085f9c623183c27e_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (PMEVTYPER_EL0_SysRegWrite_085f9c623183c27e el op0 op1 CRn op2 CRm t s) := by
  unfold PMEVTYPER_EL0_SysRegWrite_085f9c623183c27e
  sysreg_trap_tac h

theorem PMEVTYPER_EL0_SysRegWrite_103d29a45c9a97d5_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (PMEVTYPER_EL0_SysRegWrite_103d29a45c9a97d5 el op0 op1 CRn op2 CRm t s) := by
  unfold PMEVTYPER_EL0_SysRegWrite_103d29a45c9a97d5
  sysreg_trap_tac h

theorem PMEVTYPER_EL0_SysRegWrite_1fbed854e7b6ea60_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (PMEVTYPER_EL0_SysRegWrite_1fbed854e7b6ea60 el op0 op1 CRn op2 CRm t s) := by
  unfold PMEVTYPER_EL0_SysRegWrite_1fbed854e7b6ea60
  sysreg_trap_tac h

theorem PMEVTYPER_EL0_SysRegWrite_22af59188966bea5_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (PMEVTYPER_EL0_SysRegWrite_22af59188966bea5 el op0 op1 CRn op2 CRm t s) := by
  unfold PMEVTYPER_EL0_SysRegWrite_22af59188966bea5
  sysreg_trap_tac h

theorem PMEVTYPER_EL0_SysRegWrite_23d83a8d84cf4328_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (PMEVTYPER_EL0_SysRegWrite_23d83a8d84cf4328 el op0 op1 CRn op2 CRm t s) := by
  unfold PMEVTYPER_EL0_SysRegWrite_23d83a8d84cf4328
  sysreg_trap_tac h

theorem PMEVTYPER_EL0_SysRegWrite_29f48446776d7ca1_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (PMEVTYPER_EL0_SysRegWrite_29f48446776d7ca1 el op0 op1 CRn op2 CRm t s) := by
  unfold PMEVTYPER_EL0_SysRegWrite_29f48446776d7ca1
  sysreg_trap_tac h

theorem PMEVTYPER_EL0_SysRegWrite_30d204a558c459d3_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (PMEVTYPER_EL0_SysRegWrite_30d204a558c459d3 el op0 op1 CRn op2 CRm t s) := by
  unfold PMEVTYPER_EL0_SysRegWrite_30d204a558c459d3
  sysreg_trap_tac h

theorem PMEVTYPER_EL0_SysRegWrite_3665adeaa18329a1_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (PMEVTYPER_EL0_SysRegWrite_3665adeaa18329a1 el op0 op1 CRn op2 CRm t s) := by
  unfold PMEVTYPER_EL0_SysRegWrite_3665adeaa18329a1
  sysreg_trap_tac h

theorem PMEVTYPER_EL0_SysRegWrite_3e371a7e242c16d1_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (PMEVTYPER_EL0_SysRegWrite_3e371a7e242c16d1 el op0 op1 CRn op2 CRm t s) := by
  unfold PMEVTYPER_EL0_SysRegWrite_3e371a7e242c16d1
  sysreg_trap_tac h

theorem PMEVTYPER_EL0_SysRegWrite_4512e22da5c9c652_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (PMEVTYPER_EL0_SysRegWrite_4512e22da5c9c652 el op0 op1 CRn op2 CRm t s) := by
  unfold PMEVTYPER_EL0_SysRegWrite_4512e22da5c9c652
  sysreg_trap_tac h

theorem PMEVTYPER_EL0_SysRegWrite_4a98a0a209c3826c_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (PMEVTYPER_EL0_SysRegWrite_4a98a0a209c3826c el op0 op1 CRn op2 CRm t s) := by
  unfold PMEVTYPER_EL0_SysRegWrite_4a98a0a209c3826c
  sysreg_trap_tac h

theorem PMEVTYPER_EL0_SysRegWrite_4f241cdbcd0057d7_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (PMEVTYPER_EL0_SysRegWrite_4f241cdbcd0057d7 el op0 op1 CRn op2 CRm t s) := by
  unfold PMEVTYPER_EL0_SysRegWrite_4f241cdbcd0057d7
  sysreg_trap_tac h

theorem PMEVTYPER_EL0_SysRegWrite_544bb3207feb251f_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (PMEVTYPER_EL0_SysRegWrite_544bb3207feb251f el op0 op1 CRn op2 CRm t s) := by
  unfold PMEVTYPER_EL0_SysRegWrite_544bb3207feb251f
  sysreg_trap_tac h

theorem PMEVTYPER_EL0_SysRegWrite_73822ad328f88229_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (PMEVTYPER_EL0_SysRegWrite_73822ad328f88229 el op0 op1 CRn op2 CRm t s) := by
  unfold PMEVTYPER_EL0_SysRegWrite_73822ad328f88229
  sysreg_trap_tac h

theorem PMEVTYPER_EL0_SysRegWrite_83e6f39262ce431e_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (PMEVTYPER_EL0_SysRegWrite_83e6f39262ce431e el op0 op1 CRn op2 CRm t s) := by
  unfold PMEVTYPER_EL0_SysRegWrite_83e6f39262ce431e
  sysreg_trap_tac h

theorem PMEVTYPER_EL0_SysRegWrite_91074e3d22d815e7_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (PMEVTYPER_EL0_SysRegWrite_91074e3d22d815e7 el op0 op1 CRn op2 CRm t s) := by
  unfold PMEVTYPER_EL0_SysRegWrite_91074e3d22d815e7
  sysreg_trap_tac h

end IsaWitness.ModelIface.Step.S3SysRegW
