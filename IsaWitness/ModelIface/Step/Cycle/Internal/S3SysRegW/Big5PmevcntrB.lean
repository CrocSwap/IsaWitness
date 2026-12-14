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

theorem PMEVCNTR_EL0_SysRegWrite_006921f0b11f4908_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (PMEVCNTR_EL0_SysRegWrite_006921f0b11f4908 el op0 op1 CRn op2 CRm t s) := by
  unfold PMEVCNTR_EL0_SysRegWrite_006921f0b11f4908
  sysreg_trap_tac h

theorem PMEVCNTR_EL0_SysRegWrite_1ce549036f40439b_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (PMEVCNTR_EL0_SysRegWrite_1ce549036f40439b el op0 op1 CRn op2 CRm t s) := by
  unfold PMEVCNTR_EL0_SysRegWrite_1ce549036f40439b
  sysreg_trap_tac h

theorem PMEVCNTR_EL0_SysRegWrite_28428b7f8542a82a_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (PMEVCNTR_EL0_SysRegWrite_28428b7f8542a82a el op0 op1 CRn op2 CRm t s) := by
  unfold PMEVCNTR_EL0_SysRegWrite_28428b7f8542a82a
  sysreg_trap_tac h

theorem PMEVCNTR_EL0_SysRegWrite_3e724035ba50ef26_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (PMEVCNTR_EL0_SysRegWrite_3e724035ba50ef26 el op0 op1 CRn op2 CRm t s) := by
  unfold PMEVCNTR_EL0_SysRegWrite_3e724035ba50ef26
  sysreg_trap_tac h

theorem PMEVCNTR_EL0_SysRegWrite_46fa59434268506b_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (PMEVCNTR_EL0_SysRegWrite_46fa59434268506b el op0 op1 CRn op2 CRm t s) := by
  unfold PMEVCNTR_EL0_SysRegWrite_46fa59434268506b
  sysreg_trap_tac h

theorem PMEVCNTR_EL0_SysRegWrite_5857ee61524b9c75_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (PMEVCNTR_EL0_SysRegWrite_5857ee61524b9c75 el op0 op1 CRn op2 CRm t s) := by
  unfold PMEVCNTR_EL0_SysRegWrite_5857ee61524b9c75
  sysreg_trap_tac h

theorem PMEVCNTR_EL0_SysRegWrite_603c37a04504b19f_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (PMEVCNTR_EL0_SysRegWrite_603c37a04504b19f el op0 op1 CRn op2 CRm t s) := by
  unfold PMEVCNTR_EL0_SysRegWrite_603c37a04504b19f
  sysreg_trap_tac h

theorem PMEVCNTR_EL0_SysRegWrite_6fa8164f702c143b_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (PMEVCNTR_EL0_SysRegWrite_6fa8164f702c143b el op0 op1 CRn op2 CRm t s) := by
  unfold PMEVCNTR_EL0_SysRegWrite_6fa8164f702c143b
  sysreg_trap_tac h

theorem PMEVCNTR_EL0_SysRegWrite_9232da1ea5d3e3e4_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (PMEVCNTR_EL0_SysRegWrite_9232da1ea5d3e3e4 el op0 op1 CRn op2 CRm t s) := by
  unfold PMEVCNTR_EL0_SysRegWrite_9232da1ea5d3e3e4
  sysreg_trap_tac h

theorem PMEVCNTR_EL0_SysRegWrite_934ceed712a1fe87_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (PMEVCNTR_EL0_SysRegWrite_934ceed712a1fe87 el op0 op1 CRn op2 CRm t s) := by
  unfold PMEVCNTR_EL0_SysRegWrite_934ceed712a1fe87
  sysreg_trap_tac h

theorem PMEVCNTR_EL0_SysRegWrite_97e51861c983d469_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (PMEVCNTR_EL0_SysRegWrite_97e51861c983d469 el op0 op1 CRn op2 CRm t s) := by
  unfold PMEVCNTR_EL0_SysRegWrite_97e51861c983d469
  sysreg_trap_tac h

theorem PMEVCNTR_EL0_SysRegWrite_a6565ec15f45df72_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (PMEVCNTR_EL0_SysRegWrite_a6565ec15f45df72 el op0 op1 CRn op2 CRm t s) := by
  unfold PMEVCNTR_EL0_SysRegWrite_a6565ec15f45df72
  sysreg_trap_tac h

theorem PMEVCNTR_EL0_SysRegWrite_a6cb14c3d935c495_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (PMEVCNTR_EL0_SysRegWrite_a6cb14c3d935c495 el op0 op1 CRn op2 CRm t s) := by
  unfold PMEVCNTR_EL0_SysRegWrite_a6cb14c3d935c495
  sysreg_trap_tac h

theorem PMEVCNTR_EL0_SysRegWrite_d19f1d744e0cb4cf_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (PMEVCNTR_EL0_SysRegWrite_d19f1d744e0cb4cf el op0 op1 CRn op2 CRm t s) := by
  unfold PMEVCNTR_EL0_SysRegWrite_d19f1d744e0cb4cf
  sysreg_trap_tac h

theorem PMEVCNTR_EL0_SysRegWrite_f3ccdb6f88982dfd_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (PMEVCNTR_EL0_SysRegWrite_f3ccdb6f88982dfd el op0 op1 CRn op2 CRm t s) := by
  unfold PMEVCNTR_EL0_SysRegWrite_f3ccdb6f88982dfd
  sysreg_trap_tac h

end IsaWitness.ModelIface.Step.S3SysRegW
