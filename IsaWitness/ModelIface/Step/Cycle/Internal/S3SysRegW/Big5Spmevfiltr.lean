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

theorem SPMEVFILTR_EL0_SysRegWrite_182705557e8ea81d_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (SPMEVFILTR_EL0_SysRegWrite_182705557e8ea81d el op0 op1 CRn op2 CRm t s) := by
  unfold SPMEVFILTR_EL0_SysRegWrite_182705557e8ea81d
  sysreg_trap_tac h

theorem SPMEVFILTR_EL0_SysRegWrite_20aefd1cb9d1a5ad_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (SPMEVFILTR_EL0_SysRegWrite_20aefd1cb9d1a5ad el op0 op1 CRn op2 CRm t s) := by
  unfold SPMEVFILTR_EL0_SysRegWrite_20aefd1cb9d1a5ad
  sysreg_trap_tac h

theorem SPMEVFILTR_EL0_SysRegWrite_299c129e3abe1407_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (SPMEVFILTR_EL0_SysRegWrite_299c129e3abe1407 el op0 op1 CRn op2 CRm t s) := by
  unfold SPMEVFILTR_EL0_SysRegWrite_299c129e3abe1407
  sysreg_trap_tac h

theorem SPMEVFILTR_EL0_SysRegWrite_34f238c7595c6e75_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (SPMEVFILTR_EL0_SysRegWrite_34f238c7595c6e75 el op0 op1 CRn op2 CRm t s) := by
  unfold SPMEVFILTR_EL0_SysRegWrite_34f238c7595c6e75
  sysreg_trap_tac h

theorem SPMEVFILTR_EL0_SysRegWrite_437d4622cabaa331_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (SPMEVFILTR_EL0_SysRegWrite_437d4622cabaa331 el op0 op1 CRn op2 CRm t s) := by
  unfold SPMEVFILTR_EL0_SysRegWrite_437d4622cabaa331
  sysreg_trap_tac h

theorem SPMEVFILTR_EL0_SysRegWrite_63ddc3864e8582ee_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (SPMEVFILTR_EL0_SysRegWrite_63ddc3864e8582ee el op0 op1 CRn op2 CRm t s) := by
  unfold SPMEVFILTR_EL0_SysRegWrite_63ddc3864e8582ee
  sysreg_trap_tac h

theorem SPMEVFILTR_EL0_SysRegWrite_6ac937d3ce7c080c_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (SPMEVFILTR_EL0_SysRegWrite_6ac937d3ce7c080c el op0 op1 CRn op2 CRm t s) := by
  unfold SPMEVFILTR_EL0_SysRegWrite_6ac937d3ce7c080c
  sysreg_trap_tac h

theorem SPMEVFILTR_EL0_SysRegWrite_7801b81c1b7fe92f_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (SPMEVFILTR_EL0_SysRegWrite_7801b81c1b7fe92f el op0 op1 CRn op2 CRm t s) := by
  unfold SPMEVFILTR_EL0_SysRegWrite_7801b81c1b7fe92f
  sysreg_trap_tac h

theorem SPMEVFILTR_EL0_SysRegWrite_800cff4b7bbd47cd_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (SPMEVFILTR_EL0_SysRegWrite_800cff4b7bbd47cd el op0 op1 CRn op2 CRm t s) := by
  unfold SPMEVFILTR_EL0_SysRegWrite_800cff4b7bbd47cd
  sysreg_trap_tac h

theorem SPMEVFILTR_EL0_SysRegWrite_88a821bdd88ae64a_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (SPMEVFILTR_EL0_SysRegWrite_88a821bdd88ae64a el op0 op1 CRn op2 CRm t s) := by
  unfold SPMEVFILTR_EL0_SysRegWrite_88a821bdd88ae64a
  sysreg_trap_tac h

theorem SPMEVFILTR_EL0_SysRegWrite_c6614df2d5b55f51_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (SPMEVFILTR_EL0_SysRegWrite_c6614df2d5b55f51 el op0 op1 CRn op2 CRm t s) := by
  unfold SPMEVFILTR_EL0_SysRegWrite_c6614df2d5b55f51
  sysreg_trap_tac h

theorem SPMEVFILTR_EL0_SysRegWrite_c7152a5fedd83db1_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (SPMEVFILTR_EL0_SysRegWrite_c7152a5fedd83db1 el op0 op1 CRn op2 CRm t s) := by
  unfold SPMEVFILTR_EL0_SysRegWrite_c7152a5fedd83db1
  sysreg_trap_tac h

theorem SPMEVFILTR_EL0_SysRegWrite_d5a6ac5fd18a3308_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (SPMEVFILTR_EL0_SysRegWrite_d5a6ac5fd18a3308 el op0 op1 CRn op2 CRm t s) := by
  unfold SPMEVFILTR_EL0_SysRegWrite_d5a6ac5fd18a3308
  sysreg_trap_tac h

theorem SPMEVFILTR_EL0_SysRegWrite_e6a6baf23bbccd94_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (SPMEVFILTR_EL0_SysRegWrite_e6a6baf23bbccd94 el op0 op1 CRn op2 CRm t s) := by
  unfold SPMEVFILTR_EL0_SysRegWrite_e6a6baf23bbccd94
  sysreg_trap_tac h

theorem SPMEVFILTR_EL0_SysRegWrite_ecb12bf267c7f798_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (SPMEVFILTR_EL0_SysRegWrite_ecb12bf267c7f798 el op0 op1 CRn op2 CRm t s) := by
  unfold SPMEVFILTR_EL0_SysRegWrite_ecb12bf267c7f798
  sysreg_trap_tac h

theorem SPMEVFILTR_EL0_SysRegWrite_f1320088845e7cb6_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (SPMEVFILTR_EL0_SysRegWrite_f1320088845e7cb6 el op0 op1 CRn op2 CRm t s) := by
  unfold SPMEVFILTR_EL0_SysRegWrite_f1320088845e7cb6
  sysreg_trap_tac h

end IsaWitness.ModelIface.Step.S3SysRegW
