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

theorem PMEVCNTR_EL0_SysRegWrite_02fb1d66fa57255c_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s (PMEVCNTR_EL0_SysRegWrite_02fb1d66fa57255c el op0 op1 CRn op2 CRm t s) := by
  unfold PMEVCNTR_EL0_SysRegWrite_02fb1d66fa57255c
  sysreg_trap_tac h

theorem PMEVCNTR_EL0_SysRegWrite_09863871a70add8c_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s (PMEVCNTR_EL0_SysRegWrite_09863871a70add8c el op0 op1 CRn op2 CRm t s) := by
  unfold PMEVCNTR_EL0_SysRegWrite_09863871a70add8c
  sysreg_trap_tac h

theorem PMEVCNTR_EL0_SysRegWrite_25e19c40a7659e27_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s (PMEVCNTR_EL0_SysRegWrite_25e19c40a7659e27 el op0 op1 CRn op2 CRm t s) := by
  unfold PMEVCNTR_EL0_SysRegWrite_25e19c40a7659e27
  sysreg_trap_tac h

theorem PMEVCNTR_EL0_SysRegWrite_320d265a2d23e0ba_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s (PMEVCNTR_EL0_SysRegWrite_320d265a2d23e0ba el op0 op1 CRn op2 CRm t s) := by
  unfold PMEVCNTR_EL0_SysRegWrite_320d265a2d23e0ba
  sysreg_trap_tac h

theorem PMEVCNTR_EL0_SysRegWrite_728c6036c90b35ce_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s (PMEVCNTR_EL0_SysRegWrite_728c6036c90b35ce el op0 op1 CRn op2 CRm t s) := by
  unfold PMEVCNTR_EL0_SysRegWrite_728c6036c90b35ce
  sysreg_trap_tac h

theorem PMEVCNTR_EL0_SysRegWrite_77c9154118b31c0b_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s (PMEVCNTR_EL0_SysRegWrite_77c9154118b31c0b el op0 op1 CRn op2 CRm t s) := by
  unfold PMEVCNTR_EL0_SysRegWrite_77c9154118b31c0b
  sysreg_trap_tac h

theorem PMEVCNTR_EL0_SysRegWrite_7838a7b85145fa49_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s (PMEVCNTR_EL0_SysRegWrite_7838a7b85145fa49 el op0 op1 CRn op2 CRm t s) := by
  unfold PMEVCNTR_EL0_SysRegWrite_7838a7b85145fa49
  sysreg_trap_tac h

theorem PMEVCNTR_EL0_SysRegWrite_85d1907975c67ab9_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s (PMEVCNTR_EL0_SysRegWrite_85d1907975c67ab9 el op0 op1 CRn op2 CRm t s) := by
  unfold PMEVCNTR_EL0_SysRegWrite_85d1907975c67ab9
  sysreg_trap_tac h

theorem PMEVCNTR_EL0_SysRegWrite_86cfe4162e1d3fcf_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s (PMEVCNTR_EL0_SysRegWrite_86cfe4162e1d3fcf el op0 op1 CRn op2 CRm t s) := by
  unfold PMEVCNTR_EL0_SysRegWrite_86cfe4162e1d3fcf
  sysreg_trap_tac h

theorem PMEVCNTR_EL0_SysRegWrite_87d6d2e24b5727f8_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s (PMEVCNTR_EL0_SysRegWrite_87d6d2e24b5727f8 el op0 op1 CRn op2 CRm t s) := by
  unfold PMEVCNTR_EL0_SysRegWrite_87d6d2e24b5727f8
  sysreg_trap_tac h

theorem PMEVCNTR_EL0_SysRegWrite_984883ae00534017_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s (PMEVCNTR_EL0_SysRegWrite_984883ae00534017 el op0 op1 CRn op2 CRm t s) := by
  unfold PMEVCNTR_EL0_SysRegWrite_984883ae00534017
  sysreg_trap_tac h

theorem PMEVCNTR_EL0_SysRegWrite_9af53f393498a306_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s (PMEVCNTR_EL0_SysRegWrite_9af53f393498a306 el op0 op1 CRn op2 CRm t s) := by
  unfold PMEVCNTR_EL0_SysRegWrite_9af53f393498a306
  sysreg_trap_tac h

theorem PMEVCNTR_EL0_SysRegWrite_9bc9d4832692907c_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s (PMEVCNTR_EL0_SysRegWrite_9bc9d4832692907c el op0 op1 CRn op2 CRm t s) := by
  unfold PMEVCNTR_EL0_SysRegWrite_9bc9d4832692907c
  sysreg_trap_tac h

theorem PMEVCNTR_EL0_SysRegWrite_ae5d8b12796ab9e6_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s (PMEVCNTR_EL0_SysRegWrite_ae5d8b12796ab9e6 el op0 op1 CRn op2 CRm t s) := by
  unfold PMEVCNTR_EL0_SysRegWrite_ae5d8b12796ab9e6
  sysreg_trap_tac h

theorem PMEVCNTR_EL0_SysRegWrite_dd76d9177614ce63_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s (PMEVCNTR_EL0_SysRegWrite_dd76d9177614ce63 el op0 op1 CRn op2 CRm t s) := by
  unfold PMEVCNTR_EL0_SysRegWrite_dd76d9177614ce63
  sysreg_trap_tac h

theorem PMEVCNTR_EL0_SysRegWrite_ff8724b529749d0c_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s (PMEVCNTR_EL0_SysRegWrite_ff8724b529749d0c el op0 op1 CRn op2 CRm t s) := by
  unfold PMEVCNTR_EL0_SysRegWrite_ff8724b529749d0c
  sysreg_trap_tac h

end IsaWitness.ModelIface.Step.S3SysRegW
