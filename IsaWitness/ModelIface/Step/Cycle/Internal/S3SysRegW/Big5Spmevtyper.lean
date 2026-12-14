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

theorem SPMEVTYPER_EL0_SysRegWrite_098b2f43a6b02fc6_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (SPMEVTYPER_EL0_SysRegWrite_098b2f43a6b02fc6 el op0 op1 CRn op2 CRm t s) := by
  unfold SPMEVTYPER_EL0_SysRegWrite_098b2f43a6b02fc6
  sysreg_trap_tac h

theorem SPMEVTYPER_EL0_SysRegWrite_2378547a2e24476f_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (SPMEVTYPER_EL0_SysRegWrite_2378547a2e24476f el op0 op1 CRn op2 CRm t s) := by
  unfold SPMEVTYPER_EL0_SysRegWrite_2378547a2e24476f
  sysreg_trap_tac h

theorem SPMEVTYPER_EL0_SysRegWrite_4393696836cb717a_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (SPMEVTYPER_EL0_SysRegWrite_4393696836cb717a el op0 op1 CRn op2 CRm t s) := by
  unfold SPMEVTYPER_EL0_SysRegWrite_4393696836cb717a
  sysreg_trap_tac h

theorem SPMEVTYPER_EL0_SysRegWrite_46f7fc9c89e9ac28_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (SPMEVTYPER_EL0_SysRegWrite_46f7fc9c89e9ac28 el op0 op1 CRn op2 CRm t s) := by
  unfold SPMEVTYPER_EL0_SysRegWrite_46f7fc9c89e9ac28
  sysreg_trap_tac h

theorem SPMEVTYPER_EL0_SysRegWrite_4cd57f5297b70cc6_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (SPMEVTYPER_EL0_SysRegWrite_4cd57f5297b70cc6 el op0 op1 CRn op2 CRm t s) := by
  unfold SPMEVTYPER_EL0_SysRegWrite_4cd57f5297b70cc6
  sysreg_trap_tac h

theorem SPMEVTYPER_EL0_SysRegWrite_5025c58a115fd550_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (SPMEVTYPER_EL0_SysRegWrite_5025c58a115fd550 el op0 op1 CRn op2 CRm t s) := by
  unfold SPMEVTYPER_EL0_SysRegWrite_5025c58a115fd550
  sysreg_trap_tac h

theorem SPMEVTYPER_EL0_SysRegWrite_7dce83dc121838ba_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (SPMEVTYPER_EL0_SysRegWrite_7dce83dc121838ba el op0 op1 CRn op2 CRm t s) := by
  unfold SPMEVTYPER_EL0_SysRegWrite_7dce83dc121838ba
  sysreg_trap_tac h

theorem SPMEVTYPER_EL0_SysRegWrite_91f23b951f61a56d_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (SPMEVTYPER_EL0_SysRegWrite_91f23b951f61a56d el op0 op1 CRn op2 CRm t s) := by
  unfold SPMEVTYPER_EL0_SysRegWrite_91f23b951f61a56d
  sysreg_trap_tac h

theorem SPMEVTYPER_EL0_SysRegWrite_93c3d2ea6e6e387c_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (SPMEVTYPER_EL0_SysRegWrite_93c3d2ea6e6e387c el op0 op1 CRn op2 CRm t s) := by
  unfold SPMEVTYPER_EL0_SysRegWrite_93c3d2ea6e6e387c
  sysreg_trap_tac h

theorem SPMEVTYPER_EL0_SysRegWrite_99f1a4973d26a8c2_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (SPMEVTYPER_EL0_SysRegWrite_99f1a4973d26a8c2 el op0 op1 CRn op2 CRm t s) := by
  unfold SPMEVTYPER_EL0_SysRegWrite_99f1a4973d26a8c2
  sysreg_trap_tac h

theorem SPMEVTYPER_EL0_SysRegWrite_ccaf15f0e189ded0_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (SPMEVTYPER_EL0_SysRegWrite_ccaf15f0e189ded0 el op0 op1 CRn op2 CRm t s) := by
  unfold SPMEVTYPER_EL0_SysRegWrite_ccaf15f0e189ded0
  sysreg_trap_tac h

theorem SPMEVTYPER_EL0_SysRegWrite_d04d1aa656252a7a_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (SPMEVTYPER_EL0_SysRegWrite_d04d1aa656252a7a el op0 op1 CRn op2 CRm t s) := by
  unfold SPMEVTYPER_EL0_SysRegWrite_d04d1aa656252a7a
  sysreg_trap_tac h

theorem SPMEVTYPER_EL0_SysRegWrite_dbe2b870ee80c8aa_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (SPMEVTYPER_EL0_SysRegWrite_dbe2b870ee80c8aa el op0 op1 CRn op2 CRm t s) := by
  unfold SPMEVTYPER_EL0_SysRegWrite_dbe2b870ee80c8aa
  sysreg_trap_tac h

theorem SPMEVTYPER_EL0_SysRegWrite_df46bde4a98df889_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (SPMEVTYPER_EL0_SysRegWrite_df46bde4a98df889 el op0 op1 CRn op2 CRm t s) := by
  unfold SPMEVTYPER_EL0_SysRegWrite_df46bde4a98df889
  sysreg_trap_tac h

theorem SPMEVTYPER_EL0_SysRegWrite_f79086ccec170944_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (SPMEVTYPER_EL0_SysRegWrite_f79086ccec170944 el op0 op1 CRn op2 CRm t s) := by
  unfold SPMEVTYPER_EL0_SysRegWrite_f79086ccec170944
  sysreg_trap_tac h

theorem SPMEVTYPER_EL0_SysRegWrite_f9120e686bac1284_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (SPMEVTYPER_EL0_SysRegWrite_f9120e686bac1284 el op0 op1 CRn op2 CRm t s) := by
  unfold SPMEVTYPER_EL0_SysRegWrite_f9120e686bac1284
  sysreg_trap_tac h

end IsaWitness.ModelIface.Step.S3SysRegW
