/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.S3SysRegW.Kit

@[expose] public noncomputable section
open ArmFull ArmFull.Functions IsaWitness.Std

namespace IsaWitness.ModelIface.Step.S3SysRegW
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [IsaWitness.ModelIface.Step.StepFacts]

theorem PMCCNTR_EL0_SysRegWrite_2c214c15e33f44d3_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (PMCCNTR_EL0_SysRegWrite_2c214c15e33f44d3 el op0 op1 CRn op2 CRm t s) := by
  unfold PMCCNTR_EL0_SysRegWrite_2c214c15e33f44d3
  sysreg_trap_tac h

theorem PMOVSSET_EL0_SysRegWrite_669267b3fe0a189b_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (PMOVSSET_EL0_SysRegWrite_669267b3fe0a189b el op0 op1 CRn op2 CRm t s) := by
  unfold PMOVSSET_EL0_SysRegWrite_669267b3fe0a189b
  sysreg_trap_tac h

theorem SPMCNTENCLR_EL0_SysRegWrite_e212b08cd78070bd_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (SPMCNTENCLR_EL0_SysRegWrite_e212b08cd78070bd el op0 op1 CRn op2 CRm t s) := by
  unfold SPMCNTENCLR_EL0_SysRegWrite_e212b08cd78070bd
  sysreg_trap_tac h

theorem SPMOVSSET_EL0_SysRegWrite_2a7560d8e9955a98_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (SPMOVSSET_EL0_SysRegWrite_2a7560d8e9955a98 el op0 op1 CRn op2 CRm t s) := by
  unfold SPMOVSSET_EL0_SysRegWrite_2a7560d8e9955a98
  sysreg_trap_tac h

theorem DBGDTRTX_EL0_SysRegWrite_b44ad1253b524254_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (DBGDTRTX_EL0_SysRegWrite_b44ad1253b524254 el op0 op1 CRn op2 CRm t s) := by
  unfold DBGDTRTX_EL0_SysRegWrite_b44ad1253b524254
  sysreg_trap_tac h

theorem PMCNTENSET_EL0_SysRegWrite_7f2b4f82117ad581_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (PMCNTENSET_EL0_SysRegWrite_7f2b4f82117ad581 el op0 op1 CRn op2 CRm t s) := by
  unfold PMCNTENSET_EL0_SysRegWrite_7f2b4f82117ad581
  sysreg_trap_tac h

theorem PMSWINC_EL0_SysRegWrite_47242e8bf7a2ab9a_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (PMSWINC_EL0_SysRegWrite_47242e8bf7a2ab9a el op0 op1 CRn op2 CRm t s) := by
  unfold PMSWINC_EL0_SysRegWrite_47242e8bf7a2ab9a
  sysreg_trap_tac h

theorem PMXEVTYPER_EL0_SysRegWrite_1b2a1f5e5253d48b_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (PMXEVTYPER_EL0_SysRegWrite_1b2a1f5e5253d48b el op0 op1 CRn op2 CRm t s) := by
  unfold PMXEVTYPER_EL0_SysRegWrite_1b2a1f5e5253d48b
  sysreg_step_tac h
  apply step_ite_bool_split
  · intro hne
    have hge :
        ((_get_PMSELR_EL0_Type_SEL (Register.PMSELR_EL0.get s.regs)).toNat ≥b 31) = false := by
      have h32 := (_get_PMSELR_EL0_Type_SEL (Register.PMSELR_EL0.get s.regs)).isLt
      have hne31 : (_get_PMSELR_EL0_Type_SEL (Register.PMSELR_EL0.get s.regs)).toNat ≠ 31 := by
        simpa [bne_iff_ne] using hne
      change decide (31 ≤ (_get_PMSELR_EL0_Type_SEL (Register.PMSELR_EL0.get s.regs)).toNat) =
        false
      simp only [decide_eq_false_iff_not]; omega
    sysreg_trap_tac h
  · intro _
    sysreg_trap_tac h

theorem PMZR_EL0_SysRegWrite_f0787cf317b2b469_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (PMZR_EL0_SysRegWrite_f0787cf317b2b469 el op0 op1 CRn op2 CRm t s) := by
  unfold PMZR_EL0_SysRegWrite_f0787cf317b2b469
  sysreg_trap_tac h

theorem SPMCR_EL0_SysRegWrite_869f53f4a7621978_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (SPMCR_EL0_SysRegWrite_869f53f4a7621978 el op0 op1 CRn op2 CRm t s) := by
  unfold SPMCR_EL0_SysRegWrite_869f53f4a7621978
  sysreg_trap_tac h

theorem SPMOVSCLR_EL0_SysRegWrite_631efaee847d8a50_ok
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State)
    (h : SysRegWriteCtx s) :
    SysRegTrapOrUndef s
      (SPMOVSCLR_EL0_SysRegWrite_631efaee847d8a50 el op0 op1 CRn op2 CRm t s) := by
  unfold SPMOVSCLR_EL0_SysRegWrite_631efaee847d8a50
  sysreg_trap_tac h

end IsaWitness.ModelIface.Step.S3SysRegW
