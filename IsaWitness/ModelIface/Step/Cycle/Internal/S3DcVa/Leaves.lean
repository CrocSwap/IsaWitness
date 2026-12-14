/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.S3DcVa.Leaves1

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Regime IsaWitness.Std.Exception

namespace IsaWitness.ModelIface.Step.S3DcVa
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

variable [IsaWitness.ModelIface.Step.StepFacts]

section Leaves2
variable {W : Footprint} {sX : State} {Iw E : State → Prop}
variable (hAbort : ∀ u va fault before, ExecInvW W sX u →
  Exception.TranslationFaultShape fault →
  (fault.access.acctype == .AccessType_IFETCH) = false →
  before.regs = u.regs → before.tags = u.tags → Cycle.TakenInv sX before →
  ∃ final, AArch64_Abort va fault before = .error (.User (.Error_ExceptionTaken ())) final ∧
    E final)
variable (hTrap : ∀ u target, ExecInvW W sX u →
  (target = 1#2 ∨ (target = 2#2 ∧ SimdAccess.el2At sX.regs = true)) →
  ∃ final, AArch64_SystemAccessTrap target 24 u =
    .error (.User (.Error_ExceptionTaken ())) final ∧ E final)
variable (hDc : DcTrContract W sX Iw E)
include hAbort hTrap hDc

theorem leaf_DC_CIGDVAC (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4)
    (op2 : BitVec 3) (crm : BitVec 4) (t : Int) (ht : 0 ≤ t ∧ t ≤ 31) :
    G (ExecInvW W sX) (ExecInvW W sX) Iw E
      (DC_CIGDVAC_SysOpsWrite_2ef9f271e7e2809f el op0 op1 crn op2 crm t) := by
  unfold DC_CIGDVAC_SysOpsWrite_2ef9f271e7e2809f
  dc_leaf_drive

theorem leaf_DC_CGDVADP (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4)
    (op2 : BitVec 3) (crm : BitVec 4) (t : Int) (ht : 0 ≤ t ∧ t ≤ 31) :
    G (ExecInvW W sX) (ExecInvW W sX) Iw E
      (DC_CGDVADP_SysOpsWrite_8e52ffae1d90dad3 el op0 op1 crn op2 crm t) := by
  unfold DC_CGDVADP_SysOpsWrite_8e52ffae1d90dad3
  dc_leaf_drive

theorem leaf_DC_CGDVAC (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4)
    (op2 : BitVec 3) (crm : BitVec 4) (t : Int) (ht : 0 ≤ t ∧ t ≤ 31) :
    G (ExecInvW W sX) (ExecInvW W sX) Iw E
      (DC_CGDVAC_SysOpsWrite_ec22b0e1f02114c3 el op0 op1 crn op2 crm t) := by
  unfold DC_CGDVAC_SysOpsWrite_ec22b0e1f02114c3
  dc_leaf_drive

theorem leaf_DC_CGDVAP (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4)
    (op2 : BitVec 3) (crm : BitVec 4) (t : Int) (ht : 0 ≤ t ∧ t ≤ 31) :
    G (ExecInvW W sX) (ExecInvW W sX) Iw E
      (DC_CGDVAP_SysOpsWrite_341059a5c0ebf49f el op0 op1 crn op2 crm t) := by
  unfold DC_CGDVAP_SysOpsWrite_341059a5c0ebf49f
  dc_leaf_drive

theorem leaf_DC_CIGVAC (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4)
    (op2 : BitVec 3) (crm : BitVec 4) (t : Int) (ht : 0 ≤ t ∧ t ≤ 31) :
    G (ExecInvW W sX) (ExecInvW W sX) Iw E
      (DC_CIGVAC_SysOpsWrite_8404661bd642a412 el op0 op1 crn op2 crm t) := by
  unfold DC_CIGVAC_SysOpsWrite_8404661bd642a412
  dc_leaf_drive

theorem leaf_DC_CGVADP (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4)
    (op2 : BitVec 3) (crm : BitVec 4) (t : Int) (ht : 0 ≤ t ∧ t ≤ 31) :
    G (ExecInvW W sX) (ExecInvW W sX) Iw E
      (DC_CGVADP_SysOpsWrite_6e93030bf0a27352 el op0 op1 crn op2 crm t) := by
  unfold DC_CGVADP_SysOpsWrite_6e93030bf0a27352
  dc_leaf_drive

theorem leaf_DC_CGVAP (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4)
    (op2 : BitVec 3) (crm : BitVec 4) (t : Int) (ht : 0 ≤ t ∧ t ≤ 31) :
    G (ExecInvW W sX) (ExecInvW W sX) Iw E
      (DC_CGVAP_SysOpsWrite_884677eb0934135e el op0 op1 crn op2 crm t) := by
  unfold DC_CGVAP_SysOpsWrite_884677eb0934135e
  dc_leaf_drive

end Leaves2

/-- All 14 EL0 by-VA DC/IC leaves satisfy `StepOK`. -/
theorem dcByVa_leaves_pf {W : Footprint} {sX : State} {Iw E : State → Prop}
    (_hIw : ∀ u, ExecInvW W sX u → Iw u)
    (hAbort : ∀ u va fault before, ExecInvW W sX u →
      Exception.TranslationFaultShape fault →
      (fault.access.acctype == .AccessType_IFETCH) = false →
      before.regs = u.regs → before.tags = u.tags → Cycle.TakenInv sX before →
      ∃ final, AArch64_Abort va fault before = .error (.User (.Error_ExceptionTaken ())) final ∧
        E final)
    (hTrap : ∀ u target, ExecInvW W sX u →
      (target = 1#2 ∨ (target = 2#2 ∧ SimdAccess.el2At sX.regs = true)) →
      ∃ final,
        AArch64_SystemAccessTrap target 24 u = .error (.User (.Error_ExceptionTaken ())) final ∧
        E final)
    (hDc : DcTrContract W sX Iw E)
    (leaf : BitVec 2 → BitVec 2 → BitVec 3 → BitVec 4 → BitVec 3 → BitVec 4 → Int → SailM Unit)
    (hl : leaf ∈
      [DC_CVAC_SysOpsWrite_a3e7839db596aa73, DC_CVADP_SysOpsWrite_2fe8e7b346963113,
       DC_CIVAC_SysOpsWrite_aa1291714e4724c8, DC_CVAP_SysOpsWrite_6979d303ac43aa55,
       IC_IVAU_SysOpsWrite_f40d5c6453a840a5, DC_CVAU_SysOpsWrite_994be56e554e4f7c,
       DC_CGVAC_SysOpsWrite_c31db9a0c232aa17, DC_CIGDVAC_SysOpsWrite_2ef9f271e7e2809f,
       DC_CGDVADP_SysOpsWrite_8e52ffae1d90dad3, DC_CGDVAC_SysOpsWrite_ec22b0e1f02114c3,
       DC_CGDVAP_SysOpsWrite_341059a5c0ebf49f, DC_CIGVAC_SysOpsWrite_8404661bd642a412,
       DC_CGVADP_SysOpsWrite_6e93030bf0a27352, DC_CGVAP_SysOpsWrite_884677eb0934135e])
    (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t : Int) (ht : 0 ≤ t ∧ t ≤ 31) (u : State) (hu : ExecInvW W sX u) :
    StepOK (ExecInvW W sX) Iw E (leaf el op0 op1 crn op2 crm t u) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact leaf_DC_CVAC hAbort hTrap hDc el op0 op1 crn op2 crm t ht u hu
  · exact leaf_DC_CVADP hAbort hTrap hDc el op0 op1 crn op2 crm t ht u hu
  · exact leaf_DC_CIVAC hAbort hTrap hDc el op0 op1 crn op2 crm t ht u hu
  · exact leaf_DC_CVAP hAbort hTrap hDc el op0 op1 crn op2 crm t ht u hu
  · exact leaf_IC_IVAU hAbort hTrap hDc el op0 op1 crn op2 crm t ht u hu
  · exact leaf_DC_CVAU hAbort hTrap hDc el op0 op1 crn op2 crm t ht u hu
  · exact leaf_DC_CGVAC hAbort hTrap hDc el op0 op1 crn op2 crm t ht u hu
  · exact leaf_DC_CIGDVAC hAbort hTrap hDc el op0 op1 crn op2 crm t ht u hu
  · exact leaf_DC_CGDVADP hAbort hTrap hDc el op0 op1 crn op2 crm t ht u hu
  · exact leaf_DC_CGDVAC hAbort hTrap hDc el op0 op1 crn op2 crm t ht u hu
  · exact leaf_DC_CGDVAP hAbort hTrap hDc el op0 op1 crn op2 crm t ht u hu
  · exact leaf_DC_CIGVAC hAbort hTrap hDc el op0 op1 crn op2 crm t ht u hu
  · exact leaf_DC_CGVADP hAbort hTrap hDc el op0 op1 crn op2 crm t ht u hu
  · exact leaf_DC_CGVAP hAbort hTrap hDc el op0 op1 crn op2 crm t ht u hu

end IsaWitness.ModelIface.Step.S3DcVa
