/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.S3DcVa.Ops
import Lean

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

theorem g_sysTrap24_el1 {W : Footprint} {sX : State} {Iw E : State → Prop}
    (hTrap : ∀ u target, ExecInvW W sX u →
      (target = 1#2 ∨ (target = 2#2 ∧ SimdAccess.el2At sX.regs = true)) →
      ∃ final, AArch64_SystemAccessTrap target 24 u =
        .error (.User (.Error_ExceptionTaken ())) final ∧ E final) :
    G (ExecInvW W sX) (ExecInvW W sX) Iw E (AArch64_SystemAccessTrap EL1 24) := fun s hs => by
  obtain ⟨final, hrun, hE⟩ := hTrap s 1#2 hs (Or.inl rfl)
  change StepOK (ExecInvW W sX) Iw E (AArch64_SystemAccessTrap 1#2 24 s)
  rw [hrun]
  exact ⟨rfl, hE⟩

theorem g_sysTrap24_el2 {W : Footprint} {sX : State} {Iw E : State → Prop}
    (hTrap : ∀ u target, ExecInvW W sX u →
      (target = 1#2 ∨ (target = 2#2 ∧ SimdAccess.el2At sX.regs = true)) →
      ∃ final, AArch64_SystemAccessTrap target 24 u =
        .error (.User (.Error_ExceptionTaken ())) final ∧ E final)
    (hel2 : SimdAccess.el2At sX.regs = true) :
    G (ExecInvW W sX) (ExecInvW W sX) Iw E (AArch64_SystemAccessTrap EL2 24) := fun s hs => by
  obtain ⟨final, hrun, hE⟩ := hTrap s 2#2 hs (Or.inr ⟨rfl, hel2⟩)
  change StepOK (ExecInvW W sX) Iw E (AArch64_SystemAccessTrap 2#2 24 s)
  rw [hrun]
  exact ⟨rfl, hE⟩

theorem g_bind_el2_false {W : Footprint} {sX : State} {Is' Iw E : State → Prop} {β : Type}
    (hno : SimdAccess.el2At sX.regs = false) {k : Bool → SailM β}
    (hk : G (ExecInvW W sX) Is' Iw E (k false)) :
    G (ExecInvW W sX) Is' Iw E (EL2Enabled () >>= k) :=
  g_bind_el2Enabled fun v hv => by
    have hvf : v = false := hv.symm.trans hno
    subst hvf; exact hk

theorem g_bind_pure {Pre Is' Iw E : State → Prop} {α β : Type} {a : α} {k : α → SailM β}
    (hk : G Pre Is' Iw E (k a)) :
    G Pre Is' Iw E (pure a >>= k) := hk

theorem g_bind_assoc {Pre Is Iw E : State → Prop} {α β γ : Type}
    {a : SailM α} {f : α → SailM β} {k : β → SailM γ}
    (h : G Pre Is Iw E (a >>= fun x => f x >>= k)) :
    G Pre Is Iw E ((a >>= f) >>= k) := fun s hs => by
  have h0 := h s hs
  show StepOK Is Iw E (EStateM.bind (EStateM.bind a f) k s)
  simp only [Bind.bind, EStateM.bind] at h0 ⊢
  generalize a s = r at h0 ⊢; cases r <;> exact h0

theorem g_bind_ite {Pre Is Iw E : State → Prop} {α β : Type} {c : Prop} [Decidable c]
    {a b : SailM α} {k : α → SailM β}
    (ha : G Pre Is Iw E (a >>= k)) (hb : G Pre Is Iw E (b >>= k)) :
    G Pre Is Iw E ((if c then a else b) >>= k) := by
  split
  · exact ha
  · exact hb

section
open Lean Elab Tactic Meta

/-- Zeta/beta-reduce at the program position of `G`. -/
elab "dc_let" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let some p := t.getAppArgs.back? | throwError "no program"
  let p := p.consumeMData
  let p' ←
    if p.isLet then pure (p.letBody!.instantiate1 p.letValue!)
    else if p.isApp && p.getAppFn.consumeMData.isLambda then pure p.headBeta
    else throwError "not let/beta"
  let t' := mkAppN t.getAppFn (t.getAppArgs.set! (t.getAppArgs.size - 1) p')
  replaceMainGoal [← g.replaceTargetDefEq t']

/-- Zeta/beta-reduce the LHS of `Bind.bind` at the program position of `G`. -/
elab "dc_bind_let" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let some p := t.getAppArgs.back? | throwError "no program"
  let p := p.consumeMData
  unless p.isAppOfArity ``Bind.bind 6 do throwError "not bind"
  let a := (p.getArg! 4).consumeMData
  let a' ←
    if a.isLet then pure (a.letBody!.instantiate1 a.letValue!)
    else if a.isApp && a.getAppFn.consumeMData.isLambda then pure a.headBeta
    else throwError "lhs not let/beta"
  let p' := mkAppN p.getAppFn (p.getAppArgs.set! 4 a')
  let t' := mkAppN t.getAppFn (t.getAppArgs.set! (t.getAppArgs.size - 1) p')
  replaceMainGoal [← g.replaceTargetDefEq t']

end

set_option hygiene false in
macro "dc_leaf_drive_el2_true" : tactic => `(tactic| (
  repeat' first
    | dc_let
    | (dc_bind_head ArmFull.readReg;
       first
       | (refine g_readPSTATE_el0 (fun _ hEL => ?_))
       | (refine g_bind (Is := ExecInvW W sX) (g_of_ps (ps_readReg _)) (fun _ => ?_)))
    | (dc_bind_head Pure.pure; refine g_bind_pure ?_)
    | (dc_head Bind.bind; refine g_bind (Is := ExecInvW W sX) ?_ (fun _ => ?_))
    | (dc_head ite;
       first
       | (refine g_ite_pos ?_ ?_; focus (simp only [hEL, EL0, EL1, EL2, EL3]; decide))
       | (refine g_ite_neg ?_ ?_; focus (simp only [hEL, EL0, EL1, EL2, EL3]; decide))
       | (refine g_ite _ ?_ ?_))
    | (dc_head Pure.pure; exact g_pure _ (fun _ h => h))
    | (dc_head ArmFull.readReg; exact g_of_ps (ps_readReg _))
    | (dc_head EL2Enabled; exact g_of_ps ps_el2Enabled)
    | (dc_head IsFeatureImplemented; exact g_of_ps (ps_isFeatureImplemented _))
    | (dc_head HaveEL; exact g_of_ps (ps_haveEL _))
    | (dc_head X_read; exact g_xRead64 _ ht)
    | (dc_head AArch64_DC;
       exact g_dcByVa hAbort hDc _ _ _ _ (by decide) (by decide) (by decide) (by decide))
    | (dc_head AArch64_IC__1; exact g_icPoU hAbort hDc _)
    | (dc_head AArch64_SystemAccessTrap;
       first
       | (exact g_sysTrap24_el1 hTrap)
       | (exact g_sysTrap24_el2 hTrap hel2))))

set_option hygiene false in
macro "dc_leaf_drive_el2_false" : tactic => `(tactic| (
  repeat' first
    | dc_let
    | dc_bind_let
    | (dc_bind_head Bind.bind; refine g_bind_assoc ?_)
    | (dc_bind_head ite; refine g_bind_ite ?_ ?_)
    | (dc_bind_head ArmFull.readReg;
       first
       | (refine g_readPSTATE_el0 (fun _ hEL => ?_))
       | (refine g_bind (Is := ExecInvW W sX) (g_of_ps (ps_readReg _)) (fun _ => ?_)))
    | (dc_bind_head EL2Enabled;
       refine g_bind_el2_false hel2 ?_;
       try simp only [Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte])
    | (dc_bind_head Pure.pure;
       refine g_bind_pure ?_;
       try simp only [Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte])
    | (dc_head Bind.bind; refine g_bind (Is := ExecInvW W sX) ?_ (fun _ => ?_))
    | (dc_head ite;
       first
       | (refine g_ite_pos ?_ ?_; focus (simp only [hEL, EL0, EL1, EL2, EL3]; decide))
       | (refine g_ite_neg ?_ ?_; focus (simp only [hEL, EL0, EL1, EL2, EL3]; decide))
       | (refine g_ite _ ?_ ?_))
    | (dc_head Pure.pure; exact g_pure _ (fun _ h => h))
    | (dc_head ArmFull.readReg; exact g_of_ps (ps_readReg _))
    | (dc_head EL2Enabled; exact g_of_ps ps_el2Enabled)
    | (dc_head IsFeatureImplemented; exact g_of_ps (ps_isFeatureImplemented _))
    | (dc_head HaveEL; exact g_of_ps (ps_haveEL _))
    | (dc_head X_read; exact g_xRead64 _ ht)
    | (dc_head AArch64_DC;
       exact g_dcByVa hAbort hDc _ _ _ _ (by decide) (by decide) (by decide) (by decide))
    | (dc_head AArch64_IC__1; exact g_icPoU hAbort hDc _)
    | (dc_head AArch64_SystemAccessTrap; exact g_sysTrap24_el1 hTrap)))

set_option hygiene false in
macro "dc_leaf_drive" : tactic => `(tactic| (
  cases hel2 : SimdAccess.el2At sX.regs
  · dc_leaf_drive_el2_false
  · dc_leaf_drive_el2_true))

section Leaves1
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

theorem leaf_DC_CVAC (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4)
    (op2 : BitVec 3) (crm : BitVec 4) (t : Int) (ht : 0 ≤ t ∧ t ≤ 31) :
    G (ExecInvW W sX) (ExecInvW W sX) Iw E
      (DC_CVAC_SysOpsWrite_a3e7839db596aa73 el op0 op1 crn op2 crm t) := by
  unfold DC_CVAC_SysOpsWrite_a3e7839db596aa73
  dc_leaf_drive

theorem leaf_DC_CVADP (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4)
    (op2 : BitVec 3) (crm : BitVec 4) (t : Int) (ht : 0 ≤ t ∧ t ≤ 31) :
    G (ExecInvW W sX) (ExecInvW W sX) Iw E
      (DC_CVADP_SysOpsWrite_2fe8e7b346963113 el op0 op1 crn op2 crm t) := by
  unfold DC_CVADP_SysOpsWrite_2fe8e7b346963113
  dc_leaf_drive

theorem leaf_DC_CIVAC (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4)
    (op2 : BitVec 3) (crm : BitVec 4) (t : Int) (ht : 0 ≤ t ∧ t ≤ 31) :
    G (ExecInvW W sX) (ExecInvW W sX) Iw E
      (DC_CIVAC_SysOpsWrite_aa1291714e4724c8 el op0 op1 crn op2 crm t) := by
  unfold DC_CIVAC_SysOpsWrite_aa1291714e4724c8
  dc_leaf_drive

theorem leaf_DC_CVAP (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4)
    (op2 : BitVec 3) (crm : BitVec 4) (t : Int) (ht : 0 ≤ t ∧ t ≤ 31) :
    G (ExecInvW W sX) (ExecInvW W sX) Iw E
      (DC_CVAP_SysOpsWrite_6979d303ac43aa55 el op0 op1 crn op2 crm t) := by
  unfold DC_CVAP_SysOpsWrite_6979d303ac43aa55
  dc_leaf_drive

theorem leaf_IC_IVAU (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4)
    (op2 : BitVec 3) (crm : BitVec 4) (t : Int) (ht : 0 ≤ t ∧ t ≤ 31) :
    G (ExecInvW W sX) (ExecInvW W sX) Iw E
      (IC_IVAU_SysOpsWrite_f40d5c6453a840a5 el op0 op1 crn op2 crm t) := by
  unfold IC_IVAU_SysOpsWrite_f40d5c6453a840a5
  dc_leaf_drive

theorem leaf_DC_CVAU (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4)
    (op2 : BitVec 3) (crm : BitVec 4) (t : Int) (ht : 0 ≤ t ∧ t ≤ 31) :
    G (ExecInvW W sX) (ExecInvW W sX) Iw E
      (DC_CVAU_SysOpsWrite_994be56e554e4f7c el op0 op1 crn op2 crm t) := by
  unfold DC_CVAU_SysOpsWrite_994be56e554e4f7c
  dc_leaf_drive

theorem leaf_DC_CGVAC (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4)
    (op2 : BitVec 3) (crm : BitVec 4) (t : Int) (ht : 0 ≤ t ∧ t ≤ 31) :
    G (ExecInvW W sX) (ExecInvW W sX) Iw E
      (DC_CGVAC_SysOpsWrite_c31db9a0c232aa17 el op0 op1 crn op2 crm t) := by
  unfold DC_CGVAC_SysOpsWrite_c31db9a0c232aa17
  dc_leaf_drive

end Leaves1
end IsaWitness.ModelIface.Step.S3DcVa
