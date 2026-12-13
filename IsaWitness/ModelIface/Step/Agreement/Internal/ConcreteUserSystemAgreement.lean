/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemAccessAgreement
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
namespace IsaWitness.Std.UserView.ConcreteUserSystemAgreement
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxHeartbeats 1800000
public section

theorem weaken {α : Type} {readSet V : List Loc} {action : SailM α}
    (receipt : ActionRequires readSet action) (covers : ∀ l ∈ readSet, l ∈ V) :
    ActionRequires V action := by
  unfold ActionRequires
  intro W covered
  exact actionRequires_run receipt (fun l h => covered l (covers l h))

theorem accessCheck (op0 : BitVec 2) (op1 : BitVec 3) (crn crm : BitVec 4) (op2 : BitVec 3)
    (t : BitVec 5) (dir : BitVec 1) :
    ActionRequires accessCheckReads (AArch64_CheckSystemAccess op0 op1 crn crm op2 t dir) := by
  unfold ActionRequires
  intro V covers
  exact accessCheckFull_agreement covers op0 op1 crn crm op2 t dir

theorem accessThen {reads : List Loc} (op0 : BitVec 2) (op1 : BitVec 3) (crn crm : BitVec 4)
    (op2 : BitVec 3) (t : BitVec 5) (dir : BitVec 1) {action : SailM Unit}
    (step : ActionRequires reads action) :
    ActionRequires (accessCheckReads ++ reads) (do
      AArch64_CheckSystemAccess op0 op1 crn crm op2 t dir
      action) := by
  refine (actionRequires_closed (accessCheckReads ++ reads)).bind _ _ ?_ (fun _ => ?_)
  · exact weaken (accessCheck op0 op1 crn crm op2 t dir) (fun _ => List.mem_append_left _)
  · exact weaken step (fun _ => List.mem_append_right _)

theorem readUser {reads : List Loc}
    (query : ∀ a b c d e t, ActionRequires reads (AArch64_SysRegRead a b c d e t))
    (r : UserSysReg) (t : BitVec 5) :
    ActionRequires (accessCheckReads ++ reads) (UserSysOp.read r t).run := by
  unfold UserSysOp.run UserSysReg.access execute_aarch64_instrs_system_register_system
  exact accessThen _ _ _ _ _ _ _ (query _ _ _ _ _ _)

theorem writeUser {reads : List Loc}
    (set : ∀ a b c d e t, ActionRequires reads (AArch64_SysRegWrite a b c d e t))
    (r : UserSysReg) (t : BitVec 5) :
    ActionRequires (accessCheckReads ++ reads) (UserSysOp.write r t).run := by
  unfold UserSysOp.run UserSysReg.access execute_aarch64_instrs_system_register_system
  exact accessThen _ _ _ _ _ _ _ (set _ _ _ _ _ _)

theorem keyedUser {getReads setReads : List Loc}
    (query : ∀ a b c d e t, ActionRequires getReads (AArch64_SysRegRead a b c d e t))
    (set : ∀ a b c d e t, ActionRequires setReads (AArch64_SysRegWrite a b c d e t))
    (row : SysRow) (t : BitVec 5) :
    ActionRequires (accessCheckReads ++ if row.dir = .read then getReads else setReads)
      (UserSysOp.keyed row t).run := by
  unfold UserSysOp.run SysRow.run execute_aarch64_instrs_system_register_system
  by_cases h : row.dir = .read
  · simpa only [h, decide_true, ite_true, Bool.true_eq] using
      (accessThen row.op0 row.op1 row.crn row.crm row.op2 t 1#1
        (query row.op0.toNat row.op1.toNat row.crn.toNat row.crm.toNat row.op2.toNat t.toNat))
  · simpa only [h, decide_false, ite_false, Bool.false_eq_true] using
      (accessThen row.op0 row.op1 row.crn row.crm row.op2 t 0#1
        (set row.op0.toNat row.op1.toNat row.crn.toNat row.crm.toNat row.op2.toNat t.toNat))

theorem zvaUser {reads : List Loc}
    (zero : ∀ t, ActionRequires reads (AArch64_SysInstr 1 3 7 4 1 t))
    (t : BitVec 5) : ActionRequires (accessCheckReads ++ reads) (UserSysOp.dcZva t).run := by
  unfold UserSysOp.run execute_aarch64_instrs_system_sysops
  exact accessThen _ _ _ _ _ _ _ (zero t.toNat)

theorem pstateUser {reads : List Loc} (field : PSTATEField) (operand opCRM : BitVec 4)
    (op1 op2 : BitVec 3)
        (set : ActionRequires reads (execute_aarch64_instrs_system_register_cpsr field operand)) :
    ActionRequires (accessCheckReads ++ reads) (UserSysOp.msrImm op1 opCRM op2 field operand).run :=
      by
  unfold UserSysOp.run
  exact accessThen _ _ _ _ _ _ _ set


end
end IsaWitness.Std.UserView.ConcreteUserSystemAgreement
