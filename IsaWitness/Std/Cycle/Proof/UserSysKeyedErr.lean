/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.UserSysWriteErr
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Base.Schema.Defs

/-!
# Error calls of keyed EL0 register accesses (burn-5, pipeline A40 system ErrorCalls)

A keyed row (`SysRow`) carries `SysKeyEl0`: one of the six user registers, written only if writable. The keyed run
is the plain read or write of that register (`sysRow_run_eq_userSysReg`, here with the writable fact kept).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

theorem userSysReg_writable_cases {reg : UserSysReg} (h : reg.writable = true) :
    reg = .nzcv ∨ reg = .tpidr_el0 ∨ reg = .fpcr ∨ reg = .fpsr := by
  cases reg <;> simp_all [UserSysReg.writable]

/-- `MSR <reg>, Xt` under the write scope (`reg.writable`). -/
theorem userSysWrite_errorOK_of_writable {W : Footprint} {r u : State} (reg : UserSysReg) (t : BitVec 5)
    (h : reg.writable = true) (hi : ExecInvP W r u) :
    RunOK2 (fun _ => True) (fun v => projRegs v = projRegs r) (TakenRegs r)
      ((Call.userSys (.write reg t)).run u) :=
  userSysWrite_errorOK reg t (userSysReg_writable_cases h) hi

theorem sysRow_run_eq_userSysReg_w (row : SysRow) (t : BitVec 5) :
    ∃ r : UserSysReg, (row.dir = .read ∨ r.writable = true) ∧
      (Call.userSys (.keyed row t)).run =
        if row.dir = .read then (Call.userSys (.read r t)).run
        else (Call.userSys (.write r t)).run := by
  obtain ⟨r, hkey, hw⟩ := row.el0
  refine ⟨r, hw, ?_⟩
  have hop0 : row.op0 = r.op0 := by simp only [SysRow.op0, UserSysReg.op0, hkey]
  have hop1 : row.op1 = r.op1 := by simp only [SysRow.op1, UserSysReg.op1, hkey]
  have hcrn : row.crn = r.crn := by simp only [SysRow.crn, UserSysReg.crn, hkey]
  have hcrm : row.crm = r.crm := by simp only [SysRow.crm, UserSysReg.crm, hkey]
  have hop2 : row.op2 = r.op2 := by simp only [SysRow.op2, UserSysReg.op2, hkey]
  cases hdir : row.dir <;>
    simp only [Call.run, UserSysOp.run, SysRow.run, UserSysReg.access, hdir,
      hop0, hop1, hcrn, hcrm, hop2, ↓reduceIte, reduceCtorEq, decide_true, decide_false]

/-- A keyed MRS / MSR meets the terminal error obligation (no scope needed: the row certifies the access). -/
theorem userSysKeyed_errorOK {W : Footprint} {r u : State} (row : SysRow) (t : BitVec 5) (hi : ExecInvP W r u) :
    RunOK2 (fun _ => True) (fun v => projRegs v = projRegs r) (TakenRegs r)
      ((Call.userSys (.keyed row t)).run u) := by
  obtain ⟨reg, hw, he⟩ := sysRow_run_eq_userSysReg_w row t
  rw [he]
  by_cases hd : row.dir = .read
  · rw [if_pos hd]; exact userSysRead_errorOK reg t hi
  · rw [if_neg hd]
    exact userSysWrite_errorOK_of_writable reg t (hw.resolve_left hd) hi

end
end IsaWitness.Std.Cycle.Proof
