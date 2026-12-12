/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.UserSysFpErr
public import IsaWitness.Std.Cycle.Proof.S3UserSysReg
import all IsaWitness.Std.Cycle.Proof.S3UserSysReg
import all IsaWitness.Std.Cycle.Proof.S3UserSysRegBase
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import IsaWitness.Std.Kit.SysTableFpGate
import IsaWitness.Std.Kit.SysTableDispatch
import IsaWitness.Std.Arch.SysTableFp
import IsaWitness.Std.Base.Regs.GPR

/-!
# Error calls of the EL0 register writes (burn-5, pipeline A40 system ErrorCalls)

`MSR <reg>, Xt` for NZCV, TPIDR_EL0, FPCR, FPSR (`Call.userSys (.write r t)`, terminal). TPIDRRO_EL0 and DCZID_EL0
are not writable, which the scope (`PartTakenQ`) excludes.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView IsaWitness.Std.SysTable

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

theorem write_errorOK_of_auto {W : Footprint} {r u : State} (reg : UserSysReg) (t : BitVec 5)
    (hAuto : Tok r (AArch64_AutoGen_SysRegWrite EL0 reg.op0 reg.op1 reg.crn reg.op2 reg.crm t.toNat))
    (hi : ExecInvP W r u) :
    RunOK2 (fun _ => True) (fun v => projRegs v = projRegs r) (TakenRegs r) ((Call.userSys (.write reg t)).run u) := by
  have hu : ExecW r u := hi.1.1.1
  have hp := projRegs_of_execInvP hi
  have hU := ((cycleExecReady_iff u).1 hu.1).1.user
  change RunOK2 _ _ _ ((reg.access t false) u)
  unfold UserSysReg.access
  simp only [bind, EStateM.bind, checkSystemAccess_run hi.1, Bool.false_eq_true, ite_false]
  change RunOK2 _ _ _
    (AArch64_SysRegWrite reg.op0.toNat reg.op1.toNat reg.crn.toNat reg.crm.toNat reg.op2.toNat t.toNat u)
  obtain ⟨u', hr, hm, ht, hEq⟩ := sysRegWrite_eq_of_user_el0 reg t u hU
  rw [hEq]
  exact runOK2_true (hAuto u' (execW_same hr hm ht hu) ((projRegs_congr hr).trans hp))

theorem tok_nzcv_write {r : State} (t : BitVec 5) :
    Tok r (AArch64_AutoGen_SysRegWrite EL0 3#2 3#3 4#4 0#3 2#4 t.toNat) := by
  intro u hu _
  rw [autoGenWrite_nzcv EL0 t.toNat u]
  have hel0 : u.regs.PSTATE.EL = EL0 := ((cycleExecReady_iff u).1 hu.1).1.user.el0
  unfold NZCV_SysRegWrite_a24ec14709a57410
  simp only [bind, EStateM.bind, PreSail.readReg_apply, Register.PSTATE]
  change RunOK2 _ _ _ ((if u.regs.PSTATE.EL == EL0 then (_ : SailM Unit) else (_ : SailM Unit)) u)
  rw [hel0]
  simp only [EL0, beq_self_eq_true, ↓reduceIte, EStateM.bind,
    IsaWitness.Std.Regs.x_read64_total_spec t.toNat u t.isLt,
    PreSail.readReg_apply, PreSail.writeReg_apply]
  exact execW_of_frames .nzcv _ (frames_nzcv _ _ _ _)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hu

theorem tok_tpidr_write {r : State} (t : BitVec 5) :
    Tok r (AArch64_AutoGen_SysRegWrite EL0 3#2 3#3 13#4 2#3 0#4 t.toNat) := by
  intro u hu hp
  rw [autoGenWrite_tpidr EL0 t.toNat u]
  have hel0 : u.regs.PSTATE.EL = EL0 := ((cycleExecReady_iff u).1 hu.1).1.user.el0
  unfold TPIDR_EL0_SysRegWrite_0cc7097850c46a2a
  simp only [bind, EStateM.bind, PreSail.readReg_apply, Register.PSTATE,
    hel0, beq_self_eq_true, ↓reduceIte]
  refine tok_fgtTrap_branch _ _ _ (tok_of_tw (tw_bind (tw_xread t) fun v => fun w hw => ?_)) u hu hp
  refine ⟨_, _, rfl, ?_⟩
  simp only [PreSail.writeReg_apply]
  exact execW_of_frames (.bBitVec_64 .TPIDR_EL0) (Register.TPIDR_EL0.set v) (frames_tpidr_el0 v)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hw

theorem tok_fpcr_write {r : State} (t : BitVec 5) :
    Tok r (AArch64_AutoGen_SysRegWrite EL0 3#2 3#3 4#4 0#3 4#4 t.toNat) := by
  intro u hu hp
  have hel0 : u.regs.PSTATE.EL = EL0 := ((cycleExecReady_iff u).1 hu.1).1.user.el0
  rw [SysTable.Dispatch.fpcr_write, fpcrWrite_gate EL0 t u hel0]
  refine tok_fpGateRaw (tok_of_tw (tw_bind (tw_xread t) fun v => fun w hw => ?_)) u hu hp
  rw [fpcr_set]
  exact ⟨_, _, rfl, execW_of_frames (.field .FPCR) (fpcrPut (Mk_FPCR_Type v)) (fpcrWriteRow.put_frames _)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hw⟩

theorem tok_fpsr_write {r : State} (t : BitVec 5) :
    Tok r (AArch64_AutoGen_SysRegWrite EL0 3#2 3#3 4#4 1#3 4#4 t.toNat) := by
  intro u hu hp
  have hel0 : u.regs.PSTATE.EL = EL0 := ((cycleExecReady_iff u).1 hu.1).1.user.el0
  rw [SysTable.Dispatch.fpsr_write, fpsrWrite_gate EL0 t u hel0]
  refine tok_fpGateRaw (tok_of_tw (tw_bind (tw_xread t) fun v => fun w hw => ?_)) u hu hp
  refine ⟨_, _, rfl, ?_⟩
  simp only [PreSail.writeReg_apply]
  exact execW_of_frames (.field .FPSR) (fpsrPut (Mk_FPSR_Type v)) (fpsrWriteRow.put_frames _)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hw

/-- Every writable EL0 register write (`MSR <reg>, Xt`) meets the terminal error obligation. -/
theorem userSysWrite_errorOK {W : Footprint} {r u : State} (reg : UserSysReg) (t : BitVec 5)
    (hwr : reg = .nzcv ∨ reg = .tpidr_el0 ∨ reg = .fpcr ∨ reg = .fpsr) (hi : ExecInvP W r u) :
    RunOK2 (fun _ => True) (fun v => projRegs v = projRegs r) (TakenRegs r)
      ((Call.userSys (.write reg t)).run u) := by
  rcases hwr with rfl | rfl | rfl | rfl
  · exact write_errorOK_of_auto .nzcv t (tok_nzcv_write t) hi
  · exact write_errorOK_of_auto .tpidr_el0 t (tok_tpidr_write t) hi
  · exact write_errorOK_of_auto .fpcr t (tok_fpcr_write t) hi
  · exact write_errorOK_of_auto .fpsr t (tok_fpsr_write t) hi

end
end IsaWitness.Std.Cycle.Proof
