/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3UserSysRegW0
public import IsaWitness.Std.Cycle.Proof.S3UserSysRegW1
public import IsaWitness.Std.Cycle.Proof.S3UserSysRegW2
public import IsaWitness.Std.Cycle.Proof.S3UserSysRegW3
public import IsaWitness.Std.Cycle.Proof.S3UserSysRegW4
public import IsaWitness.Std.Cycle.Proof.S3UserSysRegW5
import all IsaWitness.Std.Cycle.Proof.S3UserSysRegBase
public import IsaWitness.Std.Cycle.Proof.S3WriteFpSee
public import IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
public import IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
public import IsaWitness.Std.Cycle.Proof.S3Exact
import all IsaWitness.Std.Cycle.Proof.S3Exact
public import IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
public import IsaWitness.Std.Cycle.Kit.Pilot.Internal.ExecInvSat
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ExecInvSat
import all IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
public import IsaWitness.Std.Kit.Debug.Internal.SysTablePmu
import all IsaWitness.Std.Kit.Debug.Internal.SysTablePmu
public import IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Model.SimdAccess
public import IsaWitness.Std.Model.Run
import all IsaWitness.Std.Model.Run
import IsaWitness.Std.Base.Regs.GPR

/-!
# S3 Gap 12 (`AArch64_CheckSystemAccess` & non-FP `UserSysOp.read` / `UserSysOp.write`)

1. `ps_checkSystemAccess`: `AArch64_CheckSystemAccess` is a pure no-op (`Ps W sX`) under `ExecFrame`
   (`HaveTME () = false`). Shared by all `UserSysOp` constructors (`read`, `write`, `keyed`, `dcZva`, `msrImm`).
2. `userSysRead_nzcv_pt`, `userSysRead_tpidr_pt`, `userSysRead_tpidrro_pt`, `userSysRead_dczid_pt`:
   terminal-call `Pt W sX` obligations for the 4 non-FP `UserSysReg` reads.
3. `userSysWrite_nzcv_pt`, `userSysWrite_tpidr_pt`:
   terminal-call `Pt W sX` obligations for the 2 writable non-FP `UserSysReg` writes.
4. `s3_userSysReg_sat`: non-vacuous witness on `execInv_pilot`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section
private theorem sysRegWrite_eq_of_user_el0 (r : UserSysReg) (t : BitVec 5) (s : IsaWitness.Std.State)
    (hU : Debug.UserCtx s) :
    ∃ s' : IsaWitness.Std.State,
      s'.regs = s.regs ∧ s'.mem = s.mem ∧ s'.tags = s.tags ∧
      AArch64_SysRegWrite r.op0.toNat r.op1.toNat r.crn.toNat r.crm.toNat r.op2.toNat t.toNat s =
        AArch64_AutoGen_SysRegWrite EL0 r.op0 r.op1 r.crn r.op2 r.crm t.toNat s' := by
  cases r
  · exact sysRegWrite_eq_case0 t s hU
  · exact sysRegWrite_eq_case1 t s hU
  · exact sysRegWrite_eq_case2 t s hU
  · exact sysRegWrite_eq_case3 t s hU
  · exact sysRegWrite_eq_case4 t s hU
  · exact sysRegWrite_eq_case5 t s hU

theorem pt_sysRegWrite_of_autoGen {W : Footprint} {sX : IsaWitness.Std.State}
    (r : UserSysReg) (t : BitVec 5)
    (hAuto : Pt W sX (AArch64_AutoGen_SysRegWrite EL0 r.op0 r.op1 r.crn r.op2 r.crm t.toNat)) :
    Pt W sX (Call.userSys (.write r t)).run := by
  refine pt_bind_ps_pt (ps_checkSystemAccess W sX _ _ _ _ _ _ _) fun _ => ?_
  refine pt_iff.2 fun u hI => ?_
  have hU := ((cycleExecReady_iff u).1 hI.1.1.1).1.user
  obtain ⟨u', hr, hm, ht, hEq⟩ := sysRegWrite_eq_of_user_el0 r t u hU
  change RunOK2 (ExecW sX) (ExecW sX) (ExcTakenDone W sX)
    (AArch64_SysRegWrite r.op0.toNat r.op1.toNat r.crn.toNat r.crm.toNat r.op2.toNat t.toNat u)
  rw [hEq]
  exact pt_iff.1 hAuto u' (execInvW_same hr hm ht hI)

private theorem frames_tpidr_el0 (v : BitVec 64) :
    Footprint.Frames [.bBitVec_64 .TPIDR_EL0] (Register.TPIDR_EL0.set v) := by
  intro r
  cases r
  simp only [Footprint.restore, List.foldl_cons, List.foldl_nil, Loc.copy,
    Register.TPIDR_EL0, Regs.ref_BitVec_64]
  congr 1
  funext k
  by_cases hk : k = .TPIDR_EL0
  · subst hk; simp only [RegMap.set, ↓reduceIte]
  · simp only [RegMap.set, hk, ↓reduceIte]

private theorem frames_nzcv (n z c v : BitVec 1) :
    Footprint.Frames [.nzcv]
      (fun r => { r with PSTATE := { r.PSTATE with N := n, Z := z, C := c, V := v } }) := by
  intro r
  cases r
  simp only [Footprint.restore, List.foldl_cons, List.foldl_nil, Loc.copy]

/-- `MSR NZCV, Xt`: writes `PSTATE.{N,Z,C,V}` from `Xt[31:28]`, preserving `ExecW sX` (`Pt`). -/
theorem userSysWrite_nzcv_pt (W : Footprint) (sX : IsaWitness.Std.State) (t : BitVec 5) :
    Pt W sX (Call.userSys (.write .nzcv t)).run := by
  refine pt_sysRegWrite_of_autoGen .nzcv t ?_
  refine pt_iff.2 fun u hI => ?_
  have hEq := autoGenWrite_nzcv EL0 t.toNat u
  change RunOK2 (ExecW sX) (ExecW sX) (ExcTakenDone W sX)
    (AArch64_AutoGen_SysRegWrite EL0 3#2 3#3 4#4 0#3 2#4 t.toNat u)
  rw [hEq]
  have hel0 : u.regs.PSTATE.EL = EL0 := ((cycleExecReady_iff u).1 hI.1.1.1).1.user.el0
  unfold NZCV_SysRegWrite_a24ec14709a57410
  simp only [bind, EStateM.bind, PreSail.readReg_apply, Register.PSTATE]
  change RunOK2 (ExecW sX) (ExecW sX) (ExcTakenDone W sX)
    ((if u.regs.PSTATE.EL == EL0 then (_ : SailM Unit) else (_ : SailM Unit)) u)
  rw [hel0]
  simp only [EL0, beq_self_eq_true, ↓reduceIte, EStateM.bind,
    IsaWitness.Std.Regs.x_read64_total_spec t.toNat u t.isLt,
    PreSail.readReg_apply, PreSail.writeReg_apply]
  exact execW_of_frames .nzcv _ (frames_nzcv _ _ _ _)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hI.1.1

/-- `MSR TPIDR_EL0, Xt`: optional EL2 FGT trap (`AArch64_SystemAccessTrap EL2 0x18`) or write `TPIDR_EL0` (`Pt`). -/
theorem userSysWrite_tpidr_pt {W : Footprint} (hW : WriteFpOK W) {sX : IsaWitness.Std.State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (t : BitVec 5) :
    Pt W sX (Call.userSys (.write .tpidr_el0 t)).run := by
  refine pt_sysRegWrite_of_autoGen .tpidr_el0 t ?_
  refine pt_iff.2 fun u hI => ?_
  have hEq := autoGenWrite_tpidr EL0 t.toNat u
  change RunOK2 (ExecW sX) (ExecW sX) (ExcTakenDone W sX)
    (AArch64_AutoGen_SysRegWrite EL0 3#2 3#3 13#4 2#3 0#4 t.toNat u)
  rw [hEq]
  have hel0 : u.regs.PSTATE.EL = EL0 := ((cycleExecReady_iff u).1 hI.1.1.1).1.user.el0
  unfold TPIDR_EL0_SysRegWrite_0cc7097850c46a2a
  simp only [bind, EStateM.bind, PreSail.readReg_apply, Register.PSTATE,
    hel0, beq_self_eq_true, ↓reduceIte]
  exact pt_iff.1 (pt_fgtTrap_branch hW ha64 _ _ _
    (pt_bind_ps_pt (ps_x_read64 W sX t) fun v =>
      pt_iff.2 fun w hIw => by
        simp only [PreSail.writeReg_apply]
        exact execW_of_frames (.bBitVec_64 .TPIDR_EL0) (Register.TPIDR_EL0.set v) (frames_tpidr_el0 v)
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          hIw.1.1)) u hI

/-! ## Non-vacuous witness -/

/-- Non-vacuous witness exercising `userSysRead_nzcv_pt` and `userSysWrite_tpidr_pt` on `execInv_pilot`. -/
theorem s3_userSysReg_sat :
    ∃ sX : IsaWitness.Std.State,
      RunOK2 (ExecW sX) (ExecW sX) (ExcTakenDone [.bInt .SEE] sX)
        ((Call.userSys (.read .nzcv 0#5)).run sX) ∧
      RunOK2 (ExecW sX) (ExecW sX) (ExcTakenDone [.bInt .SEE] sX)
        ((Call.userSys (.write .tpidr_el0 0#5)).run sX) := by
  obtain ⟨sX, hExec⟩ := execInv_pilot
  have ha64 : sX.regs.PSTATE.nRW = 0#1 := hExec.1.1.1.user.aarch64
  have hW : WriteFpOK [.bInt .SEE] := writeFpOK_SEE
  have hStart : ExecInvW [.bInt .SEE] sX sX := ⟨hExec, Exception.restore_self [.bInt .SEE] sX.regs⟩
  exact ⟨sX,
    pt_iff.1 (userSysRead_nzcv_pt _ sX 0#5) sX hStart,
    pt_iff.1 (userSysWrite_tpidr_pt hW ha64 0#5) sX hStart⟩


end

end IsaWitness.Std.Cycle.Proof
