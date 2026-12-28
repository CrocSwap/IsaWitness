/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.SvcOnly.SystemHints

@[expose] public section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Release.Export.FormInventory IsaWitness.Release.Export.InstructionFacts
open IsaWitness.Release.Export.Faults
open IsaWitness.ModelIface.Model
open IsaWitness.ModelIface.Step.S3UserSysCallsTSub
namespace IsaWitness.Release.Export.SvcOnly
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000
local instance : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier

private theorem trap07 {W : Footprint} {x : State} : Trap07OK W x NonSvcExit := by
  intro v target ec hv hec route
  exact trapAll_nonSvc target ec (route.imp_right Or.inl)
    (hec.imp_right (fun h => .inl h)) v hv

private theorem trapFP3 {W : Footprint} {x : State} : FpEl3OK W x NonSvcExit := by
  intro v hv _ _
  exact trapAll_nonSvc _ _ (.inr (.inr rfl)) (.inr (.inl rfl)) v hv

private theorem userRead {W : Footprint} {x u : State} (hi : ExecInvW W x u)
    (r : UserSysReg) (t : BitVec 5) :
    RunOK2 (ExecW x) (ExecW x) NonSvcExit ((Call.userSys (.read r t)).run u) :=
  systemStepOK (IsaWitness.ModelIface.Step.Export.S3UserSysCallsTSub.facts.userSysRead_step
    trap024_nonSvc trap07 trapFP3 hi r t)

private theorem userWrite {W : Footprint} {x u : State} (hi : ExecInvW W x u)
    (r : UserSysReg) (hw : r.writable = true) (t : BitVec 5) :
    RunOK2 (ExecW x) (ExecW x) NonSvcExit ((Call.userSys (.write r t)).run u) :=
  systemStepOK (IsaWitness.ModelIface.Step.Export.S3UserSysCallsTSub.facts.userSysWrite_step
    trap024_nonSvc trap07 trapFP3 hi r hw t)

private theorem keyed {W : Footprint} {sX u : State} (hI : ExecInvW W sX u)
    (row : SysRow) (t : BitVec 5) :
    RunOK2 (ExecW sX) (ExecW sX) NonSvcExit ((Call.userSys (.keyed row t)).run u) := by
  obtain ⟨r, hkey, hdir⟩ := row.el0
  have hop0 : row.op0 = r.op0 := by simp only [SysRow.op0, UserSysReg.op0, hkey]
  have hop1 : row.op1 = r.op1 := by simp only [SysRow.op1, UserSysReg.op1, hkey]
  have hcrn : row.crn = r.crn := by simp only [SysRow.crn, UserSysReg.crn, hkey]
  have hcrm : row.crm = r.crm := by simp only [SysRow.crm, UserSysReg.crm, hkey]
  have hop2 : row.op2 = r.op2 := by simp only [SysRow.op2, UserSysReg.op2, hkey]
  cases hd : row.dir with
  | read =>
    have hEq : (Call.userSys (.keyed row t)).run = (Call.userSys (.read r t)).run := by
      simp only [Call.run, UserSysOp.run, SysRow.run, UserSysReg.access, hd,
        hop0, hop1, hcrn, hcrm, hop2, ↓reduceIte, decide_true]
    rw [hEq]
    exact userRead hI r t
  | write =>
    have hw : r.writable = true :=
      hdir.resolve_left (by rw [hd]; exact fun h => SysDir.noConfusion h)
    have hEq : (Call.userSys (.keyed row t)).run = (Call.userSys (.write r t)).run := by
      simp only [Call.run, UserSysOp.run, SysRow.run, UserSysReg.access, hd,
        hop0, hop1, hcrn, hcrm, hop2, ↓reduceIte, reduceCtorEq, decide_false]
    rw [hEq]
    exact userWrite hI r hw t

theorem userZva {W : Footprint} {r u : State}
    (gap : GapCtx fullInventory W r) (hi : ExecInvW W r u) (t : BitVec 5) :
    RunOK2 (ExecInvW W r) (ExecW r) NonSvcExit
      ((Call.userSys (.dcZva t)).run u) := by
  have hc := IsaWitness.Std.SysTable.checkSystemAccess_off 1#2 3#3 7#4 4#4 1#3 t 0#1 u
    hi.1.1.2.1.1.2.1
  have eq : (Call.userSys (.dcZva t)).run u =
      DC_ZVA_SysOpsWrite_4df78ae16ed9b1bc u.regs.PSTATE.EL 1#2 3#3 7#4 1#3 4#4 t.toNat u := by
    change (AArch64_CheckSystemAccess 1#2 3#3 7#4 4#4 1#3 t 0#1 >>= fun _ =>
      (ArmFull.readReg Register.PSTATE >>= fun ps =>
        DC_ZVA_SysOpsWrite_4df78ae16ed9b1bc ps.EL 1#2 3#3 7#4 1#3 4#4 t.toNat : SailM Unit))
      u = _
    simp only [Bind.bind, EStateM.bind, hc]
    rfl
  rw [eq]
  obtain ⟨ram, mte, block⟩ := SysErrorCalls.dcInputs gap
  exact systemStepOK (zvaStep ram mte block trap024_nonSvc u.regs.PSTATE.EL
    1#2 3#3 7#4 1#3 4#4 t.toNat ⟨Int.natCast_nonneg _, by have := t.isLt; omega⟩ u hi)

private theorem msrImm_runOK2 [IsaWitness.ModelIface.ModelFacts.Kit.SysTableCore.Facts]
    {W : Footprint} {sX u : State} (hI : ExecInvW W sX u)
    (op1 : BitVec 3) (crm : BitVec 4) (op2 : BitVec 3)
    (f : ArmFull.PSTATEField) (o : BitVec 4)
    (hWP : RunOK2 (ExecW sX) (ExecW sX) NonSvcExit
      ((Call.sys (.writePState f o)).run u)) :
    RunOK2 (ExecW sX) (ExecW sX) NonSvcExit
      ((Call.userSys (.msrImm op1 crm op2 f o)).run u) := by
  have hNoTme : featureAt u.regs .FEAT_TME = false := hI.1.1.2.1.1.2.1
  have hc := IsaWitness.ModelIface.ModelFacts.Kit.SysTableCore.Facts.checkSystemAccess_off
    0#2 op1 4#4 crm op2 31#5 0#1 u hNoTme
  change RunOK2 (ExecW sX) (ExecW sX) NonSvcExit
    ((ArmFull.Functions.AArch64_CheckSystemAccess 0#2 op1 4#4 crm op2 31#5 0#1 >>= fun _ =>
      ArmFull.Functions.execute_aarch64_instrs_system_register_cpsr f o) u)
  simp only [Bind.bind, EStateM.bind, hc]
  exact hWP


theorem userSystem {W : Footprint} {x u : State} (gap : GapCtx fullInventory W x)
    (cfg : CfgScope x) (dis : W.Pairwise Exception.Disj)
    (ic : CycleInterruptEntryConfig u.regs) (op : UserSysOp)
    (hk : (Call.userSys op).kind ∈ systems) (hi : ExecInvW W x u)
    (hq : ErrorCallQ u (.userSys op)) (hs : EsbRunR W x u (.userSys op)) :
    callPost W x u (.userSys op) := by
  cases op with
  | read r t => exact ⟨fun h => absurd trivial h, fun _ => userRead hi r t⟩
  | write r t => exact ⟨fun h => absurd trivial h, fun _ => userWrite hi r hq.scope t⟩
  | keyed row t => exact ⟨fun h => absurd trivial h, fun _ => keyed hi row t⟩
  | hint h => exact ⟨fun n => absurd trivial n, fun _ => systemHints hi dis ic h hq hs⟩
  | dcZva t => exact ⟨fun _ => userZva gap hi t, fun h => h.elim⟩
  | timedWait tw => simp [Call.kind, systems] at hk
  | msrImm op1 crm op2 f o =>
    have q : ErrorCallQ u (.sys (.writePState f o)) := by
      exact ⟨⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩, hq.2.1, trivial⟩
    exact ⟨fun h => absurd trivial h, fun _ => msrImm_runOK2 hi op1 crm op2 f o
      ((systemOps gap cfg (.writePState f o) hi q).2 trivial)⟩

end IsaWitness.Release.Export.SvcOnly
