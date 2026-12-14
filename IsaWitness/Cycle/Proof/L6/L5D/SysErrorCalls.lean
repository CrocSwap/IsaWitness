/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.S3V2.SysCalls
public import IsaWitness.Cycle.Proof.S3V2.UserSysCallsT
public import IsaWitness.Cycle.Proof.S3V2.UserSysOtherGap
public import IsaWitness.Cycle.Proof.S3V2.StageBCfg357
public import IsaWitness.Cycle.Proof.S3V2.WritePState
public import IsaWitness.Cycle.Proof.L6.L5B.S3ProjQuietRun

@[expose] public noncomputable section

/-! # L6 Lane L5D (`M3`): `SysErrorCalls` — `Call.sys`/`userSys` via `PartTakenTerm` -/

open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof

namespace IsaWitness.Cycle.Proof.L6.L5D
set_option autoImplicit false

private theorem runOK2_weaken_ok_true {Is Iw E : State → Prop} {α : Type}
    {r : EStateM.Result (Sail.Error exception) State α}
    (h : RunOK2 Is Iw E r) : RunOK2 (fun _ => True) Iw E r := by
  cases r with
  | ok a s => trivial
  | error e s => cases e <;> exact h

private theorem runOK2_weaken_taken_call {Is Iw : State → Prop} {W : Footprint} {sX : State}
    {α : Type} {r : EStateM.Result (Sail.Error exception) State α}
    (h : RunOK2 Is Iw (ExcTakenDone W sX) r) : RunOK2 Is Iw (CallTaken W sX) r := by
  cases r with
  | ok a s => exact h
  | error e s =>
    cases e with
    | User eu =>
      refine ⟨h.1, ?_⟩
      have h2 := h.2
      by_cases ht : IsExceptionTaken eu = true
      · simp only [ht, ↓reduceIte] at h2 ⊢
        exact Or.inl h2
      · simp only [ht] at h2 ⊢
        exact h2
    | _ => exact h

/-- Existing S3V2 call-argument premises bundled for `[.sys, .userSys]` calls over an arbitrary
state `u` (no new premises). -/
def SysCallArgQ {α : Type} (u : State) (a : Call α) : Prop :=
  PartTakenQ u a ∧
  match a with
  | .sys op =>
      SysTagZeroScope op ∧
      (PartTakenTerm (Call.sys op) → (∀ f o, op ≠ .writePState f o) →
        LandScopeQImp u (.sys op) ∧ PmxevReadQ (.sys op))
  | .userSys op =>
      op = .hint .SystemHintOp_ESB → EsbCallFacts u.regs
  | _ => True

/-- Discharge `Call.sys op` for arbitrary `u` with `ExecInvW W sX u`, split on `PartTakenTerm`. -/
theorem sys_call_runOK2 (canon : InventoryWitnesses)
    [IsaWitness.ModelIface.ModelFacts.Kit.SysTableCore.Facts]
    [IsaWitness.ModelIface.Step.S3PStateWrite.Facts]
    (hSysSub : S3V2.SysCalls.SysCallsSubDispatchers canon)
    (hClosed : SysRegDispatchClosedPt357 canon)
    {W : Footprint} {sX u : State} (op : SysOp)
    (hC : GapCtx canon W sX) (hW : WriteFpOK W) (hWd : W.Pairwise Exception.Disj)
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hB : DataMemoryBacked sX)
    (hCfg : UserView.CycleInterruptEntryConfig u.regs) (hT : EL3TrapsAt W sX)
    (hI : ExecInvW W sX u) (hQ : SysCallArgQ u (.sys op))
    (hDcByVa : ∀ leaf ∈ dcByVaLeaves, SysLeafOK W sX leaf)
    (hZva : SysLeafOK W sX DC_ZVA_SysOpsWrite_4df78ae16ed9b1bc) :
    (¬ PartTakenTerm (Call.sys op) →
      RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.sys op).run u)) ∧
    (PartTakenTerm (Call.sys op) →
      RunOK2 (fun _ => True) (ExecW sX) (CallTaken W sX) ((Call.sys op).run u)) := by
  refine ⟨fun hNT => ?_, fun hTerm => ?_⟩
  · exact S3V2.SysCalls.sysCalls_gap_proved canon hSysSub op hC hNT hW hWd ha64 hI
      hQ.1 hQ.2.1 hDcByVa hZva
  · cases op with
    | writePState field operand =>
      have hPQ : field ∈ [.PSTATEField_SSBS, .PSTATEField_DIT, .PSTATEField_TCO,
          .PSTATEField_DAIFSet, .PSTATEField_DAIFClr] ∨ featureAt u.regs .FEAT_SME = true := by
        simpa only [PartTakenQ] using hQ.1
      exact runOK2_weaken_ok_true (runOK2_weaken_taken_call
        (S3V2.WritePState.sys_writePState_runOK2_proved field operand hI hPQ))
    | read op0 op1 crn crm op2 rt =>
      have hSub := hQ.2.2 hTerm (fun _ _ h => by cases h)
      exact runOK2_weaken_ok_true
        (S3V2.StageBCfg357.sysRegCallsT357_of_closedPt_proved hClosed
          (.read op0 op1 crn crm op2 rt) hC hTerm (fun _ _ h => by cases h)
          hW hWd ha64 hB hCfg hT hI ⟨hQ.1, hSub.1, hSub.2⟩)
    | write op0 op1 crn crm op2 rt =>
      have hSub := hQ.2.2 hTerm (fun _ _ h => by cases h)
      exact runOK2_weaken_ok_true
        (S3V2.StageBCfg357.sysRegCallsT357_of_closedPt_proved hClosed
          (.write op0 op1 crn crm op2 rt) hC hTerm (fun _ _ h => by cases h)
          hW hWd ha64 hB hCfg hT hI ⟨hQ.1, hSub.1, hSub.2⟩)
    | _ => exact absurd hTerm (by simp [PartTakenTerm])

/-- Discharge `Call.userSys op` (non-`timedWait`) for arbitrary `u` with `ExecInvW W sX u`,
split on `PartTakenTerm`. -/
theorem userSys_call_runOK2 (canon : InventoryWitnesses)
    [IsaWitness.ModelIface.ModelFacts.Kit.SysTableCore.Facts]
    [IsaWitness.ModelIface.Step.S3PStateWrite.Facts]
    (hEsbCall : S3V2F.hintEsbCall_runOK2)
    (hUserSub : S3V2.UserSysCallsT.UserSysCallsTSubDispatchers)
    {W : Footprint} {sX u : State} (op : UserSysOp)
    (hne : ∀ tw, op ≠ .timedWait tw)
    (hC : GapCtx canon W sX) (hW : WriteFpOK W) (hWd : W.Pairwise Exception.Disj)
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hB : DataMemoryBacked sX)
    (hCfg : UserView.CycleInterruptEntryConfig u.regs) (hT : EL3TrapsAt W sX)
    (hI : ExecInvW W sX u) (hQ : SysCallArgQ u (.userSys op))
    (hZva : SysLeafOK W sX DC_ZVA_SysOpsWrite_4df78ae16ed9b1bc) :
    (¬ PartTakenTerm (Call.userSys op) →
      RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.userSys op).run u)) ∧
    (PartTakenTerm (Call.userSys op) →
      RunOK2 (fun _ => True) (ExecW sX) (CallTaken W sX) ((Call.userSys op).run u)) := by
  refine ⟨fun hNT => ?_, fun hTerm => ?_⟩
  · exact S3V2.UserSysOtherGap.userSysOtherCalls_gap_proved op hne hNT hI hZva
  · have hWP : ∀ f o, PartTakenQ u (.sys (.writePState f o)) →
        RunOK2 (ExecW sX) (ExecW sX) (CallTaken W sX) ((Call.sys (.writePState f o)).run u) := by
      intro f o hPQ
      exact runOK2_weaken_taken_call
        (S3V2.WritePState.sys_writePState_runOK2_proved f o hI
          (by simpa only [PartTakenQ] using hPQ))
    exact runOK2_weaken_ok_true
      (S3V2.UserSysCallsT.userSysCallsT_gap_proved canon hEsbCall hUserSub op hC hTerm
        hW hWd ha64 hB hCfg hT hI hQ.1 hWP hQ.2)

/-- Unified `ErrorCalls`-shaped theorem for `[.sys, .userSys]` via `PartTakenTerm` over arbitrary
states `u` satisfying `ExecInvW W sX u` under existing S3V2 premises. -/
theorem sysErrorCalls (canon : InventoryWitnesses)
    [IsaWitness.ModelIface.ModelFacts.Kit.SysTableCore.Facts]
    [IsaWitness.ModelIface.Step.S3PStateWrite.Facts]
    (hSysSub : S3V2.SysCalls.SysCallsSubDispatchers canon)
    (hClosed : SysRegDispatchClosedPt357 canon)
    (hEsbCall : S3V2F.hintEsbCall_runOK2)
    (hUserSub : S3V2.UserSysCallsT.UserSysCallsTSubDispatchers)
    {W : Footprint} {sX : State}
    (hC : GapCtx canon W sX) (hW : WriteFpOK W) (hWd : W.Pairwise Exception.Disj)
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hB : DataMemoryBacked sX)
    (hT : EL3TrapsAt W sX)
    (hDcByVa : ∀ leaf ∈ dcByVaLeaves, SysLeafOK W sX leaf)
    (hZva : SysLeafOK W sX DC_ZVA_SysOpsWrite_4df78ae16ed9b1bc) :
    ∀ {α : Type} (a : Call α) u, a.kind ∈ [CallKind.sys, .userSys] →
      ExecInvW W sX u → UserView.CycleInterruptEntryConfig u.regs → SysCallArgQ u a →
      (¬ PartTakenTerm a →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((a.run : SailM α) u)) ∧
      (PartTakenTerm a →
        RunOK2 (fun _ => True) (ExecW sX) (CallTaken W sX) ((a.run : SailM α) u)) := by
  intro α a u hk hI hCfg hQ
  cases a with
  | sys op =>
    exact sys_call_runOK2 canon hSysSub hClosed op hC hW hWd ha64 hB hCfg hT hI hQ hDcByVa hZva
  | userSys op =>
    have hne : ∀ tw, op ≠ .timedWait tw := by
      intro tw heq
      subst heq
      simp [Call.kind] at hk
    exact userSys_call_runOK2 canon hEsbCall hUserSub op hne hC hW hWd ha64 hB hCfg hT hI hQ hZva
  | mem op => cases op <;> simp [Call.kind, Mem.Call.kind] at hk
  | exc e => cases e <;> simp [Call.kind, Exc.kind] at hk
  | _ => simp [Call.kind] at hk

/-- Corollary over `ExecInvP W sX u` (extracting `ExecInvW W sX u` via `hi.1`). -/
theorem sysErrorCalls_execInvP (canon : InventoryWitnesses)
    [IsaWitness.ModelIface.ModelFacts.Kit.SysTableCore.Facts]
    [IsaWitness.ModelIface.Step.S3PStateWrite.Facts]
    (hSysSub : S3V2.SysCalls.SysCallsSubDispatchers canon)
    (hClosed : SysRegDispatchClosedPt357 canon)
    (hEsbCall : S3V2F.hintEsbCall_runOK2)
    (hUserSub : S3V2.UserSysCallsT.UserSysCallsTSubDispatchers)
    {W : Footprint} {sX : State}
    (hC : GapCtx canon W sX) (hW : WriteFpOK W) (hWd : W.Pairwise Exception.Disj)
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hB : DataMemoryBacked sX)
    (hT : EL3TrapsAt W sX)
    (hDcByVa : ∀ leaf ∈ dcByVaLeaves, SysLeafOK W sX leaf)
    (hZva : SysLeafOK W sX DC_ZVA_SysOpsWrite_4df78ae16ed9b1bc) :
    ∀ {α : Type} (a : Call α) u, a.kind ∈ [CallKind.sys, .userSys] →
      L5B.ExecInvP W sX u → UserView.CycleInterruptEntryConfig u.regs → SysCallArgQ u a →
      (¬ PartTakenTerm a →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((a.run : SailM α) u)) ∧
      (PartTakenTerm a →
        RunOK2 (fun _ => True) (ExecW sX) (CallTaken W sX) ((a.run : SailM α) u)) :=
  fun a u hk hi hCfg hQ =>
    sysErrorCalls canon hSysSub hClosed hEsbCall hUserSub hC hW hWd ha64 hB hT hDcByVa hZva
      a u hk hi.1 hCfg hQ

end IsaWitness.Cycle.Proof.L6.L5D
