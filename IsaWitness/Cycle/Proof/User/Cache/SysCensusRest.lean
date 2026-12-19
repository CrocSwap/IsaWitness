/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Structure.SysErrorCalls
public import IsaWitness.Cycle.Proof.S3V2.TimedWait
public import IsaWitness.Cycle.Proof.S3V2.HintEsb

@[expose] public noncomputable section

/-! # User Lane L3B (`M7`): `SysCensusRest` — all sys/userSys calls except ESB & DC ZVA (Row 336) -/

open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Cycle.Proof.User.Structure

namespace IsaWitness.Cycle.Proof.User.Cache
set_option autoImplicit false

private theorem runOK2_ok_true_sc {Is Iw E : State → Prop} {α : Type}
    {r : EStateM.Result (Sail.Error exception) State α}
    (h : RunOK2 Is Iw E r) : RunOK2 (fun _ => True) Iw E r := by
  cases r with
  | ok _ _ => trivial
  | error e _ => cases e <;> exact h

private theorem runOK2_taken_call_sc {Is Iw : State → Prop} {W : Footprint} {sX : State}
    {α : Type} {r : EStateM.Result (Sail.Error exception) State α}
    (h : RunOK2 Is Iw (ExcTakenDone W sX) r) : RunOK2 Is Iw (CallTaken W sX) r := by
  cases r with
  | ok _ _ => exact h
  | error e _ =>
    cases e with
    | User eu =>
      refine ⟨h.1, ?_⟩
      have h2 := h.2
      by_cases ht : IsExceptionTaken eu = true <;> simp only [ht, ↓reduceIte] at h2 ⊢
      · exact Or.inl h2
      · exact h2
    | _ => exact h

/-- **D1167 `SysCensusRest` (Row 336)**: per-call census discharge for ALL `Call.sys op` and ALL
`Call.userSys op` (including `timedWait`) excluding only `ESB` and `DC ZVA`, split by
`PartTakenTerm`. -/
theorem sysCensusRest (canon : InventoryWitnesses)
    [IsaWitness.ModelIface.ModelFacts.Kit.SysTableCore.Facts]
    [IsaWitness.ModelIface.Step.S3PStateWrite.Facts]
    [IsaWitness.ModelIface.Step.S3TimedWait.Facts]
    [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
    [IsaWitness.ModelIface.Arch.S3El3Traps.Facts]
    [IsaWitness.ModelIface.Arch.S3Esb.Facts]
    (hSysSub : S3V2.SysCalls.SysCallsSubDispatchers canon)
    (hClosed : SysRegDispatchClosedPt357 canon)
    (hUserSub : S3V2.UserSysCallsT.UserSysCallsTSubDispatchers)
    {W : Footprint} {sX u : State}
    (hC : GapCtx canon W sX) (hW : WriteFpOK W) (hWd : W.Pairwise Exception.Disj)
    (hWait : ∀ l ∈ waitStateLocs, l ∈ W)
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hB : DataMemoryBacked sX)
    (hCfg : UserView.CycleInterruptEntryConfig u.regs) (hT : EL3TrapsAt W sX)
    (hI : ExecInvW W sX u)
    (hDcByVa : ∀ leaf ∈ dcByVaLeaves, SysLeafOK W sX leaf)
    (hZva : SysLeafOK W sX DC_ZVA_SysOpsWrite_4df78ae16ed9b1bc) :
    (∀ op : SysOp, SysCallArgQ u (.sys op) →
      (¬ PartTakenTerm (Call.sys op) →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.sys op).run u)) ∧
      (PartTakenTerm (Call.sys op) →
        RunOK2 (fun _ => True) (ExecW sX) (CallTaken W sX) ((Call.sys op).run u))) ∧
    (∀ op : UserSysOp, op ≠ .hint .SystemHintOp_ESB → (∀ t, op ≠ .dcZva t) →
      PartTakenQ u (.userSys op) →
      (¬ PartTakenTerm (Call.userSys op) →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.userSys op).run u)) ∧
      (PartTakenTerm (Call.userSys op) →
        RunOK2 (fun _ => True) (ExecW sX) (CallTaken W sX) ((Call.userSys op).run u))) := by
  refine ⟨fun op hQ => sys_call_runOK2 canon hSysSub hClosed op hC hW hWd ha64 hB hCfg hT hI hQ
      hDcByVa hZva, ?_⟩
  intro op hNotEsb hNotZva hQ
  have hWP : ∀ f o, PartTakenQ u (.sys (.writePState f o)) →
      RunOK2 (ExecW sX) (ExecW sX) (CallTaken W sX) ((Call.sys (.writePState f o)).run u) :=
    fun f o hPQ => runOK2_taken_call_sc (S3V2.WritePState.sys_writePState_runOK2_proved f o hI
      (by simpa only [PartTakenQ] using hPQ))
  cases op with
  | timedWait tw =>
    refine ⟨fun _ => S3V2.TimedWait.timedWait_runOK2_el3_proved hW hWd hWait ha64 hI hT tw,
      fun hTerm => absurd hTerm (by simp [PartTakenTerm])⟩
  | dcZva t => exact absurd rfl (hNotZva t)
  | read a b =>
    refine ⟨fun hNT => absurd (by trivial : PartTakenTerm (Call.userSys (.read a b))) hNT,
      fun hTerm => runOK2_ok_true_sc (S3V2.UserSysCallsT.userSysCallsT_gap_proved canon
        S3V2.HintEsb.hintEsbCall_runOK2_proved hUserSub (.read a b) hC hTerm
        hW hWd ha64 hB hCfg hT hI hQ hWP (fun h => by cases h))⟩
  | write a b =>
    refine ⟨fun hNT => absurd (by trivial : PartTakenTerm (Call.userSys (.write a b))) hNT,
      fun hTerm => runOK2_ok_true_sc (S3V2.UserSysCallsT.userSysCallsT_gap_proved canon
        S3V2.HintEsb.hintEsbCall_runOK2_proved hUserSub (.write a b) hC hTerm
        hW hWd ha64 hB hCfg hT hI hQ hWP (fun h => by cases h))⟩
  | msrImm a b c d e =>
    refine ⟨fun hNT => absurd (by trivial : PartTakenTerm (Call.userSys (.msrImm a b c d e))) hNT,
      fun hTerm => runOK2_ok_true_sc (S3V2.UserSysCallsT.userSysCallsT_gap_proved canon
        S3V2.HintEsb.hintEsbCall_runOK2_proved hUserSub (.msrImm a b c d e) hC hTerm
        hW hWd ha64 hB hCfg hT hI hQ hWP (fun h => by cases h))⟩
  | keyed a b =>
    refine ⟨fun hNT => absurd (by trivial : PartTakenTerm (Call.userSys (.keyed a b))) hNT,
      fun hTerm => runOK2_ok_true_sc (S3V2.UserSysCallsT.userSysCallsT_gap_proved canon
        S3V2.HintEsb.hintEsbCall_runOK2_proved hUserSub (.keyed a b) hC hTerm
        hW hWd ha64 hB hCfg hT hI hQ hWP (fun h => by cases h))⟩
  | hint h =>
    refine ⟨fun hNT => absurd (by trivial : PartTakenTerm (Call.userSys (.hint h))) hNT,
      fun hTerm => runOK2_ok_true_sc (S3V2.UserSysCallsT.userSysCallsT_gap_proved canon
        S3V2.HintEsb.hintEsbCall_runOK2_proved hUserSub (.hint h) hC hTerm
        hW hWd ha64 hB hCfg hT hI hQ hWP (fun heq => absurd heq hNotEsb))⟩

/-- Compatibility alias for `UserDcZvaGeneral` export. -/
theorem sysCensusRest_userSys : type_of% (@sysCensusRest) := @sysCensusRest

end IsaWitness.Cycle.Proof.User.Cache
