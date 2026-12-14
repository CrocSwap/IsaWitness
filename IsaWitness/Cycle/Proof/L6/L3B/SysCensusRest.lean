/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.L6.L5D.SysEsbScope

@[expose] public noncomputable section

/-! # L6 Lane L3B (`M7`): `SysCensusRest` — EL0 UserSys calls excluding ESB & DC ZVA (Row 336) -/

open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Cycle.Proof.L6.L5D

namespace IsaWitness.Cycle.Proof.L6.L3B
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
      by_cases ht : IsExceptionTaken eu = true
      · simp only [ht, ↓reduceIte] at h2 ⊢
        exact Or.inl h2
      · simp only [ht] at h2 ⊢
        exact h2
    | _ => exact h

/-- Any `UserSysOp` excluding `ESB`, `DC ZVA`, and `timedWait` is terminal (`PartTakenTerm`) and
discharged directly over arbitrary states `u` satisfying `ExecInvW W sX u` under existing S3V2
premises (no `EsbCallFacts` or `DC_ZVA` leaf hypothesis needed). -/
theorem sysCensusRest_userSys (canon : InventoryWitnesses)
    [IsaWitness.ModelIface.ModelFacts.Kit.SysTableCore.Facts]
    [IsaWitness.ModelIface.Step.S3PStateWrite.Facts]
    [IsaWitness.ModelIface.Arch.S3Esb.Facts]
    (hUserSub : S3V2.UserSysCallsT.UserSysCallsTSubDispatchers)
    {W : Footprint} {sX u : State} (op : UserSysOp)
    (hNotEsb : op ≠ .hint .SystemHintOp_ESB)
    (hNotZva : ∀ t, op ≠ .dcZva t)
    (hNotTw : ∀ tw, op ≠ .timedWait tw)
    (hC : GapCtx canon W sX) (hW : WriteFpOK W) (hWd : W.Pairwise Exception.Disj)
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hB : DataMemoryBacked sX)
    (hCfg : UserView.CycleInterruptEntryConfig u.regs) (hT : EL3TrapsAt W sX)
    (hI : ExecInvW W sX u) (hQ : PartTakenQ u (.userSys op)) :
    RunOK2 (fun _ => True) (ExecW sX) (CallTaken W sX) ((Call.userSys op).run u) := by
  have hTerm : PartTakenTerm (Call.userSys op) := by
    cases op with
    | read _ _ => trivial
    | write _ _ => trivial
    | msrImm _ _ _ _ _ => trivial
    | keyed _ _ => trivial
    | hint _ => trivial
    | dcZva t => exact absurd rfl (hNotZva t)
    | timedWait tw => exact absurd rfl (hNotTw tw)
  have hWP : ∀ f o, PartTakenQ u (.sys (.writePState f o)) →
      RunOK2 (ExecW sX) (ExecW sX) (CallTaken W sX) ((Call.sys (.writePState f o)).run u) := by
    intro f o hPQ
    exact runOK2_taken_call_sc (S3V2.WritePState.sys_writePState_runOK2_proved f o hI
      (by simpa only [PartTakenQ] using hPQ))
  have hEsb : op = .hint .SystemHintOp_ESB → EsbCallFacts u.regs :=
    fun heq => absurd heq hNotEsb
  exact runOK2_ok_true_sc
    (S3V2.UserSysCallsT.userSysCallsT_gap_proved canon
      S3V2.HintEsb.hintEsbCall_runOK2_proved hUserSub op hC hTerm
      hW hWd ha64 hB hCfg hT hI hQ hWP hEsb)

end IsaWitness.Cycle.Proof.L6.L3B
