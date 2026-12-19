/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.S3V2.EsbRunR
public import IsaWitness.Cycle.Proof.S3V2.StageBQuick
public import IsaWitness.Cycle.Proof.S3V2.HintEsb
public import IsaWitness.Cycle.Proof.S3V2.UserSysCallsT
public import IsaWitness.Cycle.Proof.S3V2.UserSysOtherGap
public import IsaWitness.Cycle.Proof.S3V2.WritePState
public import IsaWitness.Cycle.Proof.User.RegisterProjection

@[expose] public noncomputable section

/-! # User Lane L5D (`M3`): `SysEsbScope` — Sys calls restricted by `EsbRunR` (D1138) -/

open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof

namespace IsaWitness.Cycle.Proof.User.Structure
set_option autoImplicit false

private theorem runOK2_ok_true {Is Iw E : State → Prop} {α : Type}
    {r : EStateM.Result (Sail.Error exception) State α}
    (h : RunOK2 Is Iw E r) : RunOK2 (fun _ => True) Iw E r := by
  cases r with
  | ok a s => trivial
  | error e s => cases e <;> exact h

private theorem runOK2_taken_call {Is Iw : State → Prop} {W : Footprint} {sX : State}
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

/-- Every `Call.sys op` satisfies `EsbRunR W sX u (.sys op)` unconditionally (`NotEsbCall`). -/
theorem esbRunR_of_sys (W : Footprint) (sX u : State) (op : SysOp) :
    EsbRunR W sX u (.sys op) :=
  Or.inl trivial

/-- Every non-ESB `Call.userSys op` satisfies `EsbRunR W sX u (.userSys op)` unconditionally. -/
theorem esbRunR_of_userSys_ne (W : Footprint) (sX u : State) (op : UserSysOp)
    (hne : op ≠ .hint .SystemHintOp_ESB) : EsbRunR W sX u (.userSys op) := by
  left
  cases op with
  | hint h =>
    cases h with
    | SystemHintOp_ESB => exact absurd rfl hne
    | _ => trivial
  | _ => trivial

/-- Under `ExecInvW W sX u` and `EsbRunR W sX u (.userSys (.hint .SystemHintOp_ESB))`,
the ESB hint call is discharged over arbitrary states `u` via `HintEsb.hintEsbCall_runOK2_proved`
and `StageBQuick.esbFacts_of_runR_proved` (no separate `EsbCallFacts` hypothesis needed). -/
theorem esbHint_runOK2_of_esbRunR [IsaWitness.ModelIface.Arch.S3Esb.Facts]
    {W : Footprint} {sX u : State}
    (hI : ExecInvW W sX u) (hCfg : UserView.CycleInterruptEntryConfig u.regs)
    (hEsbR : EsbRunR W sX u (.userSys (.hint .SystemHintOp_ESB))) :
    RunOK2 (ExecW sX) (ExecW sX) (CallTaken W sX)
      ((Call.userSys (.hint .SystemHintOp_ESB)).run u) := by
  have ⟨hA, hV, hInt⟩ := S3V2.StageBQuick.esbFacts_of_runR_proved hI hEsbR rfl
  exact S3V2.HintEsb.hintEsbCall_runOK2_proved hI hCfg hA hV hInt

/-- Under `EsbRunR W sX u (.userSys op)`, all `Call.userSys` calls (excluding `.timedWait`)
are discharged over arbitrary states `u` satisfying `ExecInvW W sX u`, eliminating the external
`EsbCallFacts` hypothesis completely. -/
theorem userSys_runOK2_of_esbRunR (canon : InventoryWitnesses)
    [IsaWitness.ModelIface.ModelFacts.Kit.SysTableCore.Facts]
    [IsaWitness.ModelIface.Step.S3PStateWrite.Facts]
    [IsaWitness.ModelIface.Arch.S3Esb.Facts]
    (hUserSub : S3V2.UserSysCallsT.UserSysCallsTSubDispatchers)
    {W : Footprint} {sX u : State} (op : UserSysOp)
    (hne : ∀ tw, op ≠ .timedWait tw)
    (hC : GapCtx canon W sX) (hW : WriteFpOK W) (hWd : W.Pairwise Exception.Disj)
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hB : DataMemoryBacked sX)
    (hCfg : UserView.CycleInterruptEntryConfig u.regs) (hT : EL3TrapsAt W sX)
    (hI : ExecInvW W sX u) (hQ : PartTakenQ u (.userSys op))
    (hEsbR : EsbRunR W sX u (.userSys op))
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
      exact runOK2_taken_call (S3V2.WritePState.sys_writePState_runOK2_proved f o hI
        (by simpa only [PartTakenQ] using hPQ))
    have hEsb : op = .hint .SystemHintOp_ESB → EsbCallFacts u.regs :=
      S3V2.StageBQuick.esbFacts_of_runR_proved hI hEsbR
    exact runOK2_ok_true
      (S3V2.UserSysCallsT.userSysCallsT_gap_proved canon
        S3V2.HintEsb.hintEsbCall_runOK2_proved hUserSub op hC hTerm
        hW hWd ha64 hB hCfg hT hI hQ hWP hEsb)

/-- Form-level `EsbRunR` restriction for any executed form case reached under `S3HypFullG`
and `EsbFormOk canon` (arbitrary states, existing S3V2 premises). -/
theorem sysEsbScope_form_callArgs [IsaWitness.ModelIface.Step.S3ReachEsb.Facts]
    (hS4 : s4_fetchInstr_stmt) {canon : InventoryWitnesses} (hOk : S3V2.EsbRunR.EsbFormOk canon)
    {real : Type} [SailReal real] {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} (H : S3HypFullG canon inv s c acc)
    {sF sX sExec : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}
    (hReach : ReachExec s sF sX drawn w) (hE : ExecForm real inv w sX sExec d cs) :
    (cs.prog real d.fields).CallArgs
      (EsbRunR (execWritesFp (censusWritesNC d.witness ++ callWrites d.witness.effects.calls)) sX)
      (fun _ => True) :=
  S3V2.EsbRunR.esbRunR_callArgs_proved hS4 hOk H hReach hE

/-- Corollary of `userSys_runOK2_of_esbRunR` over `ExecInvP W sX u`. -/
theorem userSys_runOK2_of_esbRunR_execInvP (canon : InventoryWitnesses)
    [IsaWitness.ModelIface.ModelFacts.Kit.SysTableCore.Facts]
    [IsaWitness.ModelIface.Step.S3PStateWrite.Facts]
    [IsaWitness.ModelIface.Arch.S3Esb.Facts]
    (hUserSub : S3V2.UserSysCallsT.UserSysCallsTSubDispatchers)
    {W : Footprint} {sX u : State} (op : UserSysOp)
    (hne : ∀ tw, op ≠ .timedWait tw)
    (hC : GapCtx canon W sX) (hW : WriteFpOK W) (hWd : W.Pairwise Exception.Disj)
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hB : DataMemoryBacked sX)
    (hCfg : UserView.CycleInterruptEntryConfig u.regs) (hT : EL3TrapsAt W sX)
    (hI : Faults.ExecInvP W sX u) (hQ : PartTakenQ u (.userSys op))
    (hEsbR : EsbRunR W sX u (.userSys op))
    (hZva : SysLeafOK W sX DC_ZVA_SysOpsWrite_4df78ae16ed9b1bc) :
    (¬ PartTakenTerm (Call.userSys op) →
      RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.userSys op).run u)) ∧
    (PartTakenTerm (Call.userSys op) →
      RunOK2 (fun _ => True) (ExecW sX) (CallTaken W sX) ((Call.userSys op).run u)) :=
  userSys_runOK2_of_esbRunR canon hUserSub op hne hC hW hWd ha64 hB hCfg hT hI.1 hQ hEsbR hZva

end IsaWitness.Cycle.Proof.User.Structure
