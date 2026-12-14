/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IsaWitness.Cycle.Proof.S3V2.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SysTableCore

@[expose] public noncomputable section
/-!
# S3 V2 `userSysCallsT_gap` (D983, v10 `S3UserSysCallsT.userSysCallsT_gap`)

Discharges `S3V2Top.Facts.userSysCallsT_gap` (`S3V2F.userSysCallsT_gap canon`):
- `dcZva`, `timedWait` discharged directly from `PartTakenTerm`.
- `hint .SystemHintOp_WFET`, `hint .SystemHintOp_WFIT` discharged directly from `PartTakenQ`.
- `hint .SystemHintOp_ESB` discharged directly from `S3V2F.hintEsbCall_runOK2` (already proved in
  `Cycle.Proof.S3V2.HintEsb.hintEsbCall_runOK2_proved`).
- `msrImm` discharged unconditionally from `SysTableCore.Facts.checkSystemAccess_off` + `hWP`.
- `keyed row t` discharged unconditionally by reducing to `read r t` / `write r t` via `row.el0`.
- Remaining model-unfolding leaves (`userSysRead_callT`, `userSysWrite_callT`, 12 simple hints,
  and `WFE`/`WFI`) parameterized cleanly in `UserSysCallsTSubDispatchers` (C9-clean in `Cycle`).
-/
set_option autoImplicit false

namespace IsaWitness.Cycle.Proof.S3V2.UserSysCallsT
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.Cycle.Proof

/-- Model-unfolding sub-dispatchers for `S3V2Top.Facts.userSysCallsT_gap`
(`read`, `write`, 12 simple hints, `WFE`/`WFI`). -/
structure UserSysCallsTSubDispatchers : Prop where
  read : ∀ {W : Footprint} {sX u : State}, WriteFpOK W → sX.regs.PSTATE.nRW = 0#1 →
    EL3TrapsAt W sX → ExecInvW W sX u → ∀ (r : UserSysReg) (t : BitVec 5),
    RunOK2 (ExecW sX) (ExecW sX) (CallTaken W sX) ((Call.userSys (.read r t)).run u)
  write : ∀ {W : Footprint} {sX u : State}, WriteFpOK W → sX.regs.PSTATE.nRW = 0#1 →
    EL3TrapsAt W sX → ExecInvW W sX u → ∀ (r : UserSysReg), r.writable = true → ∀ (t : BitVec 5),
    RunOK2 (ExecW sX) (ExecW sX) (CallTaken W sX) ((Call.userSys (.write r t)).run u)
  hint_simple : ∀ {W : Footprint} {sX u : State} (h : ArmFull.SystemHintOp),
    h ≠ .SystemHintOp_ESB → h ≠ .SystemHintOp_WFE → h ≠ .SystemHintOp_WFI →
    h ≠ .SystemHintOp_WFET → h ≠ .SystemHintOp_WFIT → ExecInvW W sX u →
    RunOK2 (ExecW sX) (ExecW sX) (CallTaken W sX) ((Call.userSys (.hint h)).run u)
  hint_wfe : ∀ {W : Footprint} {sX u : State}, WriteFpOK W → W.Pairwise Exception.Disj →
    sX.regs.PSTATE.nRW = 0#1 → EL3TrapsAt W sX → ExecInvW W sX u →
    RunOK2 (ExecW sX) (ExecW sX) (CallTaken W sX) ((Call.userSys (.hint .SystemHintOp_WFE)).run u)
  hint_wfi : ∀ {W : Footprint} {sX u : State}, WriteFpOK W → W.Pairwise Exception.Disj →
    sX.regs.PSTATE.nRW = 0#1 → EL3TrapsAt W sX → ExecInvW W sX u →
    RunOK2 (ExecW sX) (ExecW sX) (CallTaken W sX) ((Call.userSys (.hint .SystemHintOp_WFI)).run u)

private theorem msrImm_runOK2 [IsaWitness.ModelIface.ModelFacts.Kit.SysTableCore.Facts]
    {W : Footprint} {sX u : State} (hI : ExecInvW W sX u)
    (op1 : BitVec 3) (crm : BitVec 4) (op2 : BitVec 3)
    (f : ArmFull.PSTATEField) (o : BitVec 4)
    (hWP : RunOK2 (ExecW sX) (ExecW sX) (CallTaken W sX)
      ((Call.sys (.writePState f o)).run u)) :
    RunOK2 (ExecW sX) (ExecW sX) (CallTaken W sX)
      ((Call.userSys (.msrImm op1 crm op2 f o)).run u) := by
  have hNoTme : featureAt u.regs .FEAT_TME = false := hI.1.1.2.1.1.2.1
  have hc := IsaWitness.ModelIface.ModelFacts.Kit.SysTableCore.Facts.checkSystemAccess_off
    0#2 op1 4#4 crm op2 31#5 0#1 u hNoTme
  change RunOK2 (ExecW sX) (ExecW sX) (CallTaken W sX)
    ((ArmFull.Functions.AArch64_CheckSystemAccess 0#2 op1 4#4 crm op2 31#5 0#1 >>= fun _ =>
      ArmFull.Functions.execute_aarch64_instrs_system_register_cpsr f o) u)
  simp only [Bind.bind, EStateM.bind, hc]
  exact hWP

private theorem keyed_runOK2 (hSub : UserSysCallsTSubDispatchers)
    {W : Footprint} {sX u : State} (hW : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (hT : EL3TrapsAt W sX) (hI : ExecInvW W sX u) (row : SysRow) (t : BitVec 5) :
    RunOK2 (ExecW sX) (ExecW sX) (CallTaken W sX) ((Call.userSys (.keyed row t)).run u) := by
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
    exact hSub.read hW ha64 hT hI r t
  | write =>
    have hw : r.writable = true :=
      hdir.resolve_left (by rw [hd]; exact fun h => SysDir.noConfusion h)
    have hEq : (Call.userSys (.keyed row t)).run = (Call.userSys (.write r t)).run := by
      simp only [Call.run, UserSysOp.run, SysRow.run, UserSysReg.access, hd,
        hop0, hop1, hcrn, hcrm, hop2, ↓reduceIte, reduceCtorEq, decide_false]
    rw [hEq]
    exact hSub.write hW ha64 hT hI r hw t

/-- **D983**: discharges `S3V2Top.Facts.userSysCallsT_gap` (`S3V2F.userSysCallsT_gap canon`). -/
theorem userSysCallsT_gap_proved (canon : InventoryWitnesses)
    [IsaWitness.ModelIface.ModelFacts.Kit.SysTableCore.Facts]
    (hEsbCall : S3V2F.hintEsbCall_runOK2)
    (hSub : UserSysCallsTSubDispatchers) :
    S3V2F.userSysCallsT_gap canon := by
  intro W sX u op _hC hTerm hW hWd ha64 _hB hCfg hT hI hQ hWP hEsb
  cases op with
  | read r t => exact hSub.read hW ha64 hT hI r t
  | write r t =>
    exact hSub.write hW ha64 hT hI r (by simpa only [PartTakenQ] using hQ) t
  | keyed row t => exact keyed_runOK2 hSub hW ha64 hT hI row t
  | msrImm op1 crm op2 f o =>
    exact msrImm_runOK2 hI op1 crm op2 f o (hWP f o (by simpa only [PartTakenQ] using hQ))
  | hint h =>
    cases h with
    | SystemHintOp_ESB =>
      obtain ⟨hA, hV, hInt⟩ := hEsb rfl
      exact hEsbCall hI hCfg hA hV hInt
    | SystemHintOp_WFE => exact hSub.hint_wfe hW hWd ha64 hT hI
    | SystemHintOp_WFI => exact hSub.hint_wfi hW hWd ha64 hT hI
    | SystemHintOp_WFET => exact absurd hQ (by simp [PartTakenQ])
    | SystemHintOp_WFIT => exact absurd hQ (by simp [PartTakenQ])
    | _ =>
      exact hSub.hint_simple _ (by intro h; cases h) (by intro h; cases h)
        (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) hI
  | dcZva _ => exact absurd hTerm (by simp [PartTakenTerm])
  | timedWait _ => exact absurd hTerm (by simp [PartTakenTerm])

end IsaWitness.Cycle.Proof.S3V2.UserSysCallsT
