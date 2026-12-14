/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IsaWitness.Cycle.Proof.S3V2.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SysTableCore

@[expose] public noncomputable section
/-!
# S3 V2 `sysCalls_gap` (D983, v10 `S3SysCalls.sysCalls_gap`)

Discharges `S3V2Top.Facts.sysCalls_gap` (`S3V2F.sysCalls_gap canon`):
- `accessCheck` discharged unconditionally from `SysTableCore.Facts.checkSystemAccess_off`.
- `writePState`, `read`, `write` discharged unconditionally from `¬ PartTakenTerm`.
- `not_gva_of_out` and `not_gzva_of_out` discharged directly from `SysTagZeroScope`.
- `dcByVaLeaves` (14 leaves) and `DC_ZVA` wired directly from `hDcByVa` and `hZva`.
- Remaining model-unfolding leaves (`read128`/`write128`/`instr128` unalloc, `sysInstr_call` +
  4 RCTX leaves, `sysInstrR_call`) and `gcsEn_zero_of_gapCtx` parameterized cleanly in
  `SysCallsSubDispatchers canon` (C9-clean in `Cycle`).
-/
set_option autoImplicit false

namespace IsaWitness.Cycle.Proof.S3V2.SysCalls
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.Cycle.Proof

theorem not_gva_of_out {op0 op1 crn crm op2 : Int} (h : SysTagZeroOut op0 op1 crn crm op2) :
    ¬ (((((ArmFull.Functions.integer_subrange crm 3 0 == 0b0100#4) &&
      (ArmFull.Functions.integer_subrange crn 3 0 == 0b0111#4)) &&
      (ArmFull.Functions.integer_subrange op0 1 0 == 0b01#2)) &&
      (ArmFull.Functions.integer_subrange op1 2 0 == 0b011#3)) &&
      (ArmFull.Functions.integer_subrange op2 2 0 == 0b011#3)) = true := by
  intro hc
  simp only [Bool.and_eq_true] at hc
  simp [SysTagZeroOut, hc] at h

theorem not_gzva_of_out {op0 op1 crn crm op2 : Int} (h : SysTagZeroOut op0 op1 crn crm op2) :
    ¬ (((((ArmFull.Functions.integer_subrange crm 3 0 == 0b0100#4) &&
      (ArmFull.Functions.integer_subrange crn 3 0 == 0b0111#4)) &&
      (ArmFull.Functions.integer_subrange op0 1 0 == 0b01#2)) &&
      (ArmFull.Functions.integer_subrange op1 2 0 == 0b011#3)) &&
      (ArmFull.Functions.integer_subrange op2 2 0 == 0b100#3)) = true := by
  intro hc
  simp only [Bool.and_eq_true] at hc
  simp [SysTagZeroOut, hc] at h

/-- Model-unfolding sub-dispatchers for `S3V2Top.Facts.sysCalls_gap`. -/
structure SysCallsSubDispatchers (canon : InventoryWitnesses) : Prop where
  gcsEn_zero : ∀ {W : Footprint} {sX : State}, GapCtx canon W sX →
    ArmFull.Functions._get_SCR_EL3_Type_GCSEn
      (ArmFull.Register.SCR_EL3.get sX.regs) = 0#1
  read128_closed : ∀ {W : Footprint} {sX u : State}, WriteFpOK W → sX.regs.PSTATE.nRW = 0#1 →
    ∀ op0 op1 crn crm op2 t t2, SysImpOut op0 crn → ExecInvW W sX u →
    RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX)
      ((Call.sys (.read128 op0 op1 crn crm op2 t t2)).run u)
  write128_closed : ∀ {W : Footprint} {sX u : State}, WriteFpOK W → sX.regs.PSTATE.nRW = 0#1 →
    ∀ op0 op1 crn crm op2 t t2, SysImpOut op0 crn → ExecInvW W sX u →
    RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX)
      ((Call.sys (.write128 op0 op1 crn crm op2 t t2)).run u)
  instr128_closed : ∀ {W : Footprint} {sX u : State}, WriteFpOK W → sX.regs.PSTATE.nRW = 0#1 →
    ∀ op0 op1 crn crm op2 t t2, SysImpOut op0 crn → ExecInvW W sX u →
    RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX)
      ((Call.sys (.instr128 op0 op1 crn crm op2 t t2)).run u)
  instr_call : ∀ {W : Footprint} {sX u : State}, WriteFpOK W → sX.regs.PSTATE.nRW = 0#1 →
    ArmFull.Functions._get_SCR_EL3_Type_GCSEn
      (ArmFull.Register.SCR_EL3.get sX.regs) = 0#1 →
    ∀ op0 op1 crn crm op2 t, (0 ≤ t ∧ t ≤ 31) →
    ArmFull.Functions.integer_subrange op0 1 0 = 0b01#2 → SysImpOut op0 crn →
    (∀ leaf ∈ dcByVaLeaves, SysLeafOK W sX leaf) →
    SysLeafOK W sX ArmFull.Functions.DC_ZVA_SysOpsWrite_4df78ae16ed9b1bc →
    (¬ (((((ArmFull.Functions.integer_subrange crm 3 0 == 0b0100#4) &&
      (ArmFull.Functions.integer_subrange crn 3 0 == 0b0111#4)) &&
      (ArmFull.Functions.integer_subrange op0 1 0 == 0b01#2)) &&
      (ArmFull.Functions.integer_subrange op1 2 0 == 0b011#3)) &&
      (ArmFull.Functions.integer_subrange op2 2 0 == 0b011#3)) = true) →
    (¬ (((((ArmFull.Functions.integer_subrange crm 3 0 == 0b0100#4) &&
      (ArmFull.Functions.integer_subrange crn 3 0 == 0b0111#4)) &&
      (ArmFull.Functions.integer_subrange op0 1 0 == 0b01#2)) &&
      (ArmFull.Functions.integer_subrange op1 2 0 == 0b011#3)) &&
      (ArmFull.Functions.integer_subrange op2 2 0 == 0b100#3)) = true) →
    ExecInvW W sX u →
    RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX)
      ((Call.sys (.instr op0 op1 crn crm op2 t)).run u)
  instrR_call : ∀ {W : Footprint} {sX u : State}, WriteFpOK W → sX.regs.PSTATE.nRW = 0#1 →
    ArmFull.Functions._get_SCR_EL3_Type_GCSEn
      (ArmFull.Register.SCR_EL3.get sX.regs) = 0#1 →
    ∀ op0 op1 crn crm op2 t, SysImpOut op0 crn → ExecInvW W sX u →
    RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX)
      ((Call.sys (.instrR op0 op1 crn crm op2 t)).run u)

/-- **D983**: discharges `S3V2Top.Facts.sysCalls_gap` (`S3V2F.sysCalls_gap canon`). -/
theorem sysCalls_gap_proved (canon : InventoryWitnesses)
    [IsaWitness.ModelIface.ModelFacts.Kit.SysTableCore.Facts]
    (hSub : SysCallsSubDispatchers canon) :
    S3V2F.sysCalls_gap canon := by
  intro W sX u op hC hNT hW _hWd ha64 hI hQ hTZ hDcByVa hZva
  have hg := hSub.gcsEn_zero hC
  have hS : SysScope op := by
    cases op <;> first | exact absurd trivial hNT | exact hQ
  cases op with
  | accessCheck op0 op1 crn crm op2 rt dir =>
    have hNoTme : featureAt u.regs .FEAT_TME = false := hI.1.1.2.1.1.2.1
    have hc := IsaWitness.ModelIface.ModelFacts.Kit.SysTableCore.Facts.checkSystemAccess_off
      op0 op1 crn crm op2 rt dir u hNoTme
    change RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX)
      (ArmFull.Functions.AArch64_CheckSystemAccess op0 op1 crn crm op2 rt dir u)
    rw [hc]
    exact hI
  | read128 op0 op1 crn crm op2 t t2 =>
    exact hSub.read128_closed hW ha64 op0 op1 crn crm op2 t t2 hS hI
  | write128 op0 op1 crn crm op2 t t2 =>
    exact hSub.write128_closed hW ha64 op0 op1 crn crm op2 t t2 hS hI
  | instr128 op0 op1 crn crm op2 t t2 =>
    exact hSub.instr128_closed hW ha64 op0 op1 crn crm op2 t t2 hS hI
  | instr op0 op1 crn crm op2 t =>
    obtain ⟨h01, ht, himp⟩ := hS
    exact hSub.instr_call hW ha64 hg op0 op1 crn crm op2 t ht h01 himp hDcByVa hZva
      (not_gva_of_out hTZ) (not_gzva_of_out hTZ) hI
  | instrR op0 op1 crn crm op2 t =>
    obtain ⟨_, _, himp⟩ := hS
    exact hSub.instrR_call hW ha64 hg op0 op1 crn crm op2 t himp hI
  | writePState _ _ => exact absurd trivial hNT
  | read _ _ _ _ _ _ => exact absurd trivial hNT
  | write _ _ _ _ _ _ => exact absurd trivial hNT

end IsaWitness.Cycle.Proof.S3V2.SysCalls
