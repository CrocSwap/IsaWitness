/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.S3UserSysCallsT.Base

@[expose] public noncomputable section
/-!
# S3 UserSysCallsT: 12 Simple Hints (D1059)

Discharges `UserSysCallsTSubDispatchers.hint_simple` for the 12 non-ESB, non-wait hints:
9 pure no-ops (`CSDB`, `NOP`, `YIELD`, `SEV`, `DGH`, `PSB`, `TSB`, `GCSB`, `CLRBHB`),
plus `SEVL`, `BTI`, and `CHKFEAT`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Step.S3DcVa

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Step.Cycle.Internal.S3UserSysCallsT

private def chkfeatMask : BitVec 64 :=
  Complement.complement (BitVec.update (Zeros (n := 64)) 0 (Bit 0#1))

theorem hint_simple_step_pf [IsaWitness.ModelIface.Step.StepFacts]
    {W : Footprint} {sX u : State} {E : State → Prop}
    (h : ArmFull.SystemHintOp)
    (hEsb : h ≠ .SystemHintOp_ESB)
    (hWfe : h ≠ .SystemHintOp_WFE)
    (hWfi : h ≠ .SystemHintOp_WFI)
    (hWfet : h ≠ .SystemHintOp_WFET)
    (hWfit : h ≠ .SystemHintOp_WFIT)
    (hI : ExecInvW W sX u) :
    StepOK (ExecW sX) (ExecW sX) E ((Call.userSys (.hint h)).run u) := by
  cases h with
  | SystemHintOp_ESB => exact absurd rfl hEsb
  | SystemHintOp_WFE => exact absurd rfl hWfe
  | SystemHintOp_WFI => exact absurd rfl hWfi
  | SystemHintOp_WFET => exact absurd rfl hWfet
  | SystemHintOp_WFIT => exact absurd rfl hWfit
  | SystemHintOp_NOP | SystemHintOp_YIELD | SystemHintOp_SEV | SystemHintOp_DGH
  | SystemHintOp_PSB | SystemHintOp_TSB | SystemHintOp_GCSB | SystemHintOp_CLRBHB
  | SystemHintOp_CSDB =>
    exact execW_of_same hI.1.1 rfl rfl rfl
  | SystemHintOp_SEVL =>
    exact execW_set_eventReg 1#1 hI.1.1
  | SystemHintOp_BTI =>
    exact execW_set_btypeNext 0#2 hI.1.1
  | SystemHintOp_CHKFEAT =>
    have hNoGcs : featureAt u.regs .FEAT_GCS = false := hI.1.1.2.1.1.1.2.2.2.2.2.2.2.1
    have hHaveGcs : HaveGCS () u = .ok false u := by
      unfold HaveGCS IsFeatureImplemented
      simp only [bind, EStateM.bind, pure, EStateM.pure, PreSail.readReg_apply]
      change EStateM.Result.ok (featureAt u.regs .FEAT_GCS) u = EStateM.Result.ok false u
      rw [hNoGcs]
    have hRead : X_read 16 64 u = .ok u.regs.gpr[16] u := by
      have h0 := IsaWitness.Std.Regs.x_read64_total_spec 16 u (by omega)
      simpa using h0
    change StepOK (ExecW sX) (ExecW sX) E
      ((do
        let w__8 ← X_read 16 64
        let w__9 ← AArch64_ChkFeat w__8
        X_set 16 64 w__9) u)
    simp only [bind, EStateM.bind, hRead]
    unfold AArch64_ChkFeat
    simp only [bind, EStateM.bind, pure, EStateM.pure, hHaveGcs, Bool.false_eq_true, ↓reduceIte,
      chkfeatMask]
    obtain ⟨u', hSet, hIu'⟩ := x_set64_execW 16#5 (u.regs.gpr[16] &&& chkfeatMask) hI.1.1
    change StepOK (ExecW sX) (ExecW sX) E (X_set (16#5).toNat 64 (u.regs.gpr[16] &&& chkfeatMask) u)
    rw [hSet]
    exact hIu'

end IsaWitness.ModelIface.Step.Cycle.Internal.S3UserSysCallsT
