/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Interface.S3UserSysCallsTSub
public import IsaWitness.ModelIface.Step.Interface.S3Undef
public import IsaWitness.ModelIface.Step.Cycle.Internal.S3UserSysCallsT.SysRegNonFp
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleProof
import IsaWitness.ModelIface.Step.Cycle.Internal.S3UserSysCallsT.FpcrImpA
import IsaWitness.ModelIface.Step.Cycle.Internal.S3UserSysCallsT.FpcrImpB
import IsaWitness.ModelIface.Step.Cycle.Internal.S3UserSysCallsT.FpcrImpC
import IsaWitness.ModelIface.Step.Decode.Handoff.Internal.SystemTrapClasses
import IsaWitness.ModelIface.Step.Decode.Handoff.Internal.BtiEntryCtx
import IsaWitness.ModelIface.Step.Cycle.Internal.S3DcVa.Receipts
import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
import IsaWitness.ModelIface.Step.Cycle.Internal.S3Undef

@[expose] public noncomputable section
/-! # L6 Export: polymorphic-`Iw` `UserSysReg` read/write steps + EL3 FP trap receipt -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.Regime IsaWitness.Std.SimdAccess
open IsaWitness.Std.SysTable
open IsaWitness.ModelIface.Step.S3DcVa
open IsaWitness.ModelIface.Step.S3TimedWait
open IsaWitness.ModelIface.Step.S3SysCallsSub
open IsaWitness.ModelIface.Step.S3UserSysCallsTSub
open IsaWitness.ModelIface.Step.Cycle.Internal.S3UserSysCallsT
open IsaWitness.ModelIface.Step.S3Undef

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000

namespace IsaWitness.ModelIface.Step.Export.L6UserSysRegErr

private theorem fgtTrap_stepOK [IsaWitness.ModelIface.Step.StepFacts]
    {W : Footprint} {sX u : State} {Iw E : State → Prop}
    (hTrap : Trap024OK W sX E) (hI : ExecInvW W sX u)
    (fgtEn bit : BitVec 1) (k : SailM Unit)
    (hk : ∀ v, ExecInvW W sX v → StepOK (ExecW sX) Iw E (k v)) :
    StepOK (ExecW sX) Iw E
      ((do
        let b ← ((do
          pure ((← do
            if ((← do
              if ((← do
                if (← EL2Enabled ()) then
                  (do
                    let w__8 ← ((do
                      let w__7 ← readReg Register.HCR_EL2
                      pure (_get_HCR_EL2_Type_E2H w__7)) : SailM (BitVec 1))
                    let w__9 ← ((do
                      let w__10 ← readReg Register.HCR_EL2
                      pure (_get_HCR_EL2_Type_TGE w__10)) : SailM (BitVec 1))
                    pure (((w__8 +++ w__9) != 0b11#2) : Bool))
                else pure false) : Bool) then
                IsFeatureImplemented Feature.FEAT_FGT
              else pure false) : Bool) then
              (do
                pure ((← do
                  let w__11 ← HaveEL EL3
                  pure (!w__11)) || (fgtEn == 1#1)))
            else pure false) && (bit == 1#1))) : SailM Bool)
        if b then AArch64_SystemAccessTrap EL2 (BitVec.toNat 0x18#8) else k) u) := by
  let v := BtiStep.bumpsState (el2Sites u.regs) u
  have hvSame := bumpsState_same (el2Sites u.regs) u
  have hIv : ExecInvW W sX v := execInvW_of_same hI hvSame.1 hvSame.2.1 hvSame.2.2.1
  have hEl2Run := el2Enabled_run_u u hI.1.1.1.1.user.noAArch32Above hI.1.1.1.1.user.aa64el0
  simp only [Bind.bind, EStateM.bind, hEl2Run]
  cases hEl2 : SimdAccess.el2At u.regs
  · simp only [Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure, Bool.false_and]
    exact hk v hIv
  · simp only [↓reduceIte, EStateM.bind, PreSail.readReg_apply, pure, EStateM.pure]
    cases ((_get_HCR_EL2_Type_E2H (Register.HCR_EL2.get v.regs) +++
        _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get v.regs)) != 0b11#2)
    · simp only [Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure, Bool.false_and]
      exact hk v hIv
    · simp only [↓reduceIte, EStateM.bind, feature_run, pure, EStateM.pure]
      cases featureAt v.regs .FEAT_FGT
      · simp only [Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure, Bool.false_and]
        exact hk v hIv
      · simp only [↓reduceIte, EStateM.bind, Regime.haveEL_run, pure, EStateM.pure]
        cases (((!haveEL v.regs EL3) || (fgtEn == 1#1)) && (bit == 1#1))
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact hk v hIv
        · simp only [↓reduceIte]
          have hEl2S : SimdAccess.el2At sX.regs = true :=
            (el2At_eq_of_execInvW hI).symm.trans hEl2
          obtain ⟨final, hRun, hE⟩ := hTrap v EL2 24 hIv (Or.inr rfl) (Or.inr ⟨rfl, hEl2S⟩)
          change StepOK (ExecW sX) Iw E (AArch64_SystemAccessTrap EL2 24 v)
          rw [hRun]
          exact ⟨by decide, by simpa [IsExceptionTaken] using hE⟩

private theorem sailME_lift_bind {α : Type} [IsaWitness.ModelIface.Step.StepFacts]
    (x : SailM α) (k : α → SailME Unit Unit) {s s' : State} {a : α} (hx : x s = .ok a s') :
    SailME.run ((liftM x : SailME Unit α) >>= k) s = SailME.run (k a) s' := by
  rw [IsaWitness.Std.SysTable.enterLift]
  change EStateM.bind x (fun v => SailME.run (k v)) s = SailME.run (k a) s'
  simp only [EStateM.bind, hx]

private theorem dczidTail_execW [IsaWitness.ModelIface.Step.StepFacts]
    {sX u : State} (t : BitVec 5) (hI : ExecW sX u) :
    ∃ u', SailME.run (dczidTail t) u = .ok () u' ∧ ExecW sX u' := by
  have hel0 : u.regs.PSTATE.EL = EL0 := hI.1.1.user.el0
  have hNo32 : noAArch32Above u.regs := hI.1.1.user.noAArch32Above
  have hAa64 : featureAt u.regs .FEAT_AA64EL0 = true := hI.1.1.user.aa64el0
  have hH := SimdAccess.isInHost_run u hel0 hNo32 hAa64
  let s1 := BtiStep.bumpsState (hostSites u.regs) u
  have hI1 : ExecW sX s1 := execW_of_same hI (bumpsState_same _ u).1
    (bumpsState_same _ u).2.1 (bumpsState_same _ u).2.2.1
  rw [dczidTail,
    sailME_lift_bind _ _ (show readReg Register.PSTATE u = .ok u.regs.PSTATE u from rfl)]
  simp only [hel0, beq_self_eq_true, ↓reduceIte]
  rw [sailME_lift_bind _ _ hH]
  cases hostAt u.regs
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [sailME_lift_bind _ _ (IsaWitness.Std.Regs.x_read64_total_spec t.toNat s1 t.isLt)]
    rw [bind_assoc, sailME_lift_bind _ _ (show readReg Register.SCTLR_EL1 s1 = .ok _ s1 from rfl)]
    cases (_get_SCTLR_EL1_Type_DZE (Register.SCTLR_EL1.get s1.regs) == 0#1)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hEl2 := el2Enabled_run_u s1 hI1.1.1.user.noAArch32Above hI1.1.1.user.aa64el0
      rw [bind_assoc, sailME_lift_bind _ _ hEl2]
      let s2 := BtiStep.bumpsState (el2Sites s1.regs) s1
      have hI2 : ExecW sX s2 := execW_of_same hI1 (bumpsState_same _ s1).1
        (bumpsState_same _ s1).2.1 (bumpsState_same _ s1).2.2.1
      cases SimdAccess.el2At s1.regs
      · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind, IsaWitness.Std.SysTable.runLift]
        exact x_set64_execW t _ hI2
      · simp only [↓reduceIte]
        rw [bind_assoc, sailME_lift_bind _ _ (show readReg Register.HCR_EL2 s2 = .ok _ s2 from rfl)]
        simp only [pure_bind, IsaWitness.Std.SysTable.runLift]
        exact x_set64_execW t _ hI2
    · simp only [↓reduceIte, pure_bind, IsaWitness.Std.SysTable.runLift]
      exact x_set64_execW t _ hI1
  · simp only [↓reduceIte]
    rw [sailME_lift_bind _ _ (IsaWitness.Std.Regs.x_read64_total_spec t.toNat s1 t.isLt)]
    rw [sailME_lift_bind _ _ (show readReg Register.SCTLR_EL2 s1 = .ok _ s1 from rfl)]
    rw [IsaWitness.Std.SysTable.runLift]
    exact x_set64_execW t _ hI1

private theorem bind_currentELTail_stepOK [IsaWitness.ModelIface.Step.StepFacts]
    {sX u : State} {Iw E : State → Prop}
    (op0 op1 n m op2 : Int) (t : BitVec 5) (body : SailM Unit)
    (hBody : StepOK (ExecW sX) Iw E (body u)) :
    StepOK (ExecW sX) Iw E
      ((body >>= fun _ => SailME.run (currentELTail op0 op1 n m op2 t)) u) := by
  cases hR : body u with
  | ok a v =>
    rw [hR] at hBody
    have hel0 : v.regs.PSTATE.EL = EL0 := hBody.1.1.user.el0
    simp only [Bind.bind, EStateM.bind, hR,
      IsaWitness.Std.SysTable.currentELTail_el0 op0 op1 n m op2 t v hel0]
    exact hBody
  | error e v =>
    rw [hR] at hBody
    simp only [Bind.bind, EStateM.bind, hR]
    exact hBody

private theorem bind_dczidTail_stepOK [IsaWitness.ModelIface.Step.StepFacts]
    {sX u : State} {Iw E : State → Prop}
    (t : BitVec 5) (body : SailM Unit)
    (hBody : StepOK (ExecW sX) Iw E (body u)) :
    StepOK (ExecW sX) Iw E ((body >>= fun _ => SailME.run (dczidTail t)) u) := by
  cases hR : body u with
  | ok a v =>
    rw [hR] at hBody
    obtain ⟨v', hTail, hIv'⟩ := dczidTail_execW t hBody
    simp only [Bind.bind, EStateM.bind, hR, hTail]
    exact hIv'
  | error e v =>
    rw [hR] at hBody
    simp only [Bind.bind, EStateM.bind, hR]
    exact hBody

/-! ## 4 Non-FP Reads: `nzcv`, `tpidr_el0`, `tpidrro_el0`, `dczid_el0` -/

private theorem userSysRead_nzcv_step [IsaWitness.ModelIface.Step.StepFacts]
    {W : Footprint} {sX u : State} {Iw E : State → Prop}
    (hI : ExecInvW W sX u) (t : BitVec 5) :
    StepOK (ExecW sX) Iw E ((Call.userSys (.read .nzcv t)).run u) := by
  have hNoTme : featureAt u.regs .FEAT_TME = false := hI.1.1.2.1.1.2.1
  have hChk := IsaWitness.Std.SysTable.checkSystemAccess_off 3#2 3#3 4#4 2#4 0#3 t 1#1 u hNoTme
  change StepOK (ExecW sX) Iw E
    ((AArch64_CheckSystemAccess 3#2 3#3 4#4 2#4 0#3 t 1#1 >>= fun _ =>
      AArch64_SysRegRead 3 3 4 2 0 t.toNat) u)
  simp only [Bind.bind, EStateM.bind, hChk]
  rw [IsaWitness.Std.SysTable.Wrappers.nzcv_read t, IsaWitness.Std.SysTable.rawRead_run]
  let v := skipState [2895, 2896] u
  have hIv : ExecInvW W sX v := execInvW_of_same hI (skipState_same _ u).1
    (skipState_same _ u).2.1 (skipState_same _ u).2.2.1
  have hel0 : u.regs.PSTATE.EL = EL0 := hI.1.1.1.1.user.el0
  have hel0v : v.regs.PSTATE.EL = EL0 := hIv.1.1.1.1.user.el0
  rw [hel0]
  refine bind_currentELTail_stepOK 3 3 4 2 0 t _ ?_
  unfold NZCV_SysRegRead_66dd3f91dc048279
  simp only [Bind.bind, EStateM.bind, PreSail.readReg_apply, Register.PSTATE,
    v, hel0v, beq_self_eq_true, ↓reduceIte]
  obtain ⟨v', hSet, hIv'⟩ := x_set64_execW t _ hIv.1.1
  rw [hSet]; exact hIv'

private theorem userSysRead_tpidr_step [IsaWitness.ModelIface.Step.StepFacts]
    {W : Footprint} {sX u : State} {Iw E : State → Prop}
    (hTrap : Trap024OK W sX E) (hI : ExecInvW W sX u) (t : BitVec 5) :
    StepOK (ExecW sX) Iw E ((Call.userSys (.read .tpidr_el0 t)).run u) := by
  have hNoTme : featureAt u.regs .FEAT_TME = false := hI.1.1.2.1.1.2.1
  have hChk := IsaWitness.Std.SysTable.checkSystemAccess_off 3#2 3#3 13#4 0#4 2#3 t 1#1 u hNoTme
  change StepOK (ExecW sX) Iw E
    ((AArch64_CheckSystemAccess 3#2 3#3 13#4 0#4 2#3 t 1#1 >>= fun _ =>
      AArch64_SysRegRead 3 3 13 0 2 t.toNat) u)
  simp only [Bind.bind, EStateM.bind, hChk]
  rw [IsaWitness.Std.SysTable.Wrappers.tpidr_el0_read t, IsaWitness.Std.SysTable.rawRead_run]
  let v := skipState [2895, 2896] u
  have hIv : ExecInvW W sX v := execInvW_of_same hI (skipState_same _ u).1
    (skipState_same _ u).2.1 (skipState_same _ u).2.2.1
  have hel0 : u.regs.PSTATE.EL = EL0 := hI.1.1.1.1.user.el0
  have hel0v : v.regs.PSTATE.EL = EL0 := hIv.1.1.1.1.user.el0
  rw [hel0]
  refine bind_currentELTail_stepOK 3 3 13 0 2 t _ ?_
  unfold TPIDR_EL0_SysRegRead_512297cd575d98fa
  simp only [Bind.bind, EStateM.bind, PreSail.readReg_apply, Register.PSTATE,
    v, hel0v, beq_self_eq_true, ↓reduceIte]
  refine fgtTrap_stepOK hTrap hIv _ _ _ fun w hIw => ?_
  simp only [EStateM.bind, PreSail.readReg_apply]
  obtain ⟨w', hSet, hIw'⟩ := x_set64_execW t _ hIw.1.1
  rw [hSet]; exact hIw'

private theorem userSysRead_tpidrro_step [IsaWitness.ModelIface.Step.StepFacts]
    {W : Footprint} {sX u : State} {Iw E : State → Prop}
    (hTrap : Trap024OK W sX E) (hI : ExecInvW W sX u) (t : BitVec 5) :
    StepOK (ExecW sX) Iw E ((Call.userSys (.read .tpidrro_el0 t)).run u) := by
  have hNoTme : featureAt u.regs .FEAT_TME = false := hI.1.1.2.1.1.2.1
  have hChk := IsaWitness.Std.SysTable.checkSystemAccess_off 3#2 3#3 13#4 0#4 3#3 t 1#1 u hNoTme
  change StepOK (ExecW sX) Iw E
    ((AArch64_CheckSystemAccess 3#2 3#3 13#4 0#4 3#3 t 1#1 >>= fun _ =>
      AArch64_SysRegRead 3 3 13 0 3 t.toNat) u)
  simp only [Bind.bind, EStateM.bind, hChk]
  rw [IsaWitness.Std.SysTable.Wrappers.tpidrro_el0_read t, IsaWitness.Std.SysTable.rawRead_run]
  let v := skipState [2895, 2896] u
  have hIv : ExecInvW W sX v := execInvW_of_same hI (skipState_same _ u).1
    (skipState_same _ u).2.1 (skipState_same _ u).2.2.1
  have hel0 : u.regs.PSTATE.EL = EL0 := hI.1.1.1.1.user.el0
  have hel0v : v.regs.PSTATE.EL = EL0 := hIv.1.1.1.1.user.el0
  rw [hel0]
  refine bind_currentELTail_stepOK 3 3 13 0 3 t _ ?_
  unfold TPIDRRO_EL0_SysRegRead_914a0b925fac624e
  simp only [Bind.bind, EStateM.bind, PreSail.readReg_apply, Register.PSTATE,
    v, hel0v, beq_self_eq_true, ↓reduceIte]
  refine fgtTrap_stepOK hTrap hIv _ _ _ fun w hIw => ?_
  simp only [EStateM.bind, PreSail.readReg_apply]
  obtain ⟨w', hSet, hIw'⟩ := x_set64_execW t _ hIw.1.1
  rw [hSet]; exact hIw'

private theorem userSysRead_dczid_step [IsaWitness.ModelIface.Step.StepFacts]
    {W : Footprint} {sX u : State} {Iw E : State → Prop}
    (hTrap : Trap024OK W sX E) (hI : ExecInvW W sX u) (t : BitVec 5) :
    StepOK (ExecW sX) Iw E ((Call.userSys (.read .dczid_el0 t)).run u) := by
  have hNoTme : featureAt u.regs .FEAT_TME = false := hI.1.1.2.1.1.2.1
  have hChk := IsaWitness.Std.SysTable.checkSystemAccess_off 3#2 3#3 0#4 0#4 7#3 t 1#1 u hNoTme
  change StepOK (ExecW sX) Iw E
    ((AArch64_CheckSystemAccess 3#2 3#3 0#4 0#4 7#3 t 1#1 >>= fun _ =>
      AArch64_SysRegRead 3 3 0 0 7 t.toNat) u)
  simp only [Bind.bind, EStateM.bind, hChk]
  rw [IsaWitness.Std.SysTable.Wrappers.dczid_el0_read t, IsaWitness.Std.SysTable.rawRead_run]
  let v := skipState [2895, 2896] u
  have hIv : ExecInvW W sX v := execInvW_of_same hI (skipState_same _ u).1
    (skipState_same _ u).2.1 (skipState_same _ u).2.2.1
  have hel0 : u.regs.PSTATE.EL = EL0 := hI.1.1.1.1.user.el0
  have hel0v : v.regs.PSTATE.EL = EL0 := hIv.1.1.1.1.user.el0
  rw [hel0]
  refine bind_dczidTail_stepOK t _ ?_
  unfold DCZID_EL0_SysRegRead_9bb2971f34b1558f
  simp only [Bind.bind, EStateM.bind, PreSail.readReg_apply, Register.PSTATE,
    v, hel0v, beq_self_eq_true, ↓reduceIte]
  refine fgtTrap_stepOK hTrap hIv _ _ _ fun w hIw => ?_
  simp only [EStateM.bind, PreSail.readReg_apply]
  obtain ⟨w', hSet, hIw'⟩ := x_set64_execW t _ hIw.1.1
  rw [hSet]; exact hIw'

/-! ## 2 Non-FP Writes: `nzcv`, `tpidr_el0` -/

private theorem userSysWrite_nzcv_step [IsaWitness.ModelIface.Step.StepFacts]
    {W : Footprint} {sX u : State} {Iw E : State → Prop}
    (hI : ExecInvW W sX u) (t : BitVec 5) :
    StepOK (ExecW sX) Iw E ((Call.userSys (.write .nzcv t)).run u) := by
  have hNoTme : featureAt u.regs .FEAT_TME = false := hI.1.1.2.1.1.2.1
  have hChk := IsaWitness.Std.SysTable.checkSystemAccess_off 3#2 3#3 4#4 2#4 0#3 t 0#1 u hNoTme
  change StepOK (ExecW sX) Iw E
    ((AArch64_CheckSystemAccess 3#2 3#3 4#4 2#4 0#3 t 0#1 >>= fun _ =>
      AArch64_SysRegWrite 3 3 4 2 0 t.toNat) u)
  simp only [Bind.bind, EStateM.bind, hChk]
  rw [IsaWitness.Std.SysTable.Wrappers.nzcv_write t]
  have hUserB : Debug.UserCtx (bumpState 2897 u) :=
    (execInvW_of_same (v := bumpState 2897 u) hI rfl rfl rfl).1.1.1.1.user
  obtain ⟨mask, hMask⟩ := IsaWitness.Std.SysTable.pmuMask_run (bumpState 2897 u)
    hUserB.el0 hUserB.aarch64 hUserB.noAArch32Above hUserB.aa64el0 hUserB.pmuCounters
  rw [IsaWitness.Std.SysTable.rawWrite_run t _ u _ mask hMask]
  let v := skipState ([2897] ++ SysTable.pmuMaskSites (bumpState 2897 u).regs ++ [2898, 2899]) u
  have hIv : ExecInvW W sX v := execInvW_of_same hI (skipState_same _ u).1
    (skipState_same _ u).2.1 (skipState_same _ u).2.2.1
  have hel0 : u.regs.PSTATE.EL = EL0 := hI.1.1.1.1.user.el0
  have hel0v : v.regs.PSTATE.EL = EL0 := hIv.1.1.1.1.user.el0
  rw [hel0]
  change StepOK (ExecW sX) Iw E
    (NZCV_SysRegWrite_a24ec14709a57410 EL0 3#2 3#3 4#4 0#3 2#4 t.toNat v)
  unfold NZCV_SysRegWrite_a24ec14709a57410
  simp only [Bind.bind, EStateM.bind, PreSail.readReg_apply, Register.PSTATE,
    hel0v, beq_self_eq_true, ↓reduceIte,
    IsaWitness.Std.Regs.x_read64_total_spec t.toNat v t.isLt, PreSail.writeReg_apply]
  let x : BitVec 64 := if t.toNat = 31 then 0#64 else v.regs.gpr[t.toNat]?.getD 0
  let nzcv := Sail.BitVec.extractLsb x 31 28
  refine execW_of_same (execW_set_nzcv (Sail.BitVec.extractLsb nzcv 3 3)
    (Sail.BitVec.extractLsb nzcv 2 2) (Sail.BitVec.extractLsb nzcv 1 1)
    (Sail.BitVec.extractLsb nzcv 0 0) hIv.1.1) ?_ rfl rfl
  simp only [hel0v, x, nzcv]

private theorem userSysWrite_tpidr_step [IsaWitness.ModelIface.Step.StepFacts]
    {W : Footprint} {sX u : State} {Iw E : State → Prop}
    (hTrap : Trap024OK W sX E) (hI : ExecInvW W sX u) (t : BitVec 5) :
    StepOK (ExecW sX) Iw E ((Call.userSys (.write .tpidr_el0 t)).run u) := by
  have hNoTme : featureAt u.regs .FEAT_TME = false := hI.1.1.2.1.1.2.1
  have hChk := IsaWitness.Std.SysTable.checkSystemAccess_off 3#2 3#3 13#4 0#4 2#3 t 0#1 u hNoTme
  change StepOK (ExecW sX) Iw E
    ((AArch64_CheckSystemAccess 3#2 3#3 13#4 0#4 2#3 t 0#1 >>= fun _ =>
      AArch64_SysRegWrite 3 3 13 0 2 t.toNat) u)
  simp only [Bind.bind, EStateM.bind, hChk]
  rw [IsaWitness.Std.SysTable.Wrappers.tpidr_el0_write t]
  have hUserB : Debug.UserCtx (bumpState 2897 u) :=
    (execInvW_of_same (v := bumpState 2897 u) hI rfl rfl rfl).1.1.1.1.user
  obtain ⟨mask, hMask⟩ := IsaWitness.Std.SysTable.pmuMask_run (bumpState 2897 u)
    hUserB.el0 hUserB.aarch64 hUserB.noAArch32Above hUserB.aa64el0 hUserB.pmuCounters
  rw [IsaWitness.Std.SysTable.rawWrite_run t _ u _ mask hMask]
  let v := skipState ([2897] ++ SysTable.pmuMaskSites (bumpState 2897 u).regs ++ [2898, 2899]) u
  have hIv : ExecInvW W sX v := execInvW_of_same hI (skipState_same _ u).1
    (skipState_same _ u).2.1 (skipState_same _ u).2.2.1
  have hel0 : u.regs.PSTATE.EL = EL0 := hI.1.1.1.1.user.el0
  have hel0v : v.regs.PSTATE.EL = EL0 := hIv.1.1.1.1.user.el0
  rw [hel0]
  unfold TPIDR_EL0_SysRegWrite_0cc7097850c46a2a
  simp only [Bind.bind, EStateM.bind, PreSail.readReg_apply, Register.PSTATE,
    v, hel0v, beq_self_eq_true, ↓reduceIte]
  refine fgtTrap_stepOK hTrap hIv _ _ _ fun w hIw => ?_
  simp only [Bind.bind, EStateM.bind,
    IsaWitness.Std.Regs.x_read64_total_spec t.toNat w t.isLt, PreSail.writeReg_apply]
  exact execW_set_tpidr_el0 _ hIw.1.1


private theorem halted_false_of_execInvW [IsaWitness.ModelIface.Step.StepFacts]
    {W : Footprint} {sX u : State} (hI : ExecInvW W sX u) :
    Halted () u = .ok false u := by
  rw [IsaWitness.Std.halted_run u, IsaWitness.Std.UserView.haltedAt_of_off hI.1.1.1.1.off]

private theorem trap07_stepOK {W : Footprint} {sX v : State} {Iw E : State → Prop}
    (hTrap07 : Trap07OK W sX E) (hIv : ExecInvW W sX v) (target : BitVec 2) (ec : Int)
    (hec : ec = 0 ∨ ec = 7)
    (hT : target = 1#2 ∨ (target = 2#2 ∧ SimdAccess.el2At sX.regs = true)) :
    StepOK (ExecW sX) Iw E (AArch64_SystemAccessTrap target ec v) := by
  obtain ⟨final, hRun, hE⟩ := hTrap07 v target ec hIv hec hT
  rw [hRun]; exact ⟨by decide, by simpa [IsExceptionTaken] using hE⟩

private theorem el2_step_same [IsaWitness.ModelIface.Step.StepFacts]
    {W : Footprint} {sX u : State} (hI : ExecInvW W sX u) :
    ∃ s', EL2Enabled () u = .ok (SimdAccess.el2At u.regs) s' ∧
      ExecInvW W sX s' ∧ s'.regs = u.regs := by
  have hRun := el2Enabled_run_u u hI.1.1.1.1.user.noAArch32Above hI.1.1.1.1.user.aa64el0
  have hSame := bumpsState_same (el2Sites u.regs) u
  exact ⟨_, hRun, execInvW_of_same hI hSame.1 hSame.2.1 hSame.2.2.1, hSame.1⟩

private theorem fpStep5_stepOK [IsaWitness.ModelIface.Step.StepFacts]
    {W : Footprint} {sX u : State} {Iw E : State → Prop}
    (hEl3 : FpEl3OK W sX E) (hI : ExecInvW W sX u)
    (sdd : BitVec 1) (pass : SailM Unit)
    (hPass : ∀ v, ExecInvW W sX v → StepOK (ExecW sX) Iw E (pass v)) :
    StepOK (ExecW sX) Iw E
      ((do
        let w__34 ← ((do
          pure ((← HaveEL EL3) && (_get_CPTR_EL3_Type_TFP (Register.CPTR_EL3.get u.regs) == 1#1))) :
          SailM Bool)
        if w__34 then
          (do
            let w__36 ← ((do pure ((← Halted ()) && (sdd == 1#1))) : SailM Bool)
            if w__36 then sailThrow (exception.Error_Undefined ())
            else AArch64_SystemAccessTrap EL3 (BitVec.toNat 0x07#8))
        else pass) u) := by
  simp only [Bind.bind, EStateM.bind, pure, EStateM.pure, Regime.haveEL_run]
  cases h3El : haveEL u.regs EL3
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact hPass u hI
  · simp only [Bool.true_and]
    cases hTfp : (_get_CPTR_EL3_Type_TFP (Register.CPTR_EL3.get u.regs) == 1#1)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hPass u hI
    · simp only [↓reduceIte, Bind.bind, EStateM.bind, pure, EStateM.pure,
        halted_false_of_execInvW hI, Bool.false_and, Bool.false_eq_true]
      obtain ⟨final, hRun, hE⟩ := hEl3 u hI h3El (beq_iff_eq.1 hTfp)
      have h7 : ((BitVec.toNat 0x07#8 : Nat) : Int) = 7 := rfl
      have hE3 : (EL3 : BitVec 2) = 3#2 := rfl
      rw [hE3, h7, hRun]
      exact ⟨by decide, by simpa [IsExceptionTaken] using hE⟩

private theorem fpStepEl2Cond_stepOK [IsaWitness.ModelIface.Step.StepFacts]
    {W : Footprint} {sX u : State} {Iw E : State → Prop}
    (hTrap07 : Trap07OK W sX E) (hI : ExecInvW W sX u)
    (c1 c2 : Bool) (k : SailM Unit)
    (hk : ∀ v, ExecInvW W sX v → v.regs = u.regs → StepOK (ExecW sX) Iw E (k v)) :
    StepOK (ExecW sX) Iw E
      ((do
        let w ← ((do pure ((← do pure ((← EL2Enabled ()) && c1)) && c2)) : SailM Bool)
        if w then AArch64_SystemAccessTrap EL2 (BitVec.toNat 0x07#8) else k) u) := by
  obtain ⟨s', hE, hI', hr'⟩ := el2_step_same hI
  simp only [Bind.bind, EStateM.bind, pure, EStateM.pure, hE]
  cases hEl : SimdAccess.el2At u.regs
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact hk s' hI' hr'
  · simp only [Bool.true_and]
    cases (c1 && c2)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hk s' hI' hr'
    · simp only [↓reduceIte]
      have hEl2S : SimdAccess.el2At sX.regs = true :=
        (el2At_eq_of_execInvW hI).symm.trans hEl
      have h7 : ((BitVec.toNat 0x07#8 : Nat) : Int) = 7 := rfl
      rw [h7]
      exact trap07_stepOK hTrap07 hI' EL2 7 (Or.inr rfl) (Or.inr ⟨rfl, hEl2S⟩)

private theorem fpStep2_stepOK [IsaWitness.ModelIface.Step.StepFacts]
    {W : Footprint} {sX u : State} {Iw E : State → Prop}
    (hTrap07 : Trap07OK W sX E) (hI : ExecInvW W sX u)
    (c2 : Bool) (k : SailM Unit)
    (hk : ∀ v, ExecInvW W sX v → v.regs = u.regs → StepOK (ExecW sX) Iw E (k v)) :
    StepOK (ExecW sX) Iw E
      ((do
        let w__26 ← ((do
          pure ((← do
            if (← EL2Enabled ()) then
              (do
                let w__23 ← readReg Register.HCR_EL2
                let w__24 ← readReg Register.HCR_EL2
                pure (((_get_HCR_EL2_Type_E2H w__23 +++ _get_HCR_EL2_Type_TGE w__24) == 0b11#2) :
                  Bool))
            else pure false) && c2)) : SailM Bool)
        if w__26 then AArch64_SystemAccessTrap EL2 (BitVec.toNat 0x07#8) else k) u) := by
  obtain ⟨s', hE, hI', hr'⟩ := el2_step_same hI
  simp only [Bind.bind, EStateM.bind, pure, EStateM.pure, hE]
  cases hEl : SimdAccess.el2At u.regs
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
    exact hk s' hI' hr'
  · simp only [↓reduceIte, Bind.bind, EStateM.bind, PreSail.readReg_apply, pure, EStateM.pure]
    cases (((_get_HCR_EL2_Type_E2H (Register.HCR_EL2.get s'.regs) +++
        _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s'.regs)) == 0b11#2) && c2)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hk s' hI' hr'
    · simp only [↓reduceIte]
      have hEl2S : SimdAccess.el2At sX.regs = true :=
        (el2At_eq_of_execInvW hI).symm.trans hEl
      have h7 : ((BitVec.toNat 0x07#8 : Nat) : Int) = 7 := rfl
      rw [h7]
      exact trap07_stepOK hTrap07 hI' EL2 7 (Or.inr rfl) (Or.inr ⟨rfl, hEl2S⟩)

private theorem fpStep1Trap_stepOK [IsaWitness.ModelIface.Step.StepFacts]
    {W : Footprint} {sX u : State} {Iw E : State → Prop}
    (hTrap07 : Trap07OK W sX E) (hI : ExecInvW W sX u) (tge : BitVec 1) :
    StepOK (ExecW sX) Iw E
      ((do
        let w__21 ← ((do pure ((← EL2Enabled ()) && (tge == 1#1))) : SailM Bool)
        if w__21 then AArch64_SystemAccessTrap EL2 (BitVec.toNat 0x00#8)
        else AArch64_SystemAccessTrap EL1 (BitVec.toNat 0x07#8)) u) := by
  obtain ⟨s', hE, hI', _⟩ := el2_step_same hI
  simp only [Bind.bind, EStateM.bind, pure, EStateM.pure, hE]
  cases hEl : SimdAccess.el2At u.regs
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have h7 : ((BitVec.toNat 0x07#8 : Nat) : Int) = 7 := rfl
    rw [h7]
    exact trap07_stepOK hTrap07 hI' EL1 7 (Or.inr rfl) (Or.inl rfl)
  · simp only [Bool.true_and]
    cases (tge == 1#1)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h7 : ((BitVec.toNat 0x07#8 : Nat) : Int) = 7 := rfl
      rw [h7]
      exact trap07_stepOK hTrap07 hI' EL1 7 (Or.inr rfl) (Or.inl rfl)
    · simp only [↓reduceIte]
      have hEl2S : SimdAccess.el2At sX.regs = true :=
        (el2At_eq_of_execInvW hI).symm.trans hEl
      have h0 : ((BitVec.toNat 0x00#8 : Nat) : Int) = 0 := rfl
      rw [h0]
      exact trap07_stepOK hTrap07 hI' EL2 0 (Or.inl rfl) (Or.inr ⟨rfl, hEl2S⟩)

private theorem fpGateRaw_stepOK [IsaWitness.ModelIface.Step.StepFacts]
    {W : Footprint} {sX u : State} {Iw E : State → Prop}
    (hTrap07 : Trap07OK W sX E) (hEl3 : FpEl3OK W sX E)
    (hI : ExecInvW W sX u) (pass : SailM Unit)
    (hPass : ∀ v, ExecInvW W sX v → StepOK (ExecW sX) Iw E (pass v)) :
    StepOK (ExecW sX) Iw E (fpGateRaw pass u) := by
  have hel0 : u.regs.PSTATE.EL = EL0 := hI.1.1.1.1.user.el0
  obtain ⟨s1, hE1, hI1, hr1⟩ := el2_step_same hI
  unfold fpGateRaw
  refine stepOK_bind_ok (show readReg Register.PSTATE u = .ok u.regs.PSTATE u from rfl) ?_
  refine stepOK_bind_ok (Exception.edscr_read_run u) ?_
  refine stepOK_bind_ok (show readReg Register.CPTR_EL3 u = .ok _ u from rfl) ?_
  refine stepOK_bind_ok (show readReg Register.CPACR_EL1 u = .ok _ u from rfl) ?_
  refine stepOK_bind_ok (show readReg Register.HCR_EL2 u = .ok _ u from rfl) ?_
  refine stepOK_bind_ok (show readReg Register.CPTR_EL2 u = .ok _ u from rfl) ?_
  refine stepOK_bind_ok (show readReg Register.HCR_EL2 u = .ok _ u from rfl) ?_
  refine stepOK_bind_ok (show readReg Register.CPTR_EL2 u = .ok _ u from rfl) ?_
  simp only [hel0, beq_self_eq_true, ↓reduceIte]
  have hW14 : ((do
      pure ((← do
        if ((← do
          pure ((← do
            if (← Halted ()) then HaveEL EL3 else pure false) &&
            (_get_EDSCR_Type_SDD (Exception.edscrB u.regs) == 1#1))) : Bool) then
          __IMPDEF_boolean "EL3 trap priority when SDD == '1'"
        else pure false) && (_get_CPTR_EL3_Type_TFP (Register.CPTR_EL3.get u.regs) == 1#1))) :
      SailM Bool) u = .ok false u := by
    simp only [Bind.bind, EStateM.bind, pure, EStateM.pure, halted_false_of_execInvW hI,
      Bool.false_eq_true, ↓reduceIte, Bool.false_and]
  refine stepOK_bind_ok hW14 ?_
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hC1 : ∃ b, ((do
      pure ((← do
        let w__18 ← ((do
          if (← EL2Enabled ()) then
            (do
              let w__16 ← readReg Register.HCR_EL2
              let w__17 ← readReg Register.HCR_EL2
              pure (((_get_HCR_EL2_Type_E2H w__16 +++ _get_HCR_EL2_Type_TGE w__17) == 0b11#2) :
                Bool))
          else pure false) : SailM Bool)
        pure (!w__18)) && (_get_CPACR_EL1_Type_FPEN (Register.CPACR_EL1.get u.regs) != 0b11#2))) :
      SailM Bool) u = .ok b s1 := by
    simp only [Bind.bind, EStateM.bind, pure, EStateM.pure, hE1]
    cases SimdAccess.el2At u.regs <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Bind.bind, EStateM.bind,
        PreSail.readReg_apply, pure, EStateM.pure]
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  obtain ⟨b1, hb1⟩ := hC1
  refine stepOK_bind_ok hb1 ?_
  cases b1
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine fpStep2_stepOK hTrap07 hI1 _ _ fun s2 hI2 hr2 => ?_
    refine fpStepEl2Cond_stepOK hTrap07 hI2 _ _ _ fun s3 hI3 hr3 => ?_
    refine fpStepEl2Cond_stepOK hTrap07 hI3 _ _ _ fun s4 hI4 hr4 => ?_
    have hEq4 : s4.regs = u.regs := hr4.trans (hr3.trans (hr2.trans hr1))
    rw [← hEq4]
    exact fpStep5_stepOK hEl3 hI4 _ pass hPass
  · simp only [↓reduceIte]
    exact fpStep1Trap_stepOK hTrap07 hI1 _


private theorem get_fpcr_ok (v : BitVec 64) (s : State) :
    ∃ w, __get_FPCR v s = .ok w s := by
  unfold __get_FPCR
  simp only [fpRaz, fpInv, fpDz, fpOvf, fpUnd, fpIx, fpId, pure_bind,
    Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure]
  exact ⟨_, rfl⟩

private theorem write_fpcr_k [IsaWitness.ModelIface.Step.StepFacts]
    {sX u : State} (f : BitVec 64 → BitVec 64) (k : Unit → SailM Unit) (hI : ExecW sX u)
    (hk : ∀ u', ExecW sX u' → ∃ u2, k () u' = .ok () u2 ∧ ExecW sX u2) :
    ∃ u2, (readReg Register.FPCR >>= fun w => writeReg Register.FPCR (f w) >>= k) u = .ok () u2 ∧
      ExecW sX u2 := by
  obtain ⟨u2, h2, hI2⟩ := hk
    { u with regs := Register.FPCR.set (f (Register.FPCR.get u.regs)) u.regs }
    (execW_set_fpcr _ hI)
  refine ⟨u2, ?_, hI2⟩
  simp only [Bind.bind, EStateM.bind, PreSail.readReg_apply, PreSail.writeReg_apply, h2]

private theorem write_fpcr_last [IsaWitness.ModelIface.Step.StepFacts]
    {sX u : State} (f : BitVec 64 → BitVec 64) (hI : ExecW sX u) :
    ∃ u', (readReg Register.FPCR >>= fun w => writeReg Register.FPCR (f w)) u = .ok () u' ∧
      ExecW sX u' := by
  refine ⟨{ u with regs := Register.FPCR.set (f (Register.FPCR.get u.regs)) u.regs }, ?_,
    execW_set_fpcr _ hI⟩
  simp only [Bind.bind, EStateM.bind, PreSail.readReg_apply, PreSail.writeReg_apply]

private theorem set_fpcr_execW [IsaWitness.ModelIface.Step.StepFacts]
    {sX u : State} (v : BitVec 64) (hI : ExecW sX u) :
    ∃ u', __set_FPCR v u = .ok () u' ∧ ExecW sX u' := by
  unfold __set_FPCR
  simp only [fpRaz, fpInv, fpDz, fpOvf, fpUnd, fpIx, fpId, pure_bind,
    Bool.not_true, Bool.not_false, ↓reduceIte, bind_assoc]
  refine write_fpcr_k _ _ hI fun _ h1 => ?_
  refine write_fpcr_k _ _ h1 fun _ h2 => ?_
  refine write_fpcr_k _ _ h2 fun _ h3 => ?_
  refine write_fpcr_k _ _ h3 fun _ h4 => ?_
  refine write_fpcr_k _ _ h4 fun _ h5 => ?_
  refine write_fpcr_k _ _ h5 fun _ h6 => ?_
  refine write_fpcr_k _ _ h6 fun _ h7 => ?_
  refine write_fpcr_k _ _ h7 fun _ h8 => ?_
  refine write_fpcr_k _ _ h8 fun _ h9 => ?_
  refine write_fpcr_k _ _ h9 fun _ h10 => ?_
  refine write_fpcr_k _ _ h10 fun _ h11 => ?_
  exact write_fpcr_last _ h11

/-! ## 4 FP Operations: `FPCR` / `FPSR` read and write -/

private theorem userSysRead_fpcr_step [IsaWitness.ModelIface.Step.StepFacts]
    {W : Footprint} {sX u : State} {Iw E : State → Prop}
    (hTrap07 : Trap07OK W sX E) (hEl3 : FpEl3OK W sX E)
    (hI : ExecInvW W sX u) (t : BitVec 5) :
    StepOK (ExecW sX) Iw E ((Call.userSys (.read .fpcr t)).run u) := by
  have hNoTme : featureAt u.regs .FEAT_TME = false := hI.1.1.2.1.1.2.1
  have hChk := IsaWitness.Std.SysTable.checkSystemAccess_off 3#2 3#3 4#4 4#4 0#3 t 1#1 u hNoTme
  change StepOK (ExecW sX) Iw E
    ((AArch64_CheckSystemAccess 3#2 3#3 4#4 4#4 0#3 t 1#1 >>= fun _ =>
      AArch64_SysRegRead 3 3 4 4 0 t.toNat) u)
  simp only [Bind.bind, EStateM.bind, hChk]
  rw [IsaWitness.Std.SysTable.Wrappers.fpcr_read t, IsaWitness.Std.SysTable.rawRead_run]
  let v := skipState [2895, 2896] u
  have hIv : ExecInvW W sX v := execInvW_of_same hI (skipState_same _ u).1
    (skipState_same _ u).2.1 (skipState_same _ u).2.2.1
  have hel0 : u.regs.PSTATE.EL = EL0 := hI.1.1.1.1.user.el0
  have hel0v : v.regs.PSTATE.EL = EL0 := hIv.1.1.1.1.user.el0
  rw [hel0]
  refine bind_currentELTail_stepOK 3 3 4 4 0 t _ ?_
  change StepOK (ExecW sX) Iw E
    (FPCR_SysRegRead_48b824e8174adfc0 EL0 3#2 3#3 4#4 0#3 4#4 t.toNat v)
  rw [IsaWitness.Std.SysTable.fpcrRead_gate EL0 t v hel0v]
  refine fpGateRaw_stepOK hTrap07 hEl3 hIv _ fun w hIw => ?_
  simp only [Bind.bind, EStateM.bind, PreSail.readReg_apply]
  obtain ⟨fv, hGet⟩ := get_fpcr_ok (Register.FPCR.get w.regs) w
  simp only [hGet]
  obtain ⟨w', hSet, hIw'⟩ := x_set64_execW t fv hIw.1.1
  rw [hSet]; exact hIw'

private theorem userSysRead_fpsr_step [IsaWitness.ModelIface.Step.StepFacts]
    {W : Footprint} {sX u : State} {Iw E : State → Prop}
    (hTrap07 : Trap07OK W sX E) (hEl3 : FpEl3OK W sX E)
    (hI : ExecInvW W sX u) (t : BitVec 5) :
    StepOK (ExecW sX) Iw E ((Call.userSys (.read .fpsr t)).run u) := by
  have hNoTme : featureAt u.regs .FEAT_TME = false := hI.1.1.2.1.1.2.1
  have hChk := IsaWitness.Std.SysTable.checkSystemAccess_off 3#2 3#3 4#4 4#4 1#3 t 1#1 u hNoTme
  change StepOK (ExecW sX) Iw E
    ((AArch64_CheckSystemAccess 3#2 3#3 4#4 4#4 1#3 t 1#1 >>= fun _ =>
      AArch64_SysRegRead 3 3 4 4 1 t.toNat) u)
  simp only [Bind.bind, EStateM.bind, hChk]
  rw [IsaWitness.Std.SysTable.Wrappers.fpsr_read t, IsaWitness.Std.SysTable.rawRead_run]
  let v := skipState [2895, 2896] u
  have hIv : ExecInvW W sX v := execInvW_of_same hI (skipState_same _ u).1
    (skipState_same _ u).2.1 (skipState_same _ u).2.2.1
  have hel0 : u.regs.PSTATE.EL = EL0 := hI.1.1.1.1.user.el0
  have hel0v : v.regs.PSTATE.EL = EL0 := hIv.1.1.1.1.user.el0
  rw [hel0]
  refine bind_currentELTail_stepOK 3 3 4 4 1 t _ ?_
  change StepOK (ExecW sX) Iw E
    (FPSR_SysRegRead_f0c8f9b942affbc0 EL0 3#2 3#3 4#4 1#3 4#4 t.toNat v)
  rw [IsaWitness.Std.SysTable.fpsrRead_gate EL0 t v hel0v]
  refine fpGateRaw_stepOK hTrap07 hEl3 hIv _ fun w hIw => ?_
  simp only [Bind.bind, EStateM.bind, PreSail.readReg_apply]
  obtain ⟨w', hSet, hIw'⟩ := x_set64_execW t _ hIw.1.1
  rw [hSet]; exact hIw'

private theorem userSysWrite_fpcr_step [IsaWitness.ModelIface.Step.StepFacts]
    {W : Footprint} {sX u : State} {Iw E : State → Prop}
    (hTrap07 : Trap07OK W sX E) (hEl3 : FpEl3OK W sX E)
    (hI : ExecInvW W sX u) (t : BitVec 5) :
    StepOK (ExecW sX) Iw E ((Call.userSys (.write .fpcr t)).run u) := by
  have hNoTme : featureAt u.regs .FEAT_TME = false := hI.1.1.2.1.1.2.1
  have hChk := IsaWitness.Std.SysTable.checkSystemAccess_off 3#2 3#3 4#4 4#4 0#3 t 0#1 u hNoTme
  change StepOK (ExecW sX) Iw E
    ((AArch64_CheckSystemAccess 3#2 3#3 4#4 4#4 0#3 t 0#1 >>= fun _ =>
      AArch64_SysRegWrite 3 3 4 4 0 t.toNat) u)
  simp only [Bind.bind, EStateM.bind, hChk]
  rw [IsaWitness.Std.SysTable.Wrappers.fpcr_write t]
  have hUserB : Debug.UserCtx (bumpState 2897 u) :=
    (execInvW_of_same (v := bumpState 2897 u) hI rfl rfl rfl).1.1.1.1.user
  obtain ⟨mask, hMask⟩ := IsaWitness.Std.SysTable.pmuMask_run (bumpState 2897 u)
    hUserB.el0 hUserB.aarch64 hUserB.noAArch32Above hUserB.aa64el0 hUserB.pmuCounters
  rw [IsaWitness.Std.SysTable.rawWrite_run t _ u _ mask hMask]
  let v := skipState ([2897] ++ SysTable.pmuMaskSites (bumpState 2897 u).regs ++ [2898, 2899]) u
  have hIv : ExecInvW W sX v := execInvW_of_same hI (skipState_same _ u).1
    (skipState_same _ u).2.1 (skipState_same _ u).2.2.1
  have hel0 : u.regs.PSTATE.EL = EL0 := hI.1.1.1.1.user.el0
  have hel0v : v.regs.PSTATE.EL = EL0 := hIv.1.1.1.1.user.el0
  rw [hel0]
  change StepOK (ExecW sX) Iw E
    (FPCR_SysRegWrite_b4b7f4f4f63e39e4 EL0 3#2 3#3 4#4 0#3 4#4 t.toNat v)
  rw [IsaWitness.Std.SysTable.fpcrWrite_gate EL0 t v hel0v]
  refine fpGateRaw_stepOK hTrap07 hEl3 hIv _ fun w hIw => ?_
  simp only [Bind.bind, EStateM.bind, IsaWitness.Std.Regs.x_read64_total_spec t.toNat w t.isLt]
  obtain ⟨w', hSet, hIw'⟩ := set_fpcr_execW _ hIw.1.1
  rw [hSet]; exact hIw'

private theorem userSysWrite_fpsr_step [IsaWitness.ModelIface.Step.StepFacts]
    {W : Footprint} {sX u : State} {Iw E : State → Prop}
    (hTrap07 : Trap07OK W sX E) (hEl3 : FpEl3OK W sX E)
    (hI : ExecInvW W sX u) (t : BitVec 5) :
    StepOK (ExecW sX) Iw E ((Call.userSys (.write .fpsr t)).run u) := by
  have hNoTme : featureAt u.regs .FEAT_TME = false := hI.1.1.2.1.1.2.1
  have hChk := IsaWitness.Std.SysTable.checkSystemAccess_off 3#2 3#3 4#4 4#4 1#3 t 0#1 u hNoTme
  change StepOK (ExecW sX) Iw E
    ((AArch64_CheckSystemAccess 3#2 3#3 4#4 4#4 1#3 t 0#1 >>= fun _ =>
      AArch64_SysRegWrite 3 3 4 4 1 t.toNat) u)
  simp only [Bind.bind, EStateM.bind, hChk]
  rw [IsaWitness.Std.SysTable.Wrappers.fpsr_write t]
  have hUserB : Debug.UserCtx (bumpState 2897 u) :=
    (execInvW_of_same (v := bumpState 2897 u) hI rfl rfl rfl).1.1.1.1.user
  obtain ⟨mask, hMask⟩ := IsaWitness.Std.SysTable.pmuMask_run (bumpState 2897 u)
    hUserB.el0 hUserB.aarch64 hUserB.noAArch32Above hUserB.aa64el0 hUserB.pmuCounters
  rw [IsaWitness.Std.SysTable.rawWrite_run t _ u _ mask hMask]
  let v := skipState ([2897] ++ SysTable.pmuMaskSites (bumpState 2897 u).regs ++ [2898, 2899]) u
  have hIv : ExecInvW W sX v := execInvW_of_same hI (skipState_same _ u).1
    (skipState_same _ u).2.1 (skipState_same _ u).2.2.1
  have hel0 : u.regs.PSTATE.EL = EL0 := hI.1.1.1.1.user.el0
  have hel0v : v.regs.PSTATE.EL = EL0 := hIv.1.1.1.1.user.el0
  rw [hel0]
  change StepOK (ExecW sX) Iw E
    (FPSR_SysRegWrite_d0a803d1b7d0c76d EL0 3#2 3#3 4#4 1#3 4#4 t.toNat v)
  rw [IsaWitness.Std.SysTable.fpsrWrite_gate EL0 t v hel0v]
  refine fpGateRaw_stepOK hTrap07 hEl3 hIv _ fun w hIw => ?_
  simp only [Bind.bind, EStateM.bind, IsaWitness.Std.Regs.x_read64_total_spec t.toNat w t.isLt,
    PreSail.writeReg_apply]
  exact execW_set_fpsr _ hIw.1.1



private def rmteP_el3 (s : State) := (s.regs, s.mem, s.tags, s.events)

source_projection_frame securityAt_rmte_el3 :
  fun (el : BitVec 2) => SecurityStateAtEL el using rmteP_el3

/-- EL3 FP system-access trap (`AArch64_SystemAccessTrap EL3 7`) receipt. -/
public theorem sys_take_el3_pf [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
    (s : State) (phase : CycleExecReady s)
    (hLive : EntryLivenessConfig s.regs) (hNoTme : featureAt s.regs .FEAT_TME = false)
    (enc : s.regs.«__ThisInstrEnc» = .__A64)
    (avail : haveEL s.regs EL3 = true) :
    ∃ (rec : ExceptionRecord) (entry t : State),
      Drive.Same s entry ∧
      Iesb.EntryCtx EL3 entry ∧ CatchQuiet entry ∧
      AArch64_TakeException EL3 rec s.regs._PC 0 entry =
        .error (.User (.Error_ExceptionTaken ())) t ∧
      AArch64_SystemAccessTrap EL3 7 s = .error (.User (.Error_ExceptionTaken ())) t ∧
      t.regs.PSTATE.EL = EL3 ∧
      Iesb.Receipt Iesb.entrySub EL3 rec s.regs._PC 0 entry t := by
  have upper : EL3 ≠ EL0 := by decide
  have user := phase.1.user
  obtain ⟨next, entry, ⟨rec, hty, hpa, rfl⟩, same, lead⟩ :=
    Decode.systemTrapClasses_handoff EL3 7 s user.el0 upper avail user.aarch64 user.aa64el0
      (.inr (.inl rfl))
  have no32 : noAArch32Above entry.regs := same.1 ▸ user.noAArch32Above
  have ctx : Iesb.EntryCtx EL3 entry := by
    refine ⟨?_, ?_, ?_, upper, same.1 ▸ user.aarch64, ?_, ?_, ?_⟩
    · change HaveEL EL3 entry = .ok true entry
      rw [IsaWitness.Std.Regime.haveEL_run, same.1, avail]
    · have frame := IsaWitness.Std.Translate.Proof.elUsing_frame EL3 entry
      refine ⟨(elUsing EL3 entry).2, ?_, frame.1, frame.2.1, frame.2.2.2.2.2.2, frame.2.2.1⟩
      rw [elUsing_run _ _ upper, elUsing_false _ _ no32 upper]
    · rw [same.1, user.el0]; exact Nat.zero_le _
    · change Halted () entry = .ok false entry
      rw [IsaWitness.Std.halted_run, same.1, UserView.haltedAt_of_off phase.1.off]
    · exact Or.inl (by
        unfold HaveTME
        change IsFeatureImplemented .FEAT_TME entry = .ok false entry
        rw [feature_run, same.1, hNoTme])
    · obtain ⟨value, final, ran⟩ :=
        securityAtEL_noRme_ok EL3 entry (same.1 ▸ phase.2.1) no32 (fun h => by cases h)
      have hfr := securityAt_rmte_el3 EL3 entry
      rw [ran] at hfr
      change (final.regs, final.mem, final.tags, final.events) =
        (entry.regs, entry.mem, entry.tags, entry.events) at hfr
      exact ⟨value, final, ran, congrArg (·.1) hfr, congrArg (·.2.1) hfr,
        congrArg (·.2.2.1) hfr, congrArg (·.2.2.2) hfr⟩
  have quiet : CatchQuiet entry :=
    IsaWitness.ModelIface.Step.S3DcVa.catchQuiet_of_off phase.1.off same.1
  have hRec : EntryLivenessRecord entry.regs rec := by
    refine ⟨?_, ?_, hpa⟩
    · rcases hty with h | h | h <;> rw [h] <;> exact .inl (by simp [EntryReportKind])
    · intro _; rw [same.1, enc]; intro h; cases h
  obtain ⟨t, ht⟩ := takeException_el0_taken EL3 rec s.regs._PC 0 entry ctx quiet
    ((congrArg (fun r : Regs => r.PSTATE.EL) same.1).trans phase.1.user.el0)
    (same.1 ▸ hLive) hRec
  have receipt := ((Iesb.takeException_observed EL3 rec s.regs._PC 0 entry ctx quiet).2
    (.Error_ExceptionTaken ()) t ht).2
  obtain ⟨q, d, _, _, _, ps, _, _, _, _, _⟩ := id receipt
  have hEL : t.regs.PSTATE.EL = EL3 := by
    rw [ps]
    simp only [entryPState, apply_ite ProcState.EL, ite_self]
    repeat' split <;> rfl
  exact ⟨rec, entry, t, same, ctx, quiet, ht, lead.trans ht, hEL, receipt⟩

public theorem userSysRead_step_anyIw [IsaWitness.ModelIface.Step.StepFacts]
    {W : Footprint} {sX u : State} {Iw E : State → Prop}
    (hT24 : Trap024OK W sX E) (hT07 : Trap07OK W sX E) (hEl3 : FpEl3OK W sX E)
    (hI : ExecInvW W sX u) (r : UserSysReg) (t : BitVec 5) :
    StepOK (ExecW sX) Iw E ((Call.userSys (.read r t)).run u) := by
  cases r with
  | nzcv => exact userSysRead_nzcv_step hI t
  | tpidr_el0 => exact userSysRead_tpidr_step hT24 hI t
  | tpidrro_el0 => exact userSysRead_tpidrro_step hT24 hI t
  | dczid_el0 => exact userSysRead_dczid_step hT24 hI t
  | fpcr => exact userSysRead_fpcr_step hT07 hEl3 hI t
  | fpsr => exact userSysRead_fpsr_step hT07 hEl3 hI t

public theorem userSysWrite_step_anyIw [IsaWitness.ModelIface.Step.StepFacts]
    {W : Footprint} {sX u : State} {Iw E : State → Prop}
    (hT24 : Trap024OK W sX E) (hT07 : Trap07OK W sX E) (hEl3 : FpEl3OK W sX E)
    (hI : ExecInvW W sX u) (r : UserSysReg) (hw : r.writable = true) (t : BitVec 5) :
    StepOK (ExecW sX) Iw E ((Call.userSys (.write r t)).run u) := by
  cases r with
  | nzcv => exact userSysWrite_nzcv_step hI t
  | tpidr_el0 => exact userSysWrite_tpidr_step hT24 hI t
  | tpidrro_el0 => cases hw
  | dczid_el0 => cases hw
  | fpcr => exact userSysWrite_fpcr_step hT07 hEl3 hI t
  | fpsr => exact userSysWrite_fpsr_step hT07 hEl3 hI t

end IsaWitness.ModelIface.Step.Export.L6UserSysRegErr
