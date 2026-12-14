/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.S3UserSysCallsT.Base
public import IsaWitness.ModelIface.Step.Interface.S3SysCallsSub

@[expose] public noncomputable section
/-!
# S3 UserSysCallsT: Non-FP `UserSysReg` Reads and Writes (D1059)

Discharges `UserSysOp.read` for `nzcv`, `tpidr_el0`, `tpidrro_el0`, `dczid_el0` and
`UserSysOp.write` for `nzcv`, `tpidr_el0`, using `SysTableWrappers.Facts`, `SysTableCore.Facts`,
and `SysTablePmu.Facts`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.Regime IsaWitness.Std.SimdAccess
open IsaWitness.Std.SysTable
open IsaWitness.ModelIface.Step.S3DcVa
open IsaWitness.ModelIface.Step.S3TimedWait
open IsaWitness.ModelIface.Step.S3SysCallsSub

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Step.Cycle.Internal.S3UserSysCallsT

theorem el2At_eq_of_execInvW {W : Footprint} {sX u : State} (hI : ExecInvW W sX u) :
    SimdAccess.el2At u.regs = SimdAccess.el2At sX.regs := by
  have hA := hI.1.2
  have hF : sX.regs.FeatureImpl = u.regs.FeatureImpl := by
    have := congrArg (fun q : Regs => q.FeatureImpl)
      (hA (.field .FeatureImpl) (by unfold Iesb.entryReadLocs; decide))
    simpa [Loc.copy] using this
  have hS : sX.regs.bank_BitVec_64 .SCR_EL3 = u.regs.bank_BitVec_64 .SCR_EL3 := by
    have := congrArg (fun q : Regs => q.bank_BitVec_64 .SCR_EL3)
      (hA (.bBitVec_64 .SCR_EL3) (by unfold Iesb.entryReadLocs; decide))
    simpa [Loc.copy] using this
  unfold SimdAccess.el2At SimdAccess.hasEL2 SimdAccess.hasEL3 SimdAccess.nonSecure
    SimdAccess.secureEL2 SimdAccess.secureEL2Allowed featureAt
  simp only [hF, Register.SCR_EL3, Regs.ref_BitVec_64, hS]

theorem el2Enabled_run_u [IsaWitness.ModelIface.Step.StepFacts] (s : State)
    (hNo32 : noAArch32Above s.regs) (hAa64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    EL2Enabled () s = .ok (SimdAccess.el2At s.regs) (BtiStep.bumpsState (el2Sites s.regs) s) := by
  rw [IsaWitness.Std.Regime.el2Enabled_run s, el2EnabledSites s hNo32 hAa64]

private theorem fgtTrap_stepOK [IsaWitness.ModelIface.Step.StepFacts]
    {W : Footprint} {sX u : State} {E : State → Prop}
    (hTrap : Trap024OK W sX E) (hI : ExecInvW W sX u)
    (fgtEn bit : BitVec 1) (k : SailM Unit)
    (hk : ∀ v, ExecInvW W sX v → StepOK (ExecW sX) (ExecW sX) E (k v)) :
    StepOK (ExecW sX) (ExecW sX) E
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
          change StepOK (ExecW sX) (ExecW sX) E (AArch64_SystemAccessTrap EL2 24 v)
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

theorem bind_currentELTail_stepOK [IsaWitness.ModelIface.Step.StepFacts]
    {sX u : State} {E : State → Prop}
    (op0 op1 n m op2 : Int) (t : BitVec 5) (body : SailM Unit)
    (hBody : StepOK (ExecW sX) (ExecW sX) E (body u)) :
    StepOK (ExecW sX) (ExecW sX) E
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
    {sX u : State} {E : State → Prop}
    (t : BitVec 5) (body : SailM Unit)
    (hBody : StepOK (ExecW sX) (ExecW sX) E (body u)) :
    StepOK (ExecW sX) (ExecW sX) E ((body >>= fun _ => SailME.run (dczidTail t)) u) := by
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

theorem userSysRead_nzcv_step [IsaWitness.ModelIface.Step.StepFacts]
    {W : Footprint} {sX u : State} {E : State → Prop}
    (hI : ExecInvW W sX u) (t : BitVec 5) :
    StepOK (ExecW sX) (ExecW sX) E ((Call.userSys (.read .nzcv t)).run u) := by
  have hNoTme : featureAt u.regs .FEAT_TME = false := hI.1.1.2.1.1.2.1
  have hChk := IsaWitness.Std.SysTable.checkSystemAccess_off 3#2 3#3 4#4 2#4 0#3 t 1#1 u hNoTme
  change StepOK (ExecW sX) (ExecW sX) E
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

theorem userSysRead_tpidr_step [IsaWitness.ModelIface.Step.StepFacts]
    {W : Footprint} {sX u : State} {E : State → Prop}
    (hTrap : Trap024OK W sX E) (hI : ExecInvW W sX u) (t : BitVec 5) :
    StepOK (ExecW sX) (ExecW sX) E ((Call.userSys (.read .tpidr_el0 t)).run u) := by
  have hNoTme : featureAt u.regs .FEAT_TME = false := hI.1.1.2.1.1.2.1
  have hChk := IsaWitness.Std.SysTable.checkSystemAccess_off 3#2 3#3 13#4 0#4 2#3 t 1#1 u hNoTme
  change StepOK (ExecW sX) (ExecW sX) E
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

theorem userSysRead_tpidrro_step [IsaWitness.ModelIface.Step.StepFacts]
    {W : Footprint} {sX u : State} {E : State → Prop}
    (hTrap : Trap024OK W sX E) (hI : ExecInvW W sX u) (t : BitVec 5) :
    StepOK (ExecW sX) (ExecW sX) E ((Call.userSys (.read .tpidrro_el0 t)).run u) := by
  have hNoTme : featureAt u.regs .FEAT_TME = false := hI.1.1.2.1.1.2.1
  have hChk := IsaWitness.Std.SysTable.checkSystemAccess_off 3#2 3#3 13#4 0#4 3#3 t 1#1 u hNoTme
  change StepOK (ExecW sX) (ExecW sX) E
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

theorem userSysRead_dczid_step [IsaWitness.ModelIface.Step.StepFacts]
    {W : Footprint} {sX u : State} {E : State → Prop}
    (hTrap : Trap024OK W sX E) (hI : ExecInvW W sX u) (t : BitVec 5) :
    StepOK (ExecW sX) (ExecW sX) E ((Call.userSys (.read .dczid_el0 t)).run u) := by
  have hNoTme : featureAt u.regs .FEAT_TME = false := hI.1.1.2.1.1.2.1
  have hChk := IsaWitness.Std.SysTable.checkSystemAccess_off 3#2 3#3 0#4 0#4 7#3 t 1#1 u hNoTme
  change StepOK (ExecW sX) (ExecW sX) E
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

theorem userSysWrite_nzcv_step [IsaWitness.ModelIface.Step.StepFacts]
    {W : Footprint} {sX u : State} {E : State → Prop}
    (hI : ExecInvW W sX u) (t : BitVec 5) :
    StepOK (ExecW sX) (ExecW sX) E ((Call.userSys (.write .nzcv t)).run u) := by
  have hNoTme : featureAt u.regs .FEAT_TME = false := hI.1.1.2.1.1.2.1
  have hChk := IsaWitness.Std.SysTable.checkSystemAccess_off 3#2 3#3 4#4 2#4 0#3 t 0#1 u hNoTme
  change StepOK (ExecW sX) (ExecW sX) E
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
  change StepOK (ExecW sX) (ExecW sX) E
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

theorem userSysWrite_tpidr_step [IsaWitness.ModelIface.Step.StepFacts]
    {W : Footprint} {sX u : State} {E : State → Prop}
    (hTrap : Trap024OK W sX E) (hI : ExecInvW W sX u) (t : BitVec 5) :
    StepOK (ExecW sX) (ExecW sX) E ((Call.userSys (.write .tpidr_el0 t)).run u) := by
  have hNoTme : featureAt u.regs .FEAT_TME = false := hI.1.1.2.1.1.2.1
  have hChk := IsaWitness.Std.SysTable.checkSystemAccess_off 3#2 3#3 13#4 0#4 2#3 t 0#1 u hNoTme
  change StepOK (ExecW sX) (ExecW sX) E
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

end IsaWitness.ModelIface.Step.Cycle.Internal.S3UserSysCallsT
